(ns signaali.property-test
  "Property-based tests of the push and pull algorithms, on randomly generated graphs of reactive nodes."
  (:require [clojure.test :refer [deftest is]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [signaali.reactive :as sr]))

;; ----------------------------------------------
;; Graph spec
;;
;; A spec is pure data:
;; {:n-slots  n
;;  :nodes    [node-spec ...]     ;; a node can only depend on nodes with a lower index, so the graph is a DAG.
;;  :effects  [effect-spec ...]}
;;
;; The first n-slots nodes are {:type :slot, :slot i, :kind k}, each reading one slot of a state vector.
;; The other nodes are either:
;; - {:type :fn, :kind k, :deps [i ...], :f fn-key}
;; - {:type :dynamic, :kind k, :cond i, :then j, :else l}, reading `then` or `else` depending on `cond`.
;; The kind k is :memo (with a propagation filter) or :derived (without).
;;
;; An effect is {:deps [i ...], :self-write slot-or-nil}. When :self-write is set, the effect reads that slot's
;; node and writes (inc value) into it while value < 3, so it re-triggers itself a bounded number of times.

(def max-value 3)

;; Functions with a small set of possible results, so that propagation filters often block propagation.
;; All values stay within [0, max-value], so `identical?` behaves like `=` on both clj and cljs.
(def fn-table
  {:sum-mod-3 (fn [xs] (mod (reduce + xs) 3))
   :max       (fn [xs] (reduce max xs))
   :first     (fn [xs] (first xs))
   :parity    (fn [xs] (mod (reduce + xs) 2))
   :const-0   (fn [_] 0)})

(def gen-kind (gen/elements [:memo :derived]))

(defn- gen-inner-node [index]
  (let [gen-dep (gen/choose 0 (dec index))]
    (gen/frequency
      [[4 (gen/hash-map :type (gen/return :fn)
                        :kind gen-kind
                        :deps (gen/vector gen-dep 1 3)
                        :f    (gen/elements (keys fn-table)))]
       [1 (gen/hash-map :type (gen/return :dynamic)
                        :kind gen-kind
                        :cond gen-dep
                        :then gen-dep
                        :else gen-dep)]])))

(defn- gen-tuple-of [generators]
  (if (seq generators)
    (apply gen/tuple generators)
    (gen/return [])))

(def gen-spec
  (gen/let [n-slots (gen/choose 1 4)
            n-inner (gen/choose 0 8)
            slot-kinds (gen/vector gen-kind n-slots)
            inner-nodes (gen-tuple-of (mapv gen-inner-node (range n-slots (+ n-slots n-inner))))
            effects (gen/vector (gen/hash-map :deps (gen/vector (gen/choose 0 (dec (+ n-slots n-inner))) 1 3)
                                              :self-write (gen/frequency [[3 (gen/return nil)]
                                                                          [1 (gen/choose 0 (dec n-slots))]]))
                                1 3)]
    {:n-slots n-slots
     :nodes   (into (mapv (fn [slot kind] {:type :slot, :slot slot, :kind kind})
                          (range n-slots)
                          slot-kinds)
                    inner-nodes)
     :effects effects}))

(defn- gen-ops [{:keys [n-slots nodes]}]
  (gen/vector (gen/frequency
                [[3 (gen/tuple (gen/return :write) (gen/choose 0 (dec n-slots)) (gen/choose 0 max-value))]
                 [3 (gen/tuple (gen/return :deref) (gen/choose 0 (dec (count nodes))))]
                 [2 (gen/return [:flush])]])
              0 40))

(def gen-scenario
  (gen/bind gen-spec
            (fn [spec]
              (gen/tuple (gen/return spec) (gen-ops spec)))))

;; ----------------------------------------------
;; Oracle: a pure re-computation of all the node values from the state.

(defn expected-values [{:keys [nodes]} state]
  (reduce (fn [values {:keys [type slot deps f cond then else]}]
            (conj values (case type
                           :slot    (nth state slot)
                           :fn      ((fn-table f) (mapv values deps))
                           :dynamic (if (even? (values cond)) (values then) (values else)))))
          []
          nodes))

;; ----------------------------------------------
;; Instrumented reactive graph

(def max-settle-flushes 20)

(defn run-scenario
  "Builds the reactive graph described by spec, runs the ops on it, then settles the effects.
   Returns a map of the problems found, each value being a vector (empty when no problem was found)."
  [{:keys [n-slots nodes effects] :as spec} ops]
  (let [model (atom (vec (repeat n-slots 0)))
        db (sr/create-state @model)
        node-by-id (atom {})

        ;; Propagation counts, by source id (:db or a node id).
        ;; A memo propagates when it runs and returns a value not identical to its current one,
        ;; a derived node or an effect propagates whenever it runs, the db propagates on each write.
        propagation-counts (atom {})
        memo-values (atom {})

        ;; For each node or effect id, the propagation count of each source it read during its last run.
        last-reads (atom {})
        dispose-hooked-ids (atom #{})

        effect-seen (atom {})
        problems (atom {:mismatches []
                        :redundant-runs []
                        :effect-mismatches []
                        :not-settled []})
        report! (fn [k problem] (swap! problems update k conj problem))

        write! (fn [slot value]
                 (swap! model assoc slot value)
                 (swap! propagation-counts update :db (fnil inc 0))
                 (swap! db assoc slot value))

        instrument (fn [id kind body]
                     (fn []
                       (let [reads (atom {})
                             read (fn [source-id]
                                    (let [value (if (= source-id :db)
                                                  @db
                                                  @(@node-by-id source-id))]
                                      (swap! reads assoc source-id (get @propagation-counts source-id 0))
                                      value))
                             result (body read)
                             node (@node-by-id id)]
                         ;; After a dispose, the node is :unset and its next run is legitimate.
                         ;; Dispose callbacks are consumed by `dispose`, so the hook is added again after each dispose.
                         (when-not (contains? @dispose-hooked-ids id)
                           (swap! dispose-hooked-ids conj id)
                           (sr/add-on-dispose-callback node (fn [_]
                                                              (swap! dispose-hooked-ids disj id)
                                                              (swap! last-reads dissoc id))))

                         ;; No redundant run: one of the sources read during the last run must have propagated since.
                         (when-some [previous-reads (@last-reads id)]
                           (when-not (some (fn [[source-id count]]
                                             (> (get @propagation-counts source-id 0) count))
                                           previous-reads)
                             (report! :redundant-runs {:id id
                                                       :previous-reads previous-reads})))
                         (swap! last-reads assoc id @reads)

                         (when (or (not= kind :memo)
                                   (not (identical? result (@memo-values id))))
                           (swap! memo-values assoc id result)
                           (swap! propagation-counts update id (fnil inc 0)))
                         result)))

        node-body (fn [{:keys [type slot deps f cond then else]}]
                    (case type
                      :slot    (fn [read] (nth (read :db) slot))
                      :fn      (fn [read] ((fn-table f) (mapv read deps)))
                      :dynamic (fn [read] (if (even? (read cond)) (read then) (read else)))))

        effect-body (fn [effect-index {:keys [deps self-write]}]
                      (fn [read]
                        (swap! effect-seen assoc effect-index (mapv read deps))
                        (when (some? self-write)
                          (let [value (read self-write)]
                            (when (< value max-value)
                              (write! self-write (inc value)))))
                        nil))

        effect-ids (mapv (fn [effect-index] [:effect effect-index]) (range (count effects)))

        check-node! (fn [node-id]
                      (let [actual @(@node-by-id node-id)
                            expected ((expected-values spec @model) node-id)]
                        (when (not= actual expected)
                          (report! :mismatches {:node node-id
                                                :actual actual
                                                :expected expected
                                                :state @model}))))]

    (doseq [[node-id {:keys [kind] :as node-spec}] (map-indexed vector nodes)]
      (let [run-fn (instrument node-id kind (node-body node-spec))]
        (swap! node-by-id assoc node-id (case kind
                                          :memo    (sr/create-memo run-fn)
                                          :derived (sr/create-derived run-fn)))))
    (doseq [[effect-index effect-spec] (map-indexed vector effects)]
      (let [effect-id (effect-ids effect-index)]
        (swap! node-by-id assoc effect-id (sr/create-effect (instrument effect-id :effect
                                                                        (effect-body effect-index effect-spec))))))

    (try
      ;; First run of the effects
      (doseq [effect-id effect-ids]
        @(@node-by-id effect-id))

      (doseq [[op a b] ops]
        (case op
          :write (write! a b)
          :deref (check-node! a)
          :flush (sr/re-run-stale-effectful-nodes)))

      ;; Settle the effects
      (loop [n-flushes 0]
        (when-not (every? (fn [effect-id] (= :up-to-date (sr/-get-status (@node-by-id effect-id))))
                          effect-ids)
          (if (< n-flushes max-settle-flushes)
            (do (sr/re-run-stale-effectful-nodes)
                (recur (inc n-flushes)))
            (report! :not-settled {:statuses (mapv (fn [effect-id] (sr/-get-status (@node-by-id effect-id)))
                                                   effect-ids)}))))

      ;; Effects saw the latest values
      (let [expected (expected-values spec @model)]
        (doseq [[effect-index {:keys [deps]}] (map-indexed vector effects)]
          (let [seen (@effect-seen effect-index)
                expected-seen (mapv expected deps)]
            (when (not= seen expected-seen)
              (report! :effect-mismatches {:effect effect-index
                                           :seen seen
                                           :expected expected-seen
                                           :state @model})))))

      ;; Every node derefs to its correct value
      (doseq [node-id (range (count nodes))]
        (check-node! node-id))

      @problems

      (finally
        ;; The list of stale effects is global, it must not leak to the next scenarios.
        (doseq [effect-id effect-ids]
          (sr/dispose (@node-by-id effect-id)))))))

;; ----------------------------------------------
;; Properties

(def num-tests #?(:clj 1000 :cljs 300))

(defn- has-no [problem-key]
  (prop/for-all [[spec ops] gen-scenario]
    (empty? (problem-key (run-scenario spec ops)))))

(defn- check [property]
  (let [result (tc/quick-check num-tests property)]
    (is (:pass? result)
        (pr-str (select-keys result [:seed :fail :shrunk])))))

(deftest every-node-derefs-to-its-correct-value
  (check (has-no :mismatches)))

(deftest effects-see-the-latest-values
  (check (prop/for-all [[spec ops] gen-scenario]
           (let [problems (run-scenario spec ops)]
             (and (empty? (:not-settled problems))
                  (empty? (:effect-mismatches problems)))))))

(deftest no-redundant-runs
  (check (has-no :redundant-runs)))
