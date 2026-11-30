(ns signaali.reactive-property-test
  "Model-based property test: random graphs of states / memos / derived nodes / effects are exercised with random
   writes, reads and effect flushes. Every value observed through the reactive graph must be equal to the value
   obtained by evaluating the same graph from scratch."
  (:require [clojure.test.check.clojure-test :refer [defspec]]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [signaali.reactive :as sr]))

;; ----------------------------------------------
;; Graph description

;; Node indexes are 0..n-1. The first `n-states` nodes are states, the others are computed nodes whose dependencies
;; are always nodes with a lower index, so the graph is a DAG.

(def gen-computed-spec
  (gen/hash-map :kind (gen/elements [:memo :derived])
                :mode (gen/elements [:sum :branch :short-circuit])
                :raw-deps (gen/vector (gen/choose 0 1000) 1 3)))

(def gen-scenario
  (gen/hash-map
    :n-states (gen/choose 1 3)
    :computed (gen/vector gen-computed-spec 1 9)
    :effect-raw-deps (gen/vector (gen/choose 0 1000) 0 2)
    :ops (gen/vector (gen/one-of [(gen/tuple (gen/return :write) (gen/choose 0 1000) (gen/choose 0 4))
                                  (gen/tuple (gen/return :read) (gen/choose 0 1000))
                                  (gen/tuple (gen/return :flush))])
                     1 40)))

(defn- resolve-computed-specs
  "Returns the computed specs with their dependencies resolved to indexes lower than their own."
  [{:keys [n-states computed]}]
  (vec (map-indexed (fn [i spec]
                      (assoc spec :deps (mapv #(mod % (+ n-states i)) (:raw-deps spec))))
                    computed)))

;; The same function is used by the model and by the reactive nodes, only `read` differs.
;; The modes read a variable subset of the dependencies, so that the dynamic dependencies are exercised.
(defn- compute [{:keys [mode deps]} read]
  (case mode
    :sum
    (mod (reduce + (map read deps)) 3)

    :branch
    (let [a (read (first deps))]
      (if (even? a)
        (+ a (read (nth deps (mod 1 (count deps)))))
        (read (peek deps))))

    :short-circuit
    (let [a (read (first deps))]
      (if (zero? a)
        0
        (mod (inc (reduce + (map read (rest deps)))) 3)))))

;; ----------------------------------------------
;; Model

(defn- model-value [{:keys [n-states]} computed-specs states index]
  (letfn [(value-of [i]
            (if (< i n-states)
              (nth states i)
              (compute (nth computed-specs (- i n-states)) value-of)))]
    (value-of index)))

;; ----------------------------------------------
;; Scenario runner

(defn- run-scenario
  "Returns nil if the reactive graph always agrees with the model, otherwise a map describing the first mismatch."
  [{:keys [n-states effect-raw-deps ops] :as scenario}]
  (let [computed-specs (resolve-computed-specs scenario)
        n-nodes        (+ n-states (count computed-specs))
        states         (atom (vec (repeat n-states 0)))
        nodes          (atom (vec (repeatedly n-states #(sr/create-state 0))))
        _              (doseq [spec computed-specs]
                         (let [nodes-so-far @nodes
                               create (case (:kind spec)
                                        :memo    sr/create-memo
                                        :derived sr/create-derived)]
                           (swap! nodes conj (create (fn [] (compute spec #(deref (nth nodes-so-far %))))))))
        nodes          @nodes
        effects        (mapv (fn [raw-dep]
                               (let [dep  (mod raw-dep n-nodes)
                                     seen (atom ::never-run)]
                                 {:dep dep
                                  :seen seen
                                  :node (sr/create-effect (fn [] (reset! seen @(nth nodes dep))))}))
                             effect-raw-deps)
        model          (fn [index] (model-value scenario computed-specs @states index))
        check-read     (fn [op index]
                         (let [expected (model index)
                               actual   @(nth nodes index)]
                           (when-not (= expected actual)
                             {:op op :node index :expected expected :actual actual})))
        check-effects  (fn [op]
                         (some (fn [{:keys [dep seen]}]
                                 (let [expected (model dep)]
                                   (when-not (= expected @seen)
                                     {:op op :effect-on-node dep :expected expected :actual @seen})))
                               effects))]
    (try
      ;; The effects are run once, then they follow the graph.
      (doseq [{:keys [node]} effects]
        @node)
      (or (reduce (fn [_ op]
                    (let [failure (case (first op)
                                    :write (let [[_ raw-index value] op
                                                 index (mod raw-index n-states)]
                                             (swap! states assoc index value)
                                             (reset! (nth nodes index) value)
                                             nil)
                                    :read  (check-read op (mod (second op) n-nodes))
                                    :flush (do (sr/re-run-stale-effectful-nodes)
                                               (check-effects op)))]
                      (when (some? failure)
                        (reduced failure))))
                  nil
                  ops)
          ;; At the end, everything must agree.
          (some (fn [index] (check-read [:final-read] index)) (range n-nodes))
          (do (sr/re-run-stale-effectful-nodes)
              (check-effects [:final-flush])))
      (finally
        (doseq [{:keys [node]} effects]
          (sr/dispose node))))))

(defspec reactive-graph-agrees-with-model-test 10000
  (prop/for-all [scenario gen-scenario]
    (nil? (run-scenario scenario))))
