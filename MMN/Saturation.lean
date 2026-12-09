/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.EdgeListGraph
import MMN.StateSearch

/-!
# State-family saturation

Defines the matching oracle, rejected-edge witnesses, and the saturation pass that adds
every safe missing edge.
-/

open scoped symmDiff

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

/-- A Boolean decision procedure for terminal-state feasibility on an edge-list graph. -/
abbrev StateOracle (k n : ℕ) := EdgeListGraph k n → Finset (Fin k) → Bool

def StateOracleCorrect (oracle : StateOracle k n) : Prop :=
  ∀ G X, oracle G X = true ↔ Feasible G.toGraph X

abbrev Rejection (k n : ℕ) := Edge k n × Finset (Fin k)

structure SaturationResult (k n : ℕ) where
  graph : EdgeListGraph k n
  rejected : List (Rejection k n)
  tests : ℕ

/-- A rejection witness is stored in the graph's own terminal coordinates. -/
def RejectionValid (G : EdgeListGraph k n) (w : Rejection k n) : Prop :=
  ¬ Feasible G.toGraph w.2 ∧ Feasible (G.addEdge w.1).toGraph w.2

def edgeComparison (oracle : StateOracle k n) (labels : List (Fin k))
    (Y : Finset (Fin k)) (b : ℕ) (G : EdgeListGraph k n) (e : Edge k n) :
    StateSearchResult (Fin k) :=
  compareStates (oracle G) (oracle (G.addEdge e)) labels Y b

/-- One fixed traversal of the supplied candidate pairs. Each comparison visits
at most the bounded number of states; each such visit uses two oracle decisions. -/
def saturate (oracle : StateOracle k n) (labels : List (Fin k))
    (Y : Finset (Fin k)) (b : ℕ) :
    List (Edge k n) → EdgeListGraph k n → SaturationResult k n
  | [], G => ⟨G, [], 0⟩
  | e :: es, G =>
    if e.1 = e.2 ∨ G.adjacent e.1 e.2 = true then
      saturate oracle labels Y b es G
    else
      let c := edgeComparison oracle labels Y b G e
      match c.witness with
      | none =>
        let R := saturate oracle labels Y b es (G.addEdge e)
        ⟨R.graph, R.rejected, c.tests + R.tests⟩
      | some Z =>
        let R := saturate oracle labels Y b es G
        ⟨R.graph, (e, Z ∆ Y) :: R.rejected, c.tests + R.tests⟩

/-- The exact outside-domain condition required for a bounded comparison.
For the full search it is vacuous; for the parameter-sensitive search it is
established using the maximum feasible cardinality growth bound. -/
def EdgeComparisonComplete (oracle : StateOracle k n) (base : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) : Prop :=
  ∀ G, Equivalent base.toGraph G.toGraph → ∀ e Z,
    b < (Z : Finset (Fin k)).card → oracle G (Z ∆ Y) = oracle (G.addEdge e) (Z ∆ Y)

private theorem edgeComparison_safe (oracle : StateOracle k n) (hok : StateOracleCorrect oracle)
    (labels : List (Fin k)) (hl : ∀ t : Fin k, t ∈ labels)
    (Y : Finset (Fin k)) (b : ℕ) (G : EdgeListGraph k n) (e : Edge k n)
    (hout : ∀ Z : Finset (Fin k), b < Z.card →
      oracle G (Z ∆ Y) = oracle (G.addEdge e) (Z ∆ Y))
    (h : (edgeComparison oracle labels Y b G e).witness = none) :
    Equivalent G.toGraph (G.addEdge e).toGraph := by
  have he := (compareStates_exact (oracle G) (oracle (G.addEdge e)) labels Y b hl hout).mp h
  intro X
  rw [← hok G X, ← hok (G.addEdge e) X, he X]

private theorem edgeComparison_rejected (oracle : StateOracle k n) (hok : StateOracleCorrect oracle)
    (labels : List (Fin k)) (Y : Finset (Fin k)) (b : ℕ)
    (G : EdgeListGraph k n) (e : Edge k n) (Z : Finset (Fin k))
    (h : (edgeComparison oracle labels Y b G e).witness = some Z) :
    RejectionValid G (e, Z ∆ Y) := by
  have hd := (searchStates_sound
    (fun U => oracle G (U ∆ Y) != oracle (G.addEdge e) (U ∆ Y)) labels b ∅ Z h).2
  change ¬ Feasible G.toGraph (Z ∆ Y) ∧ Feasible (G.addEdge e).toGraph (Z ∆ Y)
  have hmono : Feasible G.toGraph (Z ∆ Y) → Feasible (G.addEdge e).toGraph (Z ∆ Y) :=
    feasible_mono (G.le_addEdge e)
  cases h₁ : oracle G (Z ∆ Y) <;> cases h₂ : oracle (G.addEdge e) (Z ∆ Y)
  · simp [h₁, h₂] at hd
  · refine ⟨?_, (hok _ _).mp h₂⟩
    intro hf
    have hh := (hok _ _).mpr hf
    simp [h₁] at hh
  · have hh := (hok _ _).mpr (hmono ((hok _ _).mp h₁))
    simp [h₂] at hh
  · simp [h₁, h₂] at hd

theorem RejectionValid.persist {G H : EdgeListGraph k n} (hle : G.toGraph ≤ H.toGraph)
    (heq : Equivalent G.toGraph H.toGraph) {w : Rejection k n} (hw : RejectionValid G w) :
    RejectionValid H w := by
  rcases w with ⟨e, X⟩
  have hgood : Feasible (G.toGraph ⊔ SimpleGraph.edge e.1 e.2) X := by
    simpa only [toGraph_addEdge] using hw.2
  have h := rejected_edge_witness_persists hle heq e.1 e.2 X hw.1 hgood
  exact ⟨h.1, by simpa only [toGraph_addEdge] using h.2⟩

structure SaturationSpec (G : EdgeListGraph k n) (es : List (Edge k n))
    (R : SaturationResult k n) : Prop where
  le_graph : G.toGraph ≤ R.graph.toGraph
  equivalent : Equivalent G.toGraph R.graph.toGraph
  valid : ∀ w ∈ R.rejected, RejectionValid R.graph w
  covered : ∀ e ∈ es, e.1 ≠ e.2 → ¬ R.graph.toGraph.Adj e.1 e.2 →
    ∃ X, (e, X) ∈ R.rejected

/-- Saturation preserves the state family and certifies every missing edge
among the candidates by a saved rejection. -/
theorem saturate_spec (oracle : StateOracle k n) (hok : StateOracleCorrect oracle)
    (labels : List (Fin k)) (hl : ∀ t : Fin k, t ∈ labels)
    (Y : Finset (Fin k)) (b : ℕ) (base : EdgeListGraph k n)
    (hout : EdgeComparisonComplete oracle base Y b)
    (es : List (Edge k n)) (G : EdgeListGraph k n)
    (hbase : Equivalent base.toGraph G.toGraph) :
    SaturationSpec G es (saturate oracle labels Y b es G) := by
  induction es generalizing G with
  | nil =>
    refine ⟨le_rfl, fun _ => Iff.rfl, ?_, ?_⟩
    · simp [saturate]
    · simp
  | cons e es ih =>
    by_cases hs : e.1 = e.2 ∨ G.adjacent e.1 e.2 = true
    · have hr := ih G hbase
      simp only [saturate, if_pos hs]
      refine ⟨hr.le_graph, hr.equivalent, hr.valid, ?_⟩
      intro f hf hne hmiss
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases hs with he | ha
        · exact False.elim (hne he)
        · exact False.elim (hmiss (hr.le_graph ((adjacent_eq_true _ _ _).mp ha)))
      · exact hr.covered f hf hne hmiss
    · cases hc : (edgeComparison oracle labels Y b G e).witness with
      | none =>
        have he := edgeComparison_safe oracle hok labels hl Y b G e (hout G hbase e) hc
        have hr := ih (G.addEdge e) (fun X => (hbase X).trans (he X))
        simp only [saturate, if_neg hs, hc]
        refine ⟨(G.le_addEdge e).trans hr.le_graph, fun X => (he X).trans (hr.equivalent X),
          hr.valid, ?_⟩
        intro f hf hne hmiss
        rcases List.mem_cons.mp hf with rfl | hf
        · exact False.elim (hmiss (hr.le_graph (G.addEdge_adj f hne)))
        · exact hr.covered f hf hne hmiss
      | some Z =>
        have hv := edgeComparison_rejected oracle hok labels Y b G e Z hc
        have hr := ih G hbase
        simp only [saturate, if_neg hs, hc]
        refine ⟨hr.le_graph, hr.equivalent, ?_, ?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hv.persist hr.le_graph hr.equivalent
          · exact hr.valid w hw
        · intro f hf hne hmiss
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨Z ∆ Y, by simp⟩
          · obtain ⟨X, hX⟩ := hr.covered f hf hne hmiss
            exact ⟨X, List.mem_cons_of_mem _ hX⟩

/-- At most one comparison for each candidate in the fixed list. -/
theorem saturate_tests_le (oracle : StateOracle k n) (labels : List (Fin k))
    (Y : Finset (Fin k)) (b : ℕ) (es : List (Edge k n)) (G : EdgeListGraph k n) :
    (saturate oracle labels Y b es G).tests ≤ es.length * stateLeaves labels.length b := by
  induction es generalizing G with
  | nil => simp [saturate]
  | cons e es ih =>
    have hc : (edgeComparison oracle labels Y b G e).tests ≤ stateLeaves labels.length b :=
      searchStates_tests_le _ _ _ _
    by_cases hs : e.1 = e.2 ∨ G.adjacent e.1 e.2 = true
    · simp only [saturate, if_pos hs, List.length_cons, Nat.succ_mul]
      exact (ih G).trans (Nat.le_add_right _ _)
    · cases h : (edgeComparison oracle labels Y b G e).witness with
      | none =>
        simp only [saturate, if_neg hs, h, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (edgeComparison oracle labels Y b G e).tests]
        exact Nat.add_le_add (ih (G.addEdge e)) hc
      | some Z =>
        simp only [saturate, if_neg hs, h, List.length_cons, Nat.succ_mul]
        rw [Nat.add_comm (edgeComparison oracle labels Y b G e).tests]
        exact Nat.add_le_add (ih G) hc

theorem saturate_rejected_length_le (oracle : StateOracle k n) (labels : List (Fin k))
    (Y : Finset (Fin k)) (b : ℕ) (es : List (Edge k n)) (G : EdgeListGraph k n) :
    (saturate oracle labels Y b es G).rejected.length ≤ es.length := by
  induction es generalizing G with
  | nil => simp [saturate]
  | cons e es ih =>
    by_cases hs : e.1 = e.2 ∨ G.adjacent e.1 e.2 = true
    · simp only [saturate, if_pos hs, List.length_cons]
      exact (ih G).trans (Nat.le_succ _)
    · cases h : (edgeComparison oracle labels Y b G e).witness with
      | none =>
        simp only [saturate, if_neg hs, h, List.length_cons]
        exact (ih (G.addEdge e)).trans (Nat.le_succ _)
      | some Z =>
        simp only [saturate, if_neg hs, h, List.length_cons]
        exact Nat.succ_le_succ (ih G)

/-- The all-pairs pass on the canonical terminal list. -/
def saturateGraph (oracle : StateOracle k n) (Y : Finset (Fin k)) (b : ℕ)
    (G : EdgeListGraph k n) : SaturationResult k n :=
  saturate oracle (List.ofFn (fun t : Fin k => t)) Y b (edgeCandidates k n) G

theorem saturateGraph_spec (oracle : StateOracle k n) (hok : StateOracleCorrect oracle)
    (Y : Finset (Fin k)) (b : ℕ) (G : EdgeListGraph k n)
    (hout : EdgeComparisonComplete oracle G Y b) :
    SaturationSpec G (edgeCandidates k n) (saturateGraph oracle Y b G) := by
  apply saturate_spec oracle hok _ _ Y b G hout _ G (fun _ => Iff.rfl)
  intro t
  simp [List.mem_ofFn]

theorem saturateGraph_tests_le (oracle : StateOracle k n) (Y : Finset (Fin k))
    (r : ℕ) (G : EdgeListGraph k n) :
    (saturateGraph oracle Y (min k (r + 2)) G).tests ≤
      (k + n) * (k + n) * stateBudget k r := by
  simpa [saturateGraph, stateBudget, stateLeaves_eq_choosePrefix] using
    saturate_tests_le oracle (List.ofFn (fun t : Fin k => t)) Y
      (min k (r + 2)) (edgeCandidates k n) G

/-- No step inserts more than one edge into the explicit representation. -/
theorem saturate_edges_length_le (oracle : StateOracle k n) (labels : List (Fin k))
    (Y : Finset (Fin k)) (b : ℕ) (es : List (Edge k n)) (G : EdgeListGraph k n) :
    (saturate oracle labels Y b es G).graph.edges.length ≤ G.edges.length + es.length := by
  induction es generalizing G with
  | nil => simp [saturate]
  | cons e es ih =>
    by_cases hs : e.1 = e.2 ∨ G.adjacent e.1 e.2 = true
    · simp only [saturate, if_pos hs, List.length_cons]
      have h := ih G
      omega
    · cases h : (edgeComparison oracle labels Y b G e).witness with
      | none =>
        simp only [saturate, if_neg hs, h, List.length_cons]
        have hh := ih (G.addEdge e)
        have hlen : (G.addEdge e).edges.length = G.edges.length + 1 := rfl
        omega
      | some Z =>
        simp only [saturate, if_neg hs, h, List.length_cons]
        have hh := ih G
        omega

end MMN
