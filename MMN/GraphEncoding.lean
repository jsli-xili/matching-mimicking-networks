/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedConstruction

/-! # Bounded edge-list representations

The public edge-list type permits repeated edges and loops. Rebuilding an
adjacency list bounds its length independently of these repetitions.
-/
namespace MMN.RandomizedQuartic
open EdgeListGraph
variable {k n : ℕ}

/-- Rebuild the graph from the fixed list of ordered vertex pairs. -/
def canonicalInput (G : EdgeListGraph k n) : EdgeListGraph k n :=
  fromAdjacency G.adjacent

@[simp] theorem canonicalInput_toGraph (G : EdgeListGraph k n) :
    (canonicalInput G).toGraph = G.toGraph := by
  ext a b
  rw [canonicalInput, fromAdjacency_adj, adjacent_eq_true, adjacent_eq_true]
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne,Or.inl h⟩

/-- The materialized list has at most the square of the order entries. -/
theorem canonicalInput_length (G : EdgeListGraph k n) :
    (canonicalInput G).edges.length ≤ (k+n)*(k+n) := by
  unfold canonicalInput fromAdjacency
  exact (List.length_filter_le ..).trans (le_of_eq (edgeCandidates_length k n))

/-- All edge-list length bounds below use the raw length on the input side;
only after this step may the graph order alone bound adjacency scans. -/
def canonicalSized (H : GraphWithSize k) : GraphWithSize k := ⟨H.1,canonicalInput H.2⟩

@[simp] theorem canonicalSized_size (H : GraphWithSize k) : (canonicalSized H).1 = H.1 := rfl

@[simp] theorem canonicalSized_toGraph (H : GraphWithSize k) :
    (canonicalSized H).2.toGraph = H.2.toGraph := canonicalInput_toGraph H.2

@[simp] theorem canonicalInput_orientedEdges (G : EdgeListGraph k n) :
    orientedEdges (canonicalInput G) = orientedEdges G := by
  ext e
  simp [orientedEdges,adjacent_eq_true]

@[simp] theorem canonicalSized_progress (N : ℕ) (H : GraphWithSize k) :
    graphProgress N (canonicalSized H) = graphProgress N H := by
  unfold graphProgress canonicalSized
  simp

/-- A terminal flip materializes a new list; the empty list of flips keeps
an already bounded input. Thus initialization and restoration preserve
this representation bound. -/
theorem flipEdgeListLabels_length (G : EdgeListGraph k n) (xs : List (Fin k))
    (hG : G.edges.length ≤ (k+n)*(k+n)) :
    (flipEdgeListLabels G xs).edges.length ≤
      (k+(n+xs.length))*(k+(n+xs.length)) := by
  cases xs with
  | nil => simpa [flipEdgeListLabels] using hG
  | cons t ts =>
    rw [flipEdgeListLabels]
    unfold flipEdgeList fromAdjacency
    exact (List.length_filter_le ..).trans (le_of_eq (edgeCandidates_length _ _))

theorem flipEdgeListSet_length (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (hG : G.edges.length ≤ (k+n)*(k+n)) :
    (flipEdgeListSet G Y).edges.length ≤
      (k+(n+Y.sort.length))*(k+(n+Y.sort.length)) := by
  unfold flipEdgeListSet
  exact flipEdgeListLabels_length G (Y.sort (fun a b : Fin k => a ≤ b)) hG

end MMN.RandomizedQuartic
