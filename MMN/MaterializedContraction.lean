/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CandidateGraph
import MMN.SingleCrossing

/-!
# Materializing a single-crossing contraction

The root neighbors are determined by principal matching decisions on the
current graph. One correctly evaluated assignment suffices for all such
queries.
-/

namespace MMN.RandomizedQuartic

/-- Materializing a root preserves every state with a one-crossing matching.
Every state of the replacement lifts back to the original graph. -/
theorem equivalent_materializeRoot_of_singleCrossing {k n : ℕ}
    (G : EdgeListGraph k n) (test : Finset (Vertex k n) → Bool)
    (htest : ∀ S, test S = true ↔ MatchingOn G.toGraph (S : Set _))
    (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅)
    (hcross : ∀ X, Feasible G.toGraph X → SingleCrossingMatching G.toGraph D (retained X)) :
    Equivalent G.toGraph (materializeRoot (fun _ => test) G D r).toGraph := by
  intro X
  rw [feasible_materializeRoot_on _ G htest D r hr hD X]
  have hDX : (D : Set (Vertex k n)) ⊆ retained X := by
    intro x hx
    have hi := hD hx
    cases x with
    | inl t => simp [retained] at hi
    | inr i => trivial
  letI : LinearOrder (Vertex k n) :=
    LinearOrder.lift' (Fintype.equivFin (Vertex k n)) (Fintype.equivFin (Vertex k n)).injective
  have he := matchingOn_rootQuotient_iff_of_singleCrossing hDX hr (fun h =>
    hcross X ((feasible_iff_matchingOn G.toGraph X).mpr h))
  exact (feasible_iff_matchingOn G.toGraph X).trans he.symm

end MMN.RandomizedQuartic
