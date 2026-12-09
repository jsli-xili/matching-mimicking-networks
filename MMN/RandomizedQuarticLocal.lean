/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.EdgeListGraph
import MMN.SafePairDeletion
import MMN.CloneAll
import MMN.ColumnSelection
import Mathlib.Tactic

/-!
# State preservation under cross-edge addition
-/

namespace MMN.RandomizedQuartic
open scoped Classical

/-- If a pair repairs no infeasible state in the clone graph, a cross edge
may be added without changing any terminal state. -/
theorem safe_cross_add {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (u v a b : Vertex k n) (ha : a ∈ away u v) (hb : b ∈ away u v)
    (hab : a ≠ b) (hau : G.Adj a u) (hbv : G.Adj b v)
    (hno : ∀ X : Finset (Fin k), ¬ Feasible G X →
      ¬ MatchingOn (clonePair G u v) (cloneState (retained (n := n) X))) :
    Equivalent G (G ⊔ SimpleGraph.edge a b) := by
  intro X
  constructor
  · exact feasible_mono le_sup_left
  · intro hgood
    by_contra hbad
    exact hno X hbad (matchingOn_clone_of_rejected_cross_edge G (retained X)
      ha hb hab hau hbv (fun h => hbad ((feasible_iff_matchingOn G X).mpr h))
      ((feasible_iff_matchingOn (G ⊔ SimpleGraph.edge a b) X).mp hgood))

/-- The concrete edge-list addition is the very same graph operation. -/
theorem safe_cross_add_edgeList {k n : ℕ} (G : EdgeListGraph k n)
    (u v a b : Vertex k n) (ha : a ∈ away u v) (hb : b ∈ away u v)
    (hab : a ≠ b) (hau : G.toGraph.Adj a u) (hbv : G.toGraph.Adj b v)
    (hno : ∀ X : Finset (Fin k), ¬ Feasible G.toGraph X →
      ¬ MatchingOn (clonePair G.toGraph u v) (cloneState (retained (n := n) X))) :
    Equivalent G.toGraph (G.addEdge (a,b)).toGraph := by
  rw [EdgeListGraph.toGraph_addEdge]
  exact safe_cross_add G.toGraph u v a b ha hb hab hau hbv hno

/-- Selecting an unmarked pair by column elimination rules out every clone
repair of that pair, provided the numerical representation preserves repairs. -/
theorem selectUnmarked_clone_safe {k n : ℕ}
    {F A P : Type*} [Field F] [DecidableEq F] [Fintype A] [DecidableEq A]
    [LinearOrder P]
    (G : SimpleGraph (Vertex k n)) (u v : P → Vertex k n)
    (col : P → A → F) (row : Finset (Fin k) → (A → F) →ₗ[F] F)
    (is : List A) (hmem : ∀ i : A, i ∈ is) (hlen : is.length = Fintype.card A)
    (S : Finset P) (R : ℕ) (hlarge : R * Fintype.card A < S.card)
    (hrep : ∀ X p, p ∈ S → ¬ Feasible G X →
      MatchingOn (clonePair G (u p) (v p)) (cloneState (retained (n := n) X)) →
      row X (col p) ≠ 0)
    (hbound : ∀ X, ¬ Feasible G X →
      (S.filter (fun p => row X (col p) ≠ 0)).card ≤ R) :
    ∃ p, selectUnmarked is col R S = some p ∧ p ∈ S ∧
      ∀ X, ¬ Feasible G X →
        ¬ MatchingOn (clonePair G (u p) (v p)) (cloneState (retained (n := n) X)) := by
  obtain ⟨p, hselect, hpS, hpzero⟩ := selectUnmarked_spec is hmem hlen col R S hlarge
  refine ⟨p, hselect, hpS, fun X hx hclone => ?_⟩
  exact hrep X p hpS hx hclone (hpzero (row X) (hbound X hx))

end MMN.RandomizedQuartic
