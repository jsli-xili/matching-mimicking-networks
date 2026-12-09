/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionLift
import MMN.Extremal

/-!
# Relabeling quotient states

Defines the state map induced by a quotient and proves its cardinality and
extremal-fiber properties.
-/

namespace MMN

/-- Optional terminal retention on a quotient with an arbitrary internal type. -/
def quotientState {k : ℕ} {U : Type*} (X : Finset (Fin k)) : Set (Fin k ⊕ U) :=
  {v | match v with
    | .inl t => t ∈ X
    | .inr _ => True}

/-- A terminal-label-preserving quotient automatically lifts every retained
state to exactly the original retained state. -/
theorem liftedState_quotientState {k n : ℕ} {U : Type*}
    (q : Vertex k n → Option (Fin k ⊕ U))
    (ht : ∀ t, q (.inl t) = some (.inl t))
    (hi : ∀ i : Fin n, q (.inr i) = none ∨ ∃ u : U, q (.inr i) = some (.inr u))
    (X : Finset (Fin k)) : liftedState q (quotientState X) = retained X := by
  ext x
  cases x with
  | inl t =>
    simp [liftedState,quotientState,retained,ht]
  | inr i =>
    rcases hi i with h | ⟨u,h⟩ <;> simp [liftedState,quotientState,retained,h]

/-- Relabel the quotient while preserving terminal labels to apply extremal order minimality. -/
theorem extremal_fiber_quotient_card {k n : ℕ} {U : Type*} [Fintype U]
    [LinearOrder U] [LinearOrder (Fin k ⊕ U)]
    (G : SimpleGraph (Vertex k n)) (hG : IsExtremal G)
    (q : Vertex k n → Option (Fin k ⊕ U))
    (ht : ∀ t, q (.inl t) = some (.inl t))
    (hi : ∀ i : Fin n, q (.inr i) = none ∨ ∃ u : U, q (.inr i) = some (.inr u))
    (hdel : MatchingOn G (deletedFiber q))
    (hforward : ∀ X : Finset (Fin k), MatchingOn G (retained X) →
      MatchingOn (fiberQuotient G q) (quotientState X)) :
    n ≤ Fintype.card U := by
  classical
  let m := Fintype.card U
  let e : Vertex k m ≃ (Fin k ⊕ U) :=
    Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin U).symm
  let H : SimpleGraph (Vertex k m) := (fiberQuotient G q).comap e
  have he (X : Finset (Fin k)) : e ⁻¹' quotientState X = retained X := by
    ext v
    cases v <;> rfl
  have heq : Equivalent G H := by
    intro X
    rw [feasible_iff_matchingOn,feasible_iff_matchingOn]
    change MatchingOn G (retained X) ↔ MatchingOn ((fiberQuotient G q).comap e) (retained X)
    have htransport : MatchingOn ((fiberQuotient G q).comap e) (retained X) ↔
        MatchingOn (fiberQuotient G q) (quotientState X) := by
      rw [← he X]
      exact matchingOn_comap_equiv e _ _
    constructor
    · intro h
      exact htransport.mpr (hforward X h)
    · intro h
      have hl := matchingOn_fiberQuotient_lift G q (quotientState X) hdel (htransport.mp h)
      rw [liftedState_quotientState q ht hi X] at hl
      exact hl
  exact hG.1 H heq

end MMN
