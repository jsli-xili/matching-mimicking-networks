/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.SingleBlock
import MMN.RepairCountBridge

/-!
# Safe local candidates

Selects a regular odd block and root whose replacement preserves the feasible-state
family under the repair-count hypothesis.
-/

namespace MMN
open scoped Classical

/-- The candidate is a specific regular odd block of the supplied barrier,
with the root given by its crossing matching edge. -/
def SafeRegularCandidate {k n p : ℕ} (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n) (X : Finset (Fin k))
    (d : DecidableEq (Vertex k n)) : Prop :=
  letI : DecidableEq (Vertex k n) := d
  ∀ C : OddBarrier G (retained X),
    (5*k).choose 2 < regularLargeCount C (retained ∅) (fixedPairMate e) →
    ∃ c : regularOdd C (retained ∅) (fixedPairMate e), ∃ a : Vertex k n,
      a ∈ internalBarrier C (retained ∅) ∧ fixedPairMate e a ∈ C.D c.val ∧
      (C.D c.val : Set (Vertex k n)) ⊆ retained ∅ ∧ (C.D c.val).card ≠ 1 ∧
      ∀ Y : Finset (Fin k),
        (Feasible G Y ↔ MatchingOn
          (rootQuotient G (C.D c.val) (fixedPairMate e a))
          (rootState (C.D c.val) (fixedPairMate e a) (retained Y)))

private theorem safe_regular_candidate_with_order (k n p : ℕ)
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (o : LinearOrder (Vertex k n)) :
    SafeRegularCandidate G e X (@LinearOrder.toDecidableEq (Vertex k n) o) := by
  classical
  letI : LinearOrder (Vertex k n) := o
  letI : DecidableEq (Vertex k n) := @LinearOrder.toDecidableEq (Vertex k n) o
  unfold SafeRegularCandidate
  intro C hlarge
  let I : Set (Vertex k n) := retained ∅
  let f : Vertex k n → Vertex k n := fixedPairMate e
  have hf : Function.Involutive f := fixedPairMate_involutive (k := k) e
  have hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I := fixedPairMate_matching G e hedge
  have hI (Y : Finset (Fin k)) : I ⊆ retained Y := by
    intro x hx
    cases x with
    | inl t => simp [I,retained] at hx
    | inr i => trivial
  let T : Finset (Vertex k n) := Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩
  have hT (x : Vertex k n) : x ∈ T ↔ x ∉ I := by
    cases x with
    | inl t =>
      constructor
      · intro _
        simp [I,retained]
      · intro _
        exact Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩
    | inr i =>
      constructor
      · intro h
        obtain ⟨t,_,ht⟩ := Finset.mem_map.mp h
        cases ht
      · intro h
        exact False.elim (h trivial)
  have hTk : T.card ≤ k := by simp [T]
  obtain ⟨c,a,ha,hr,hD,hcard,hsafe⟩ := exists_safe_regular_block (I := I)
    C T k hT hTk (hI X) f hf hm hlarge
  exact ⟨c,a,ha,hr,hD,hcard,fun Y =>
    (feasible_iff_matchingOn G Y).trans (hsafe (retained Y) (hI Y))⟩

/-- Equip the finite vertex type with an order to apply the regular-block
    compression theorem and obtain the safe-candidate property. -/
theorem safe_regular_candidate {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) : SafeRegularCandidate G e X inferInstance := by
  let d : DecidableEq (Vertex k n) := inferInstance
  let ord : LinearOrder (Vertex k n) := LinearOrder.lift'
    (Fintype.equivFin (Vertex k n)) (Fintype.equivFin (Vertex k n)).injective
  have hd : @LinearOrder.toDecidableEq (Vertex k n) ord = d := by
    funext x y
    exact Subsingleton.elim _ _
  exact Eq.mp (congrArg (SafeRegularCandidate G e X) hd)
    (safe_regular_candidate_with_order k n p G e hedge X ord)

/-- An infeasible state with sufficiently many bypass repairers has a safe single-block
    candidate in its given odd barrier. -/
theorem exists_safe_candidate_of_many_repairs {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (C : OddBarrier G (retained X))
    (hrepair : repairBound k < (bypassRepairSet G e X).card) :
    ∃ c : regularOdd C (retained ∅) (fixedPairMate e), ∃ a : Vertex k n,
      a ∈ internalBarrier C (retained ∅) ∧ fixedPairMate e a ∈ C.D c.val ∧
      (C.D c.val : Set (Vertex k n)) ⊆ retained ∅ ∧ (C.D c.val).card ≠ 1 ∧
      ∀ Y : Finset (Fin k),
        (Feasible G Y ↔ MatchingOn
          (rootQuotient G (C.D c.val) (fixedPairMate e a))
          (rootState (C.D c.val) (fixedPairMate e a) (retained Y))) := by
  have hlarge : (5*k).choose 2 < regularLargeCount C (retained ∅) (fixedPairMate e) := by
    by_contra hn
    exact (not_lt_of_ge (bypass_repair_le_of_barrier G e hedge X C (le_of_not_gt hn))) hrepair
  exact safe_regular_candidate G e hedge X C hlarge

end MMN
