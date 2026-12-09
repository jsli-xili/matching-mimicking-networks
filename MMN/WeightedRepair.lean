/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RepairCountBridge
import MMN.WeightedCuts

/-!
# The cut budget for regular blocks

A nontrivial regular odd block consumes at least two units beyond the
internal degree whenever its cut is strict. The available excess comes
from unreserved vertices in the barrier and from terminal incidences.
-/

namespace MMN
open scoped BigOperators Classical

/-- Bound the large regular blocks by the weighted budget at the barrier. -/
theorem regularLargeCount_le_of_strict_cuts {k n : ℕ}
    {G : SimpleGraph (Vertex k n)} {X : Finset (Fin k)}
    (C : OddBarrier G (retained X)) (f : Vertex k n → Vertex k n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ)
    (hsym : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, ¬ G.Adj x y → w x y = 0)
    (hdeg : ∀ x ∈ retained (k := k) (n := n) ∅, weightedDegree w x = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hcut : ∀ c ∈ regularOdd C (retained ∅) f,
      2*(k-1) ≤ cutWeight w (C.D c))
    (hstrict : ∀ c ∈ regularOdd C (retained ∅) f, (C.D c).card ≠ 1 →
      2*(k-1) < cutWeight w (C.D c)) :
    2*(k-1)*(regularOdd C (retained ∅) f).card +
      2*regularLargeCount C (retained ∅) f ≤
      2*(k-1)*(internalBarrier C (retained ∅)).card + 2*r := by
  classical
  let I : Set (Vertex k n) := retained ∅
  let R := regularOdd C I f
  let B := internalBarrier C I
  let T : Finset (Vertex k n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let s := 2*(k-1)
  have hI (c : Fin C.m) (hc : c ∈ R) : (C.D c : Set (Vertex k n)) ⊆ I :=
    fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 x hx
  have hlocal (c : Fin C.m) (hc : c ∈ R) :
      s + 2*(if (C.D c).card ≠ 1 then 1 else 0) ≤ cutWeight w (C.D c) := by
    by_cases h : (C.D c).card = 1
    · simpa [h] using hcut c hc
    · have hsum : ∑ x ∈ C.D c, weightedDegree w x = (C.D c).card * s := by
        simp [Finset.sum_congr rfl (fun x hx => hdeg x (hI c hc hx)), s]
      have hEven : Even (∑ x ∈ C.D c, weightedDegree w x) := by
        rw [hsum]
        exact ⟨(C.D c).card * (k-1), by dsimp [s]; ring⟩
      have he := cutWeight_even w hsym (fun x => hsupp x x (G.irrefl)) (C.D c) hEven
      have hlt := hstrict c hc h
      obtain ⟨b,hb⟩ := he
      simp only [h, ne_eq, not_false_eq_true, if_true]
      dsimp [s]
      omega
  have hlo := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlo
  have hlarge : (∑ c ∈ R, if (C.D c).card ≠ 1 then (1 : ℕ) else 0) =
      regularLargeCount C I f := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [regularLargeCount]
    exact Finset.card_bij (fun c hc => ⟨c,(Finset.mem_filter.mp hc).1⟩)
      (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩)
      (fun a _ b _ h => congrArg Subtype.val h)
      (fun a ha => ⟨a.val, Finset.mem_filter.mpr ⟨a.prop,(Finset.mem_filter.mp ha).2⟩,
        Subtype.ext rfl⟩)
  rw [hlarge] at hlo
  have hlo' : s * R.card + 2*regularLargeCount C I f ≤ ∑ c ∈ R, cutWeight w (C.D c) := by
    simpa [Nat.mul_comm R.card s] using hlo
  have hdis : (R : Set (Fin C.m)).PairwiseDisjoint C.D :=
    fun c _ d _ h => C.Ddis c d h
  have hout (c : Fin C.m) (_ : c ∈ R) (x : Vertex k n) (hx : x ∈ C.D c)
      (y : Vertex k n) (hy : y ∉ C.D c) (hA : y ∉ B ∪ T) : w x y = 0 := by
    apply hsupp
    intro hxy
    cases y with
    | inl t =>
      exact hA (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨t, Finset.mem_univ _,rfl⟩))
    | inr i =>
      apply hy
      apply C.Dclosed c x hx (.inr i) trivial hxy
      intro hb
      exact hA (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,trivial⟩))
  have hu := sum_cutWeight_le w hsym R C.D (B ∪ T) hdis hout
  have hB : ∑ x ∈ B, weightedDegree w x = B.card * s := by
    have h (x : Vertex k n) (hx : x ∈ B) := hdeg x ((Finset.mem_filter.mp hx).2)
    rw [Finset.sum_congr rfl h]
    simp [s]
  have hT : ∑ x ∈ T, weightedDegree w x ≤ 2*r := by
    simpa only [T, Finset.sum_map, Function.Embedding.coeFn_mk] using hterm
  have hBT : ∑ x ∈ B ∪ T, weightedDegree w x ≤ B.card * s + 2*r := by
    have hdisBT : Disjoint B T := by
      apply Finset.disjoint_left.mpr
      intro x hx ht
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp ht
      have htI := (Finset.mem_filter.mp hx).2
      simp [I, retained] at htI
    rw [Finset.sum_union hdisBT, hB]
    exact Nat.add_le_add_left hT _
  rw [mul_comm B.card s] at hBT
  exact hlo'.trans (hu.trans hBT)

/-- When no tight regular cut exists, the degree budget bounds all repairs of a
state with a Tutte deficiency of at least two. -/
theorem bypass_repair_count_of_strict_cuts {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (X : Finset (Fin k)) (C : OddBarrier G (retained X)) (hdef : C.B.card + 2 ≤ C.m)
    (hk : 2 ≤ k) (w : Vertex k n → Vertex k n → ℕ) (r : ℕ)
    (hsym : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, ¬ G.Adj x y → w x y = 0)
    (hdeg : ∀ x ∈ retained (k := k) (n := n) ∅, weightedDegree w x = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hcut : ∀ c ∈ regularOdd C (retained ∅) (fixedPairMate pair),
      2*(k-1) ≤ cutWeight w (C.D c))
    (hstrict : ∀ c ∈ regularOdd C (retained ∅) (fixedPairMate pair), (C.D c).card ≠ 1 →
      2*(k-1) < cutWeight w (C.D c)) :
    (bypassRepairSet G pair X).card ≤ 2*k*(k-2)+r := by
  classical
  let I : Set (Vertex k n) := retained ∅
  let f := fixedPairMate (k := k) pair
  let B := internalBarrier C I
  let R := regularOdd C I f
  let T : Finset (Vertex k n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hI : I ⊆ retained X := by
    intro x hx
    cases x with
    | inl t => exact False.elim (by simpa [I, retained] using hx)
    | inr i => trivial
  have hT : ∀ x ∈ retained X, x ∉ I → x ∈ T := by
    intro x _ hx
    cases x with
    | inl t => exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
    | inr i => exact False.elim (hx trivial)
  have hm := fixedPairMate_matching G pair hedge
  have hf := fixedPairMate_involutive (k := k) pair
  have hbudget : B.card - R.card ≤ 2*(k-2) :=
    single_cross_budget_of_deficiency C T k hI hT (by simp [T]) f hf hm 2 hdef hk
  obtain ⟨a, ha, hroot⟩ := regular_roots_exist C hI f hf hm
  have hRB : R.card ≤ B.card :=
    Finset.card_le_card_of_injective (f := fun c : R => (⟨a c, (hroot c).2.1⟩ : B))
      (fun c d h => ha (congrArg Subtype.val h))
  have hbalance := regularLargeCount_le_of_strict_cuts C f w r hsym hsupp hdeg hterm hcut hstrict
  change 2*(k-1)*R.card + 2*regularLargeCount C I f ≤ 2*(k-1)*B.card + 2*r at hbalance
  have heq : 2*(k-1)*B.card = 2*(k-1)*(B.card-R.card) + 2*(k-1)*R.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hRB]
  rw [heq] at hbalance
  have hlarge : regularLargeCount C I f ≤ (k-1)*(B.card-R.card) + r := by
    simp only [Nat.mul_assoc] at hbalance
    omega
  have hmul := Nat.mul_le_mul_left (k-1) hbudget
  have hrep := bypass_repair_le_unreserved_add_large G pair hedge X C
  change (bypassRepairSet G pair X).card ≤ B.card - R.card + regularLargeCount C I f at hrep
  have hfactor : 2*(k-2)+(k-1)*(2*(k-2)) = 2*k*(k-2) := by
    calc
      _ = (k-1+1)*(2*(k-2)) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]; ring
  omega

end MMN
