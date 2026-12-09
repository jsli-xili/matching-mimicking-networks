/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RegularBlocks
import MMN.NormalizedCounting
import Mathlib.Tactic.Choose

/-!
# Repair-count bridge

Relates the fixed internal matching and bypass swaps to the rank-based count of repair
witnesses.
-/

namespace MMN
open scoped Classical

/-- The exact given internal pairing, extended by fixed points on terminals. -/
def fixedPairMate {k n p : ℕ} (e : Fin p × Bool ≃ Fin n) : Vertex k n → Vertex k n
  | .inl t => .inl t
  | .inr i => .inr (e ((e.symm i).1, !(e.symm i).2))

theorem fixedPairMate_on_pair {k n p : ℕ} (e : Fin p × Bool ≃ Fin n)
    (j : Fin p) (b : Bool) : fixedPairMate (k := k) e (.inr (e (j,b))) =
      .inr (e (j,!b)) := by simp [fixedPairMate]

theorem fixedPairMate_involutive {k n p : ℕ} (e : Fin p × Bool ≃ Fin n) :
    Function.Involutive (fixedPairMate (k := k) e) := by
  intro x
  cases x with
  | inl t => rfl
  | inr i =>
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    cases b <;> simp only [fixedPairMate_on_pair, Bool.not_false, Bool.not_true]

theorem fixedPairMate_matching {k n p : ℕ} (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true)))) :
    ∀ x ∈ retained (k := k) (n := n) ∅,
      G.Adj x (fixedPairMate e x) ∧ fixedPairMate e x ∈ retained ∅ := by
  intro x hx
  cases x with
  | inl t => simp [retained] at hx
  | inr i =>
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    cases b <;> simp only [fixedPairMate_on_pair, Bool.not_false, Bool.not_true]
    · exact ⟨hedge j,trivial⟩
    · exact ⟨(hedge j).symm,trivial⟩

theorem bypass_swap {V : Type*} (G : SimpleGraph V) (u v : V) :
    bypass G u v = bypass G v u := by
  ext x y
  simp only [bypass_adj,CrossAdj,away,Set.mem_setOf_eq]
  tauto

/-- Count the nonsingleton regular odd blocks. -/
noncomputable def regularLargeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} (C : OddBarrier G S) (I : Set V) (f : V → V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (regularOdd C I f)).filter
    (fun c => (C.D c.val).card ≠ 1)).card

/-- The regular-compression bound for nonsingleton regular odd blocks of a barrier,
    relative to the given internal matching. -/
def RegularCompressionBound : Prop :=
  ∀ (k n p : ℕ) (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n),
    0 < k → IsExtremal G →
    (∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true)))) →
    ∀ (X : Finset (Fin k)) (C : OddBarrier G (retained X)),
      regularLargeCount C (retained ∅) (fixedPairMate e) ≤ (5*k).choose 2

set_option maxHeartbeats 4000000 in
/-- The repair bound depends only on the regular blocks of the given barrier. -/
theorem bypass_repair_le_unreserved_add_large {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (C : OddBarrier G (retained X)) :
    (bypassRepairSet G e X).card ≤
      (internalBarrier C (retained ∅)).card - (regularOdd C (retained ∅) (fixedPairMate e)).card +
        regularLargeCount C (retained ∅) (fixedPairMate e) := by
  classical
  let I : Set (Vertex k n) := retained ∅
  let S : Set (Vertex k n) := retained X
  let f := fixedPairMate (k := k) e
  have hf := fixedPairMate_involutive (k := k) e
  have hm := fixedPairMate_matching G e hedge
  have hI : I ⊆ S := by
    intro x hx
    cases x with
    | inl t => simp [I,retained] at hx
    | inr i => trivial
  let R := regularOdd C I f
  let B := internalBarrier C I
  let small : Finset R := Finset.univ.filter (fun c => (C.D c.val).card = 1)
  let large : Finset R := Finset.univ.filter (fun c => (C.D c.val).card ≠ 1)
  obtain ⟨a,ha,har⟩ := regular_roots_exist C hI f hf hm
  let excluded := small.image a
  have hsub : excluded ⊆ B := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (har c).2.1
  have hsmall : excluded.card = small.card := Finset.card_image_of_injective _ ha
  have hsplit : small.card + large.card = R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
      (fun c => (C.D c.val).card = 1)
    simpa only [small,large,Finset.card_univ,Fintype.card_coe] using h
  let repairs := bypassRepairSet G e X
  let u (j : Fin p) : Vertex k n := .inr (e (j,false))
  let v (j : Fin p) : Vertex k n := .inr (e (j,true))
  have hex (j : repairs) : ∃ b : Bool, (if b then v j.val else u j.val) ∈ C.B := by
    by_contra! hn
    have hmatch := (Finset.mem_filter.mp j.prop).2
    exact (no_bypass_repair_outside_barrier G S C.B Finset.univ C.D
      (fun c _ => C.Dsub c) (fun c _ d _ h => C.Ddis c d h)
      (fun c _ => C.Dodd c) (fun c _ => C.Dclosed c)
      (by simpa using C.defect) (hedge j.val) trivial trivial
      (by simpa using hn false) (by simpa using hn true)) hmatch
  choose b hb using hex
  let x (j : repairs) : Vertex k n := .inr (e (j.val,b j))
  have hxB (j : repairs) : x j ∈ B := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,trivial⟩
    have h := hb j
    cases hbj : b j <;> simpa [x,hbj,u,v] using h
  have hxnot (j : repairs) : x j ∉ excluded := by
    intro h
    obtain ⟨c,hc,hcx⟩ := Finset.mem_image.mp h
    have hsing : (C.D c.val).card = 1 := (Finset.mem_filter.mp hc).2
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hsing
    have hroot : f (a c) = z := by
      have hr := (har c).2.2.1
      simpa only [hz,Finset.mem_singleton] using hr
    have hz' : C.D c.val = {f (x j)} := by rw [← hcx,hroot,hz]
    have hmatch := (Finset.mem_filter.mp j.prop).2
    have hbarr : x j ∈ C.B := (Finset.mem_filter.mp (hxB j)).1
    have hn := no_bypass_repair_singleton G S C.B Finset.univ C.D
      (fun c _ => C.Dsub c) (fun c _ => C.Dout c)
      (fun c _ d _ h => C.Ddis c d h) (fun c _ => C.Dodd c)
      (fun c _ => C.Dclosed c) (by simpa using C.defect)
      hbarr (Finset.mem_univ c.val) hz'
    cases hbj : b j
    · apply hn
      rw [show x j = u j.val by simp [x,u,hbj],
        show f (u j.val) = v j.val by simp [f,u,v,fixedPairMate_on_pair]]
      exact hmatch
    · apply hn
      rw [show x j = v j.val by simp [x,v,hbj],
        show f (v j.val) = u j.val by simp [f,u,v,fixedPairMate_on_pair],
        bypass_swap G (v j.val) (u j.val),
        show away (v j.val) (u j.val) = away (u j.val) (v j.val) by
          ext z; simp [away,and_comm]]
      exact hmatch
  let q : repairs → ↥(B \ excluded) := fun j => ⟨x j,Finset.mem_sdiff.mpr ⟨hxB j,hxnot j⟩⟩
  have hcount : repairs.card ≤ (B \ excluded).card := by
    apply Finset.card_le_card_of_injective (f := q)
    intro i j hij
    have h : x i = x j := congrArg Subtype.val hij
    have he : (i.val,b i) = (j.val,b j) := e.injective (Sum.inr.inj h)
    exact Subtype.ext (congrArg Prod.fst he)
  have hc := Finset.card_sdiff_of_subset hsub
  have htotal := Finset.card_le_card hsub
  have hrsub : R.card ≤ B.card := by
    let ar : R → B := fun c => ⟨a c,(har c).2.1⟩
    exact Finset.card_le_card_of_injective (f := ar) (fun c d h => ha (congrArg Subtype.val h))
  change repairs.card ≤ B.card - R.card + large.card
  rw [hc,hsmall] at hcount
  omega

set_option maxHeartbeats 4000000 in
/-- The repair bound depends only on the regular blocks of the given barrier. -/
theorem bypass_repair_le_of_barrier {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (C : OddBarrier G (retained X))
    (hsmallBlocks : regularLargeCount C (retained ∅) (fixedPairMate e) ≤ (5*k).choose 2) :
    (bypassRepairSet G e X).card ≤ repairBound k := by
  classical
  let T : Finset (Vertex k n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hI : retained (n := n) (∅ : Finset (Fin k)) ⊆ retained X := by
    intro x hx
    cases x with
    | inl t => simp [retained] at hx
    | inr i => trivial
  have hT : ∀ x ∈ retained (n := n) X, x ∉ retained ∅ → x ∈ T := by
    intro x _ hn
    cases x with
    | inl t => exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
    | inr i => exact False.elim (hn trivial)
  have hb := actual_single_cross_budget C T k hI hT (by simp [T])
    (fixedPairMate e) (fixedPairMate_involutive e) (fixedPairMate_matching G e hedge)
  have h := bypass_repair_le_unreserved_add_large G e hedge X C
  unfold repairBound
  omega

/-- Apply the barrier repair estimate to an extremal graph. -/
theorem bypass_repair_bound_of_regular_compression (hcomp : RegularCompressionBound) :
    BypassRepairBound := by
  classical
  intro k n p G e hk hext hedge X hbad _
  obtain ⟨C⟩ := exists_oddBarrier_of_no_matching G (retained X)
    (fun h => hbad ((feasible_iff_matchingOn G X).mpr h))
  exact bypass_repair_le_of_barrier G e hedge X C (hcomp k n p G e hk hext hedge X C)

/-- The regular-component bound implies the quartic existence theorem. -/
theorem mmn_of_regular_compression (h : RegularCompressionBound) : MMNStatement :=
  mmn_of_bypass_bound (bypass_repair_bound_of_regular_compression h)

end MMN
