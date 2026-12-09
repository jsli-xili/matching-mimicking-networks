/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ActualBarrierBudget

/-!
# Regular odd blocks

Establishes matching-partner structure and root-selection properties for regular
components outside a Tutte barrier.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A regular odd block has one crossing edge of the fixed matching. Its interior is closed
    under that matching after removing the root. -/
theorem regular_odd_root {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (hI : I ⊆ S)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (c : Fin C.m) (hc : c ∈ regularOdd C I f) :
    ∃ a : V, crossingEndpoints C I f c = {a} ∧ a ∈ internalBarrier C I ∧
      f a ∈ C.D c ∧ (C.D c : Set V) ⊆ I ∧
      MatchingOn G ((C.D c : Set V) \ {f a}) := by
  classical
  have hc' := Finset.mem_filter.mp hc
  have hg : (C.D c : Set V) ⊆ I := by
    intro x hx
    exact (Finset.mem_filter.mp hc'.1).2 x hx
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc'.2
  have ham : a ∈ crossingEndpoints C I f c := by rw [ha]; simp
  have ha' := Finset.mem_filter.mp ham
  refine ⟨a,ha,ha'.1,ha'.2,hg,⟨f,hf,?_⟩⟩
  intro x hx
  have hxm := hm x (hg hx.1)
  refine ⟨hxm.1,?_,?_⟩
  · by_contra hn
    have hB : f x ∈ C.B := by
      by_contra hnot
      exact hn (C.Dclosed c x hx.1 (f x) (hI hxm.2) hxm.1 hnot)
    have hcross : f x ∈ crossingEndpoints C I f c := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hB,hxm.2⟩,?_⟩
      rw [hf]
      exact hx.1
    have he : f x = a := by simpa only [ha,Finset.mem_singleton] using hcross
    apply hx.2
    change x = f a
    rw [← he,hf]
  · intro h
    have he : f x = f a := h
    have hxa : x = a := hf.injective he
    exact C.Dout c x hx.1 (by rw [hxa]; exact (Finset.mem_filter.mp ha'.1).1)

/-- The unique crossing endpoints in the barrier are distinct for disjoint regular blocks. -/
theorem regular_root_partners_injective {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (f : V → V)
    (a : (regularOdd C I f) → V)
    (ha : ∀ c, crossingEndpoints C I f c.val = {a c}) :
    Function.Injective a := by
  intro c d h
  by_contra hne
  have hcd : c.val ≠ d.val := fun h => hne (Subtype.ext h)
  have hc : a c ∈ crossingEndpoints C I f c.val := by rw [ha]; simp
  have hd : a d ∈ crossingEndpoints C I f d.val := by rw [ha]; simp
  have hc' := (Finset.mem_filter.mp hc).2
  have hd' := (Finset.mem_filter.mp hd).2
  exact Finset.disjoint_left.mp (C.Ddis c.val d.val hcd) hc' (by rw [h]; exact hd')

/-- The interior of a regular block admits a perfect matching. -/
theorem regular_roots_exist {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (hI : I ⊆ S)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) :
    ∃ a : (regularOdd C I f) → V, Function.Injective a ∧
      ∀ c, crossingEndpoints C I f c.val = {a c} ∧
        a c ∈ internalBarrier C I ∧ f (a c) ∈ C.D c.val ∧
        (C.D c.val : Set V) ⊆ I ∧ MatchingOn G ((C.D c.val : Set V) \ {f (a c)}) := by
  classical
  have hex (c : (regularOdd C I f)) := regular_odd_root C hI f hf hm c.val c.prop
  choose a ha using hex
  exact ⟨a,regular_root_partners_injective C f a (fun c => (ha c).1),ha⟩

end MMN
