/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.BarrierBudget

/-!
# Internal barrier budget

Count the crossing edges of the fixed internal matching and bound the unreserved
internal barrier vertices.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def terminalFreeOdd {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (I : Set V) : Finset (Fin C.m) := by
  classical
  exact Finset.univ.filter fun c => ∀ x ∈ C.D c, x ∈ I

noncomputable def internalBarrier {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (I : Set V) : Finset V := by
  classical
  exact C.B.filter fun x => x ∈ I

noncomputable def crossingEndpoints {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (I : Set V) (f : V → V) (c : Fin C.m) : Finset V := by
  classical
  exact (internalBarrier C I).filter fun x => f x ∈ C.D c

noncomputable def regularOdd {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) (I : Set V) (f : V → V) : Finset (Fin C.m) := by
  classical
  exact (terminalFreeOdd C I).filter fun c => (crossingEndpoints C I f c).card = 1

/-- Deficiency consumes part of the terminal budget for unreserved barrier vertices. -/
theorem single_cross_budget_of_deficiency {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (T : Finset V) (k : ℕ)
    (hI : I ⊆ S) (hT : ∀ x ∈ S, x ∉ I → x ∈ T) (hk : T.card ≤ k)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (d : ℕ) (hd : C.B.card + d ≤ C.m) (hdk : d ≤ k) :
    (internalBarrier C I).card - (regularOdd C I f).card ≤ 2*(k - d) := by
  classical
  let good := terminalFreeOdd C I
  let B := internalBarrier C I
  let cross := crossingEndpoints C I f
  have hg (c : Fin C.m) (hc : c ∈ good) : (C.D c : Set V) ⊆ I := by
    intro x hx
    exact (Finset.mem_filter.mp hc).2 x hx
  have hsub (c : Fin C.m) (_ : c ∈ good) : cross c ⊆ B := Finset.filter_subset _ _
  have hdis (c : Fin C.m) (_ : c ∈ good) (d : Fin C.m) (_ : d ∈ good) (hne : c ≠ d) :
      Disjoint (cross c) (cross d) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (C.Ddis c d hne)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hnonempty (c : Fin C.m) (hc : c ∈ good) : (cross c).Nonempty := by
    obtain ⟨x,hx,he⟩ := odd_block_has_exit G I (C.D c) (hg c hc) (C.Dodd c) f hf hm
    have hmate := hm x (hg c hc hx)
    have hB : f x ∈ C.B := by
      by_contra hn
      exact he (C.Dclosed c x hx (f x) (hI hmate.2) hmate.1 hn)
    refine ⟨f x,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hB,hmate.2⟩
    · rw [hf]
      exact hx
  let other := (Finset.univ : Finset (Fin C.m)) \ good
  have hex (c : other) : ∃ x ∈ C.D c.val, x ∈ T := by
    have hn : c.val ∉ good := (Finset.mem_sdiff.mp c.prop).2
    have hnot : ¬ ∀ x ∈ C.D c.val, x ∈ I := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push_neg at hnot
    obtain ⟨x,hx,hxi⟩ := hnot
    exact ⟨x,hx,hT x (C.Dsub c.val hx) hxi⟩
  choose x hx ht using hex
  let g : other → T := fun c => ⟨x c,ht c⟩
  have hother : other.card ≤ T.card := by
    apply Finset.card_le_card_of_injective (f := g)
    intro c d h
    by_contra hn
    have hne : c.val ≠ d.val := fun he => hn (Subtype.ext he)
    have he : x c = x d := congrArg Subtype.val h
    exact Finset.disjoint_left.mp (C.Ddis c.val d.val hne) (hx c)
      (by rw [he]; exact hx d)
  have hpart : other.card + good.card = C.m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
    simpa only [other,Finset.card_univ,Fintype.card_fin] using h
  have hBcard : B.card ≤ C.B.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hbudget : B.card ≤ good.card + (k - d) := by omega
  exact single_cross_budget B good cross (k - d) hsub hdis hnonempty hbudget

/-- Every terminal-free odd block uses at least one distinct endpoint in the internal
    barrier. Reserving the endpoints of the single-crossing blocks leaves at most `2*k`
    unreserved internal barrier vertices. -/
theorem actual_single_cross_budget {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (T : Finset V) (k : ℕ)
    (hI : I ⊆ S) (hT : ∀ x ∈ S, x ∉ I → x ∈ T) (hk : T.card ≤ k)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) :
    (internalBarrier C I).card - (regularOdd C I f).card ≤ 2*k := by
  simpa using single_cross_budget_of_deficiency C T k hI hT hk f hf hm 0
    (by simpa using C.defect.le) (Nat.zero_le k)

end MMN
