/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.StateGrowth
import Mathlib.Tactic.Choose

/-!
# Deficiency barriers

Builds a charge assignment from a maximum feasible state and derives the deficiency and
block-size bounds used to locate a barrier.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace OddBarrier

/-- Charge an odd block to an omitted vertex in it or to the other endpoint
of a matching edge from the block to the separator. -/
def charge {G : SimpleGraph V} (C : OddBarrier G (Set.univ : Set V)) (f : V → V)
    (E : Finset V) (c : Fin C.m) (z : V) : Prop :=
  (z ∈ E ∧ z ∈ C.D c) ∨ (z ∉ E ∧ z ∈ C.B ∧ f z ∈ C.D c)

theorem charge_exists {G : SimpleGraph V} (C : OddBarrier G Set.univ)
    (E : Finset V) (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ (E : Set V)ᶜ, G.Adj x (f x) ∧ f x ∈ (E : Set V)ᶜ)
    (c : Fin C.m) : ∃ z, C.charge f E c z := by
  by_cases he : ∃ z ∈ C.D c, z ∈ E
  · obtain ⟨z,hz,hze⟩ := he
    exact ⟨z,Or.inl ⟨hze,hz⟩⟩
  · have hsub : (C.D c : Set V) ⊆ (E : Set V)ᶜ := by
      intro z hz hze
      exact he ⟨z,hz,hze⟩
    obtain ⟨x,hx,hout⟩ := odd_block_has_exit G _ (C.D c) hsub (C.Dodd c) f hf hm
    have h := hm x (hsub hx)
    have hb : f x ∈ C.B := by
      by_contra hn
      exact hout (C.Dclosed c x hx (f x) (Set.mem_univ _) h.1 hn)
    exact ⟨f x,Or.inr ⟨h.2,hb,by rwa [hf x]⟩⟩

theorem charge_mem {G : SimpleGraph V} (C : OddBarrier G Set.univ)
    {f : V → V} {E : Finset V} {c : Fin C.m} {z : V}
    (h : C.charge f E c z) : z ∈ C.B ∪ E := by
  rcases h with h | h
  · exact Finset.mem_union_right _ h.1
  · exact Finset.mem_union_left _ h.2.1

theorem charge_unique_block {G : SimpleGraph V} (C : OddBarrier G Set.univ)
    {f : V → V} {E : Finset V} {c d : Fin C.m} {z : V}
    (hc : C.charge f E c z) (hd : C.charge f E d z) : c = d := by
  by_contra hne
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact Finset.disjoint_left.mp (C.Ddis c d hne) hc.2 hd.2
  · exact hd.1 hc.1
  · exact hc.1 hd.1
  · exact Finset.disjoint_left.mp (C.Ddis c d hne) hc.2.2 hd.2.2

/-- The deficit of any closed odd-block system is at most the number of
vertices omitted by a matching. -/
theorem deficiency_le {G : SimpleGraph V} (C : OddBarrier G Set.univ)
    (E : Finset V) (hm : MatchingOn G (E : Set V)ᶜ) : C.m ≤ (C.B ∪ E).card := by
  classical
  obtain ⟨f,hf,ha⟩ := hm
  choose z hz using C.charge_exists E f hf ha
  let g : Fin C.m → (C.B ∪ E : Finset V) := fun c => ⟨z c,C.charge_mem (hz c)⟩
  have hi : Function.Injective g := by
    intro c d h
    have he : z c = z d := congrArg Subtype.val h
    exact C.charge_unique_block (hz c) (he.symm ▸ hz d)
  rw [← Fintype.card_coe]
  simpa using Fintype.card_le_of_injective g hi

/-- At equality every separator vertex and every omitted vertex belongs to
exactly one odd block's charge, and each block has exactly one charge. -/
theorem exists_charge_equiv {G : SimpleGraph V} (C : OddBarrier G Set.univ)
    (E : Finset V) (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ (E : Set V)ᶜ, G.Adj x (f x) ∧ f x ∈ (E : Set V)ᶜ)
    (htight : C.m = C.B.card + E.card) :
    Disjoint C.B E ∧ ∃ e : Fin C.m ≃ (C.B ∪ E : Finset V),
      ∀ c z, C.charge f E c z ↔ (e c).val = z := by
  classical
  have hlo := C.deficiency_le E ⟨f,hf,hm⟩
  have hu := Finset.card_union_le C.B E
  have hcard : (C.B ∪ E).card = C.m := by omega
  have hdis : Disjoint C.B E := by
    apply Finset.disjoint_left.mpr
    intro z hb he
    have hi : 0 < (C.B ∩ E).card := Finset.card_pos.mpr ⟨z,Finset.mem_inter.mpr ⟨hb,he⟩⟩
    have hs := Finset.card_union_add_card_inter C.B E
    omega
  choose z hz using C.charge_exists E f hf hm
  let g : Fin C.m → (C.B ∪ E : Finset V) := fun c => ⟨z c,C.charge_mem (hz c)⟩
  have hi : Function.Injective g := by
    intro c d h
    have he : z c = z d := congrArg Subtype.val h
    exact C.charge_unique_block (hz c) (he.symm ▸ hz d)
  have hs : Function.Surjective g := by
    have hcard' : Fintype.card (Fin C.m) = Fintype.card (C.B ∪ E : Finset V) := by
      rw [Fintype.card_coe, hcard]
      simp
    by_contra hn
    exact (ne_of_lt (Fintype.card_lt_of_injective_not_surjective g hi hn)) hcard'
  let e := Equiv.ofBijective g ⟨hi,hs⟩
  refine ⟨hdis,e,fun c x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨d,hd⟩ := hs ⟨x,C.charge_mem hx⟩
    have he : z d = x := congrArg Subtype.val hd
    have hdc : d = c := C.charge_unique_block (he ▸ hz d) hx
    exact hdc ▸ he
  · intro h
    change z c = x at h
    exact h ▸ hz c

end OddBarrier

/-- On an even active set, the parity of the odd-component count forces a Tutte deficit of
    at least two. -/
theorem exists_even_deficiency_barrier (G : SimpleGraph V) (S : Set V)
    (heven : Even S.ncard) (hn : ¬ MatchingOn G S) :
    ∃ C : OddBarrier G S, C.B.card + 2 ≤ C.m := by
  obtain ⟨C, hC⟩ := exists_oddBarrier_with_even_deficiency G S hn
  exact ⟨C, hC heven⟩

end MMN
