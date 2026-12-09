/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RegularBlocks

/-!
# Background partition

Partitions vertices outside the barrier into the regular blocks used by the
component-compression argument.
-/

namespace MMN
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Outside the regular odd blocks and the internal barrier, split the
remaining internal vertices according to whether their fixed mate is in
the barrier. Those with a mate in the barrier have at most the number
of unreserved barrier vertices. The remainder is perfectly matched. -/
theorem background_partition {G : SimpleGraph V} {S I : Set V}
    (C : OddBarrier G S) (hI : I ⊆ S)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (a : (regularOdd C I f) → V) (ha : Function.Injective a)
    (har : ∀ c, crossingEndpoints C I f c.val = {a c} ∧
      a c ∈ internalBarrier C I ∧ f (a c) ∈ C.D c.val ∧
      (C.D c.val : Set V) ⊆ I ∧ MatchingOn G ((C.D c.val : Set V) \ {f (a c)})) :
    let B := internalBarrier C I
    let R := regularOdd C I f
    let A := (Finset.univ : Finset R).image a
    let blocks := R.biUnion C.D
    let rest := (Finset.univ.filter (fun x => x ∈ I)) \ (B ∪ blocks)
    let E := rest.filter (fun x => f x ∈ B)
    let K := rest \ E
    E.card ≤ B.card - R.card ∧ MatchingOn G (K : Set V) := by
  classical
  dsimp only
  let B := internalBarrier C I
  let R := regularOdd C I f
  let A := (Finset.univ : Finset R).image a
  let blocks := R.biUnion C.D
  let rest := (Finset.univ.filter (fun x => x ∈ I)) \ (B ∪ blocks)
  let E := rest.filter (fun x => f x ∈ B)
  let K := rest \ E
  change E.card ≤ B.card - R.card ∧ MatchingOn G (K : Set V)
  have hAsub : A ⊆ B := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (har c).2.1
  have hAcard : A.card = R.card := by
    rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_coe]
  have hrest (x : V) (hx : x ∈ rest) : x ∈ I ∧ x ∉ B ∧ x ∉ blocks := by
    have h := Finset.mem_sdiff.mp hx
    exact ⟨(Finset.mem_filter.mp h.1).2,fun hb => h.2 (Finset.mem_union_left _ hb),
      fun hb => h.2 (Finset.mem_union_right _ hb)⟩
  have hmate (x : V) (hx : x ∈ rest) : f x ∉ blocks := by
    intro h
    obtain ⟨c,hc,hfc⟩ := Finset.mem_biUnion.mp h
    let r : R := ⟨c,hc⟩
    have hxI := (hrest x hx).1
    have hxB : x ∉ C.B := by
      intro hb
      exact (hrest x hx).2.1 (Finset.mem_filter.mpr ⟨hb,hxI⟩)
    have hxc : x ∈ C.D c := C.Dclosed c (f x) hfc x (hI hxI)
      (hm x hxI).1.symm hxB
    exact (hrest x hx).2.2 (Finset.mem_biUnion.mpr ⟨c,hc,hxc⟩)
  constructor
  · have hmap (x : E) : f x.val ∈ B \ A := by
      have hx := Finset.mem_filter.mp x.prop
      refine Finset.mem_sdiff.mpr ⟨hx.2,?_⟩
      intro h
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
      have he : x.val = f (a c) := by rw [hc,hf]
      exact (hrest x.val hx.1).2.2 (Finset.mem_biUnion.mpr
        ⟨c.val,c.prop,by rw [he]; exact (har c).2.2.1⟩)
    let q : E → ↥(B \ A) := fun x => ⟨f x.val,hmap x⟩
    have h := Finset.card_le_card_of_injective (f := q)
      (fun x y he => Subtype.ext (hf.injective (congrArg Subtype.val he)))
    rw [Finset.card_sdiff_of_subset hAsub,hAcard] at h
    exact h
  · refine ⟨f,hf,?_⟩
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hxI := (hrest x hx'.1).1
    have h := hm x hxI
    have hfB : f x ∉ B := fun hb => hx'.2 (Finset.mem_filter.mpr ⟨hx'.1,hb⟩)
    have hfr : f x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩,
      fun h => (Finset.mem_union.mp h).elim hfB (hmate x hx'.1)⟩
    refine ⟨h.1,Finset.mem_sdiff.mpr ⟨hfr,?_⟩⟩
    intro hE
    have hB := (Finset.mem_filter.mp hE).2
    rw [hf] at hB
    exact (hrest x hx'.1).2.1 hB

end MMN
