/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TightTerminalBarrier
import MMN.Assembly

/-!
# Slots associated with a tight barrier

Turns barrier components into a finite slot system and proves the matching
correspondences used in the Hall argument.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace OddBarrier

/-- The part of the graph outside the separator and all odd blocks. -/
def remainder (C : OddBarrier G (Set.univ : Set V)) : Set V :=
  {x | x ∉ C.B ∧ ∀ c, x ∉ C.D c}

/-- A block is matched either with a separator vertex or without its one
omitted vertex. This relation depends only on the graph and the barrier. -/
def slotPiece (C : OddBarrier G (Set.univ : Set V)) (c : Fin C.m) (z : V) : Set V :=
  if z ∈ C.B then insert z (C.D c : Set V) else (C.D c : Set V) \ {z}

def slotAdj (C : OddBarrier G (Set.univ : Set V)) (c : Fin C.m) (z : V) : Prop :=
  (z ∈ C.B ∨ z ∈ C.D c) ∧ MatchingOn G (C.slotPiece c z)

/-- A matching attaining the deficiency bound gives a perfect local matching
on each block after charging that block to its unique external or omitted
vertex. The remainder is matched independently. -/
theorem matchingOn_to_slots (C : OddBarrier G Set.univ) (E : Finset V)
    (htight : C.m = C.B.card + E.card) (hm : MatchingOn G (E : Set V)ᶜ) :
    Disjoint C.B E ∧ MatchingOn G C.remainder ∧
      ∃ e : Fin C.m ≃ (C.B ∪ E : Finset V), ∀ c, C.slotAdj c (e c).val := by
  classical
  obtain ⟨f,hf,ha⟩ := hm
  obtain ⟨hdis,e,he⟩ := C.exists_charge_equiv E f hf ha htight
  have hcharge (c : Fin C.m) : C.charge f E c (e c).val := (he c _).mpr rfl
  have hnotB (x : V) (hx : x ∈ E) : x ∉ C.B :=
    fun hb => Finset.disjoint_left.mp hdis hb hx
  have hcovered (x : V) (hx : x ∈ C.B ∪ E) : ∃ c, C.charge f E c x := by
    obtain ⟨c,hc⟩ := e.surjective ⟨x,hx⟩
    exact ⟨c,(he c x).mpr (congrArg Subtype.val hc)⟩
  have hexit (c : Fin C.m) (x : V) (hx : x ∈ C.D c) (hxE : x ∉ E)
      (hout : f x ∉ C.D c) : C.charge f E c (f x) := by
    have hm' := ha x hxE
    have hb : f x ∈ C.B := by
      by_contra hn
      exact hout (C.Dclosed c x hx (f x) (Set.mem_univ _) hm'.1 hn)
    exact Or.inr ⟨hm'.2,hb,by rwa [hf x]⟩
  refine ⟨hdis,⟨f,hf,?_⟩,e,?_⟩
  · intro x hx
    have hxE : x ∉ E := by
      intro h
      obtain ⟨c,hc⟩ := hcovered x (Finset.mem_union_right _ h)
      rcases hc with hc | hc
      · exact hx.2 c hc.2
      · exact hc.1 h
    have hm' := ha x hxE
    refine ⟨hm'.1,?_,?_⟩
    · intro hb
      obtain ⟨c,hc⟩ := hcovered (f x) (Finset.mem_union_left _ hb)
      rcases hc with hc | hc
      · exact hm'.2 hc.1
      · exact hx.2 c (by simpa only [hf x] using hc.2.2)
    · intro c hc
      exact hx.2 c (C.Dclosed c (f x) hc x (Set.mem_univ _) hm'.1.symm hx.1)
  · intro c
    let z := (e c).val
    have hz : C.charge f E c z := hcharge c
    rcases hz with hz | hz
    · have hzB := hnotB z hz.1
      have hlocal : MatchingOn G ((C.D c : Set V) \ {z}) := by
        refine ⟨f,hf,fun x hx => ?_⟩
        have hxE : x ∉ E := by
          intro h
          have heq := (he c x).mp (Or.inl ⟨h,hx.1⟩)
          exact hx.2 heq.symm
        have hm' := ha x hxE
        refine ⟨hm'.1,?_,?_⟩
        · by_contra hn
          have heq := (he c (f x)).mp (hexit c x hx.1 hxE hn)
          exact hm'.2 (heq ▸ hz.1)
        · intro heq
          exact hm'.2 (heq.symm ▸ hz.1)
      exact ⟨Or.inr hz.2,by simpa [slotPiece,hzB,z] using hlocal⟩
    · have hzB := hz.2.1
      have hlocal : MatchingOn G (insert z (C.D c : Set V)) := by
        refine ⟨f,hf,fun x hx => ?_⟩
        rcases hx with heq | hx
        · subst x
          exact ⟨(ha z hz.1).1,Or.inr hz.2.2⟩
        · have hxE : x ∉ E := by
            intro h
            have heq := (he c x).mp (Or.inl ⟨h,hx⟩)
            exact hz.1 (by rw [show z = x from heq]; exact h)
          have hm' := ha x hxE
          refine ⟨hm'.1,?_⟩
          by_cases hD : f x ∈ C.D c
          · exact Or.inr hD
          · exact Or.inl ((he c (f x)).mp (hexit c x hx hxE hD)).symm
      exact ⟨Or.inl hzB,by simpa [slotPiece,hzB,z] using hlocal⟩

/-- An assignment of separator vertices and omitted vertices to odd blocks gives a matching
    by assembling the local matchings. -/
theorem matchingOn_of_slots (C : OddBarrier G Set.univ) (E : Finset V)
    (hdis : Disjoint C.B E) (hrem : MatchingOn G C.remainder)
    (e : Fin C.m ≃ (C.B ∪ E : Finset V)) (he : ∀ c, C.slotAdj c (e c).val) :
    MatchingOn G (E : Set V)ᶜ := by
  classical
  let z (c : Fin C.m) := (e c).val
  have hzmem (c : Fin C.m) : z c ∈ C.B ∪ E := (e c).prop
  have hzinj : Function.Injective z := fun c d h => e.injective (Subtype.ext h)
  have hzB (c : Fin C.m) (h : z c ∈ E) : z c ∉ C.B :=
    fun hb => Finset.disjoint_left.mp hdis hb h
  have hzE (c : Fin C.m) (h : z c ∉ C.B) : z c ∈ E :=
    (Finset.mem_union.mp (hzmem c)).resolve_left h
  have hzD (c : Fin C.m) (h : z c ∉ C.B) : z c ∈ C.D c := (he c).1.resolve_left h
  have hex (x : V) (hx : x ∈ C.B ∪ E) : ∃ c, z c = x := by
    obtain ⟨c,hc⟩ := e.surjective ⟨x,hx⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  have hE (c : Fin C.m) (x : V) (hx : x ∈ C.D c) (hxe : x ∈ E) : z c = x := by
    obtain ⟨d,hd⟩ := hex x (Finset.mem_union_right _ hxe)
    have hdE : z d ∈ E := hd.symm ▸ hxe
    have hdD := hzD d (hzB d hdE)
    have hdc : d = c := by
      by_contra hn
      exact Finset.disjoint_left.mp (C.Ddis d c hn) hdD (hd.symm ▸ hx)
    exact hdc ▸ hd
  let P : Option (Fin C.m) → Set V
    | none => C.remainder
    | some c => C.slotPiece c (z c)
  have hmem (c : Fin C.m) (x : V) : x ∈ P (some c) ↔
      (x ∈ C.D c ∧ x ∉ E) ∨ (x = z c ∧ z c ∈ C.B) := by
    by_cases h : z c ∈ C.B
    · simp only [P,slotPiece,if_pos h,Set.mem_insert_iff,h,and_true]
      constructor
      · rintro (rfl | hx)
        · exact Or.inr rfl
        · refine Or.inl ⟨hx,fun he' => ?_⟩
          have hzx := hE c x hx he'
          exact Finset.disjoint_left.mp hdis h (hzx.symm ▸ he')
      · rintro (⟨hx,_⟩ | rfl)
        · exact Or.inr hx
        · exact Or.inl rfl
    · simp only [P,slotPiece,if_neg h,Set.mem_sdiff,Set.mem_singleton_iff,h,and_false,or_false]
      refine ⟨fun hx => ⟨hx.1,fun he' => hx.2 (hE c x hx.1 he').symm⟩,fun hx => ⟨hx.1,?_⟩⟩
      intro heq
      exact hx.2 (heq.symm ▸ hzE c h)
  have hsub : ∀ i, P i ⊆ (E : Set V)ᶜ := by
    rintro (_ | c) x hx
    · intro hxe
      obtain ⟨d,hd⟩ := hex x (Finset.mem_union_right _ hxe)
      exact hx.2 d (hd ▸ hzD d (hzB d (hd.symm ▸ hxe)))
    · rcases (hmem c x).mp hx with h | ⟨rfl,h⟩
      · exact h.2
      · exact fun he' => Finset.disjoint_left.mp hdis h he'
  have hcover : ∀ x ∈ (E : Set V)ᶜ, ∃ i, x ∈ P i := by
    intro x hx
    by_cases hb : x ∈ C.B
    · obtain ⟨c,hc⟩ := hex x (Finset.mem_union_left _ hb)
      exact ⟨some c,(hmem c x).mpr (Or.inr ⟨hc.symm,hc.symm ▸ hb⟩)⟩
    · by_cases hd : ∃ c, x ∈ C.D c
      · obtain ⟨c,hc⟩ := hd
        exact ⟨some c,(hmem c x).mpr (Or.inl ⟨hc,hx⟩)⟩
      · exact ⟨none,⟨hb,fun c hc => hd ⟨c,hc⟩⟩⟩
  have hdisjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    rintro (_ | c) (_ | d) hne
    · exact False.elim (hne rfl)
    · apply Set.disjoint_left.mpr
      intro x hx hy
      rcases (hmem d x).mp hy with h | ⟨rfl,h⟩
      · exact hx.2 d h.1
      · exact hx.1 h
    · apply Set.disjoint_left.mpr
      intro x hx hy
      rcases (hmem c x).mp hx with h | ⟨rfl,h⟩
      · exact hy.2 c h.1
      · exact hy.1 h
    · have hcd : c ≠ d := fun h => hne (congrArg some h)
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases (hmem c x).mp hx with hc | hc <;> rcases (hmem d x).mp hy with hd | hd
      · exact Finset.disjoint_left.mp (C.Ddis c d hcd) hc.1 hd.1
      · exact C.Dout c x hc.1 (hd.1.symm ▸ hd.2)
      · exact C.Dout d x hd.1 (hc.1.symm ▸ hc.2)
      · exact hcd (hzinj (hc.1.symm.trans hd.1))
  apply matchingOn_of_disjoint_cover G _ P hsub hcover hdisjoint
  rintro (_ | c)
  · exact hrem
  · exact (he c).2

/-- The fixed slot system exactly recognizes all states of the given
cardinality. The hypothesis on the remainder can be obtained from any one
matching attaining the deficiency bound. -/
theorem matchingOn_iff_slots (C : OddBarrier G Set.univ) (E : Finset V)
    (htight : C.m = C.B.card + E.card) (hrem : MatchingOn G C.remainder) :
    MatchingOn G (E : Set V)ᶜ ↔ Disjoint C.B E ∧
      ∃ e : Fin C.m ≃ (C.B ∪ E : Finset V), ∀ c, C.slotAdj c (e c).val := by
  constructor
  · intro h
    obtain ⟨hd,_,e,he⟩ := C.matchingOn_to_slots E htight h
    exact ⟨hd,e,he⟩
  · rintro ⟨hd,e,he⟩
    exact C.matchingOn_of_slots E hd hrem e he

end OddBarrier

/-- For every maximum-cardinality state, the same finite slot relation
recognizes feasibility by an injective assignment into the separator and
omitted terminal vertices. The slot count and vertex labels are unchanged. -/
theorem exists_terminal_slot_system {k n : ℕ} (H : SimpleGraph (Vertex k n))
    (Y : Finset (Fin k)) (hY : Feasible H Y)
    (hmax : ∀ X, Feasible H X → X.card ≤ Y.card)
    (hq : 2 ≤ k-Y.card) :
    ∃ C : OddBarrier H Set.univ,
      C.m = C.B.card + (k-Y.card) ∧
      ∀ X : Finset (Fin k), X.card = Y.card →
        (Feasible H X ↔ ∃ f : Fin C.m → Vertex k n,
          Function.Injective f ∧ ∀ c, f c ∈ C.B ∪ omittedVertices X n ∧ C.slotAdj c (f c)) := by
  classical
  obtain ⟨C,hC⟩ := exists_tight_terminal_barrier H Y hY hmax hq
  have hy : MatchingOn H (omittedVertices Y n : Set (Vertex k n))ᶜ := by
    rw [← retained_eq_compl_omitted]
    exact (feasible_iff_matchingOn H Y).mp hY
  have htY : C.m = C.B.card + (omittedVertices Y n).card := by
    rw [omittedVertices_card,hC]
  obtain ⟨_,hrem,_,_⟩ := C.matchingOn_to_slots (omittedVertices Y n) htY hy
  refine ⟨C,hC,fun X hx => ?_⟩
  let E := omittedVertices X n
  have ht : C.m = C.B.card + E.card := by
    show C.m = C.B.card + (omittedVertices X n).card
    rw [omittedVertices_card,hx,hC]
  rw [feasible_iff_matchingOn,retained_eq_compl_omitted,C.matchingOn_iff_slots E ht hrem]
  constructor
  · rintro ⟨_,e,he⟩
    exact ⟨fun c => (e c).val,fun c d h => e.injective (Subtype.ext h),fun c => ⟨(e c).prop,he c⟩⟩
  · rintro ⟨f,hf,ha⟩
    let g : Fin C.m → (C.B ∪ E : Finset (Vertex k n)) := fun c => ⟨f c,(ha c).1⟩
    have hg : Function.Injective g := fun c d h => hf (congrArg Subtype.val h)
    have hlo : C.m ≤ (C.B ∪ E).card := by
      rw [← Fintype.card_coe]
      simpa using Fintype.card_le_of_injective g hg
    have hup := Finset.card_union_le C.B E
    have heq : (C.B ∪ E).card = C.m := by omega
    have hd : Disjoint C.B E := Finset.card_union_eq_card_add_card.mp (heq.trans ht)
    have hs : Function.Surjective g := by
      by_contra hn
      have h := Fintype.card_lt_of_injective_not_surjective g hg hn
      rw [Fintype.card_fin] at h
      have h1 : C.m < (C.B ∪ E).card := (Fintype.card_coe (C.B ∪ E)) ▸ h
      have h2 : C.m < C.m := heq ▸ h1
      exact absurd h2 (lt_irrefl _)
    exact ⟨hd,Equiv.ofBijective g ⟨hg,hs⟩,fun c => (ha c).2⟩

end MMN
