/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.HallExchange

/-!
# Exchange routes

Formalizes assignments and alternating routes through grid cuts, including uniqueness
and reverse-reachability properties.
-/

namespace MMN

open Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The directed partial function induced by an assignment of base slots. -/
def assignmentStep {B : Finset V} (f : B → V) (u v : V) : Prop :=
  ∃ hu : u ∈ B, f ⟨u, hu⟩ = v

private theorem assignmentStep_rightUnique {B : Finset V} (f : B → V) :
    Relator.RightUnique (assignmentStep f) := by
  rintro u v w ⟨hu, hv⟩ ⟨hu', hw⟩
  exact hv.symm.trans hw

private theorem assignmentStep_reverse_rightUnique {B : Finset V} (f : B → V)
    (hf : Function.Injective f) :
    Relator.RightUnique (fun v u => assignmentStep f u v) := by
  rintro v u w ⟨hu, hv⟩ ⟨hw, hv'⟩
  exact congrArg Subtype.val (hf (hv.trans hv'.symm))

private theorem reverse_reach {r : V → V → Prop} {a b : V}
    (h : ReflTransGen r a b) : ReflTransGen (fun v u => r u v) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.head hs

theorem reach_eq_or_mem {B T : Finset V} (f : B → V)
    (hf : ∀ b, f b ∈ T) {a v : V}
    (h : ReflTransGen (assignmentStep f) a v) : v = a ∨ v ∈ T := by
  rcases h.cases_tail with h | ⟨u, _, hu, he⟩
  · exact Or.inl h
  · exact Or.inr (he ▸ hf ⟨u, hu⟩)

private theorem no_step_from_outside {B : Finset V} (f : B → V) {a b : V}
    (ha : a ∉ B) (h : ReflTransGen (assignmentStep f) a b) : a = b := by
  rcases h.cases_head with h | ⟨u, hu, _⟩
  · exact h
  · exact False.elim (ha hu.choose)

/-- Distinct vertices outside the range of an injective assignment have
 disjoint forward reachability sets. -/
theorem assignment_reach_disjoint {B T : Finset V} (f : B → V)
    (hf : Function.Injective f) (hT : ∀ b, f b ∈ T)
    {a b : V} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    Disjoint {v | ReflTransGen (assignmentStep f) a v}
      {v | ReflTransGen (assignmentStep f) b v} := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  change ReflTransGen (assignmentStep f) a v at hv
  change ReflTransGen (assignmentStep f) b v at hw
  have h := ReflTransGen.total_of_right_unique
    (assignmentStep_reverse_rightUnique f hf) (reverse_reach hv) (reverse_reach hw)
  rcases h with h | h
  · rcases reach_eq_or_mem f hT (reverse_reach h) with he | he
    · exact hab he
    · exact ha he
  · rcases reach_eq_or_mem f hT (reverse_reach h) with he | he
    · exact hab he.symm
    · exact hb he

/-- Each removed base vertex reaches a unique vertex outside the base.
 Existence follows from finite injectivity; uniqueness from determinism. -/
theorem assignment_reach_sink {B T : Finset V} (f : B → V)
    (hf : Function.Injective f) (hT : ∀ b, f b ∈ T)
    {a : V} (ha : a ∈ B) (haT : a ∉ T) :
    ∃! x : V, x ∉ B ∧ x ∈ T ∧ ReflTransGen (assignmentStep f) a x := by
  classical
  have hex : ∃ x, x ∉ B ∧ ReflTransGen (assignmentStep f) a x := by
    by_contra hn
    have hbase (v : V) (hv : ReflTransGen (assignmentStep f) a v) : v ∈ B := by
      by_contra h
      exact hn ⟨v, h, hv⟩
    let P : Finset V := Finset.univ.filter (fun x => ReflTransGen (assignmentStep f) a x)
    have hP (x : V) : x ∈ P ↔ ReflTransGen (assignmentStep f) a x := by simp [P]
    have haP : a ∈ P := (hP a).mpr ReflTransGen.refl
    let g : P → P.erase a := fun v => ⟨f ⟨v.val, hbase v.val ((hP v.val).mp v.prop)⟩, by
      apply Finset.mem_erase.mpr
      refine ⟨fun he => haT (he ▸ hT ⟨v.val, hbase v.val ((hP v.val).mp v.prop)⟩), (hP _).mpr ?_⟩
      exact ((hP v.val).mp v.prop).tail ⟨_, rfl⟩⟩
    have hg : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      exact congrArg (fun z : B => (z : V)) (hf (congrArg Subtype.val huv))
    have hc := Finset.card_le_card_of_injective hg
    have hd := Finset.card_erase_add_one haP
    omega
  obtain ⟨x, hxB, hx⟩ := hex
  have hxT : x ∈ T := (reach_eq_or_mem f hT hx).resolve_left (fun h => hxB (h.symm ▸ ha))
  refine ⟨x, ⟨hxB, hxT, hx⟩, fun y hy => ?_⟩
  rcases ReflTransGen.total_of_right_unique (assignmentStep_rightUnique f) hx hy.2.2 with h | h
  · exact (no_step_from_outside f hxB h).symm
  · exact no_step_from_outside f hy.1 h

/-- Keep only the routes starting at A and leave all other base slots fixed. -/
theorem slotAssignment_restrict_routes (R : V → V → Prop) (B T A X : Finset V)
    (hdiag : ∀ b ∈ B, R b b) (f : B → V) (hf : Function.Injective f)
    (hT : ∀ b, f b ∈ T) (hR : ∀ b, R b.val (f b))
    (hA : A ⊆ B) (hAT : Disjoint A T)
    (hX : ∀ a ∈ A, ∀ x, x ∉ B → ReflTransGen (assignmentStep f) a x → x ∈ X) :
    SlotAssignment R B ((B \ A) ∪ X) := by
  classical
  let P (v : V) : Prop := ∃ a ∈ A, ReflTransGen (assignmentStep f) a v
  have hclosed (b : B) (hb : P b.val) : P (f b) := by
    obtain ⟨a, ha, hp⟩ := hb
    exact ⟨a, ha, hp.tail ⟨b.prop, rfl⟩⟩
  let g (b : B) : V := if P b.val then f b else b.val
  refine ⟨g, ?_, ?_⟩
  · intro u v h
    by_cases hu : P u.val <;> by_cases hv : P v.val
    · exact hf (by simpa [g, hu, hv] using h)
    · have he : f u = v.val := by simpa [g, hu, hv] using h
      exact False.elim (hv (he ▸ hclosed u hu))
    · have he : u.val = f v := by simpa [g, hu, hv] using h
      exact False.elim (hu (he.symm ▸ hclosed v hv))
    · exact Subtype.ext (by simpa [g, hu, hv] using h)
  · intro b
    by_cases hb : P b.val
    · have he : g b = f b := if_pos hb
      rw [he]
      refine ⟨?_, hR b⟩
      by_cases hc : f b ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨hc, fun ha => Finset.disjoint_left.mp hAT ha (hT b)⟩)
      · obtain ⟨a, ha, hp⟩ := hclosed b hb
        exact Finset.mem_union_right _ (hX a ha _ hc hp)
    · have he : g b = b.val := if_neg hb
      rw [he]
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨b.prop, fun ha => hb ⟨b.val, ha, ReflTransGen.refl⟩⟩), hdiag _ b.prop⟩

/-- An exchange cut must belong to the forward reachability set of any
 assignment route from its source side to its target side. -/
theorem exchange_cut_mem_assignment_reach (R : V → V → Prop) (B C : Finset V)
    (f : B → V) (hR : ∀ b, R b.val (f b)) (c a x : V)
    (hcut : B ∩ slotNeighbors R C = insert c C)
    (ha : a ∈ slotNeighbors R C) (hx : x ∉ slotNeighbors R C)
    (hp : ReflTransGen (assignmentStep f) a x) :
    ReflTransGen (assignmentStep f) a c := by
  by_contra hn
  apply exchange_cut_blocks_walk R B C c a x hcut ha hx
  have havoid (v : V) (h : ReflTransGen (assignmentStep f) a v) : v ≠ c :=
    fun he => hn (he ▸ h)
  clear hx
  induction hp with
  | refl => exact ReflTransGen.refl
  | tail hp hs ih =>
    obtain ⟨hu, he⟩ := hs
    exact ih.tail ⟨hu, havoid _ hp, he ▸ hR ⟨_, hu⟩⟩

end MMN
