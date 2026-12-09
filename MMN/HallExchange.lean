/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.BarrierSlots
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-!
# Hall exchange cuts

Reindex the slot relation on a feasible base set and use Hall obstructions to extract
separating vertices.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite system of slots indexed by the elements of a fixed base. -/
def SlotAssignment (R : V → V → Prop) (B X : Finset V) : Prop :=
  ∃ f : B → V, Function.Injective f ∧ ∀ b, f b ∈ X ∧ R b.val (f b)

noncomputable def slotNeighbors (R : V → V → Prop) (C : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ b ∈ C, R b x)

@[simp] theorem mem_slotNeighbors (R : V → V → Prop) (C : Finset V) (x : V) :
    x ∈ slotNeighbors R C ↔ ∃ b ∈ C, R b x := by
  classical
  simp [slotNeighbors]

private def baseEmbedding (B : Finset V) : B ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

/-- Hall's theorem for the finite slot relation. -/
theorem slotAssignment_iff_hall (R : V → V → Prop) (B X : Finset V) :
    SlotAssignment R B X ↔ ∀ C : Finset B,
      C.card ≤ (X ∩ slotNeighbors R (C.map (baseEmbedding B))).card := by
  classical
  let t (b : B) := X.filter (R b.val)
  have he (C : Finset B) : C.biUnion t = X ∩ slotNeighbors R (C.map (baseEmbedding B)) := by
    ext x
    simp only [Finset.mem_biUnion,Finset.mem_inter,mem_slotNeighbors,Finset.mem_map,
      t,Finset.mem_filter]
    constructor
    · rintro ⟨b,hb,hx,hr⟩
      exact ⟨hx,b.val,⟨b,hb,rfl⟩,hr⟩
    · rintro ⟨hx,b,⟨a,ha,rfl⟩,hr⟩
      exact ⟨a,ha,hx,hr⟩
  constructor
  · rintro ⟨f,hf,ha⟩ C
    have h := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mpr
      ⟨f,hf,fun b => Finset.mem_filter.mpr (ha b)⟩ C
    simpa only [he] using h
  · intro h
    obtain ⟨f,hf,ha⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp
      (fun C => by rw [he]; exact h C)
    exact ⟨f,hf,fun b => Finset.mem_filter.mp (ha b)⟩

private theorem inter_erase_count (N B : Finset V) (a : V) :
    (B.erase a ∩ N).card + (if a ∈ B ∩ N then 1 else 0) = (B ∩ N).card := by
  have he : B.erase a ∩ N = (B ∩ N).erase a := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_erase]
    tauto
  rw [he]
  by_cases h : a ∈ B ∩ N
  · simpa only [if_pos h] using Finset.card_erase_add_one h
  · simp [h,Finset.erase_eq_of_notMem h]

private theorem inter_insert_count (N B : Finset V) (x : V) (hx : x ∉ B) :
    (insert x B ∩ N).card = (B ∩ N).card + (if x ∈ N then 1 else 0) := by
  by_cases h : x ∈ N
  · have he : insert x B ∩ N = insert x (B ∩ N) := by
      ext y
      simp only [Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy,hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy,hn⟩
      · rintro (rfl | ⟨hy,hn⟩)
        · exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr hy,hn⟩
    rw [he,Finset.card_insert_of_notMem (fun hx' => hx (Finset.mem_inter.mp hx').1),if_pos h]
  · have he : insert x B ∩ N = B ∩ N := by
      ext y
      simp only [Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy,hn⟩
        · exact False.elim (h hn)
        · exact ⟨hy,hn⟩
      · rintro ⟨hy,hn⟩
        exact ⟨Or.inr hy,hn⟩
    simp [he,h]

/-- A Hall certificate for an impossible double exchange, when all four
single exchanges are possible, has exactly one extra base neighbor. -/
theorem exists_exchange_cut (R : V → V → Prop) (B : Finset V)
    (hdiag : ∀ b ∈ B, R b b) (a b x y : V)
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (hx : x ∉ B) (hy : y ∉ B) (hxy : x ≠ y)
    (hax : SlotAssignment R B (insert x (B.erase a)))
    (hay : SlotAssignment R B (insert y (B.erase a)))
    (hbx : SlotAssignment R B (insert x (B.erase b)))
    (hby : SlotAssignment R B (insert y (B.erase b)))
    (hbad : ¬ SlotAssignment R B (insert x (insert y ((B.erase a).erase b)))) :
    ∃ C : Finset V, ∃ c ∈ B, C ⊆ B ∧ c ∉ C ∧
      B ∩ slotNeighbors R C = insert c C ∧
      a ∈ slotNeighbors R C ∧ b ∈ slotNeighbors R C ∧
      x ∉ slotNeighbors R C ∧ y ∉ slotNeighbors R C := by
  classical
  rw [slotAssignment_iff_hall] at hbad
  push_neg at hbad
  obtain ⟨J,hJ⟩ := hbad
  let C := J.map (baseEmbedding B)
  let N := slotNeighbors R C
  have hCcard : C.card = J.card := Finset.card_map _
  have hCB : C ⊆ B := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact j.prop
  have hCN : C ⊆ B ∩ N := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨hCB hv,(mem_slotNeighbors R C v).mpr ⟨v,hv,hdiag v (hCB hv)⟩⟩
  have hbase : J.card ≤ (B ∩ N).card := by rw [← hCcard]; exact Finset.card_le_card hCN
  have h1 := (slotAssignment_iff_hall R B _).mp hax J
  have h2 := (slotAssignment_iff_hall R B _).mp hay J
  have h3 := (slotAssignment_iff_hall R B _).mp hbx J
  have h4 := (slotAssignment_iff_hall R B _).mp hby J
  change J.card ≤ (insert x (B.erase a) ∩ N).card at h1
  change J.card ≤ (insert y (B.erase a) ∩ N).card at h2
  change J.card ≤ (insert x (B.erase b) ∩ N).card at h3
  change J.card ≤ (insert y (B.erase b) ∩ N).card at h4
  change (insert x (insert y ((B.erase a).erase b)) ∩ N).card < J.card at hJ
  have hxa : x ∉ B.erase a := fun h => hx (Finset.mem_erase.mp h).2
  have hya : y ∉ B.erase a := fun h => hy (Finset.mem_erase.mp h).2
  have hxb : x ∉ B.erase b := fun h => hx (Finset.mem_erase.mp h).2
  have hyb : y ∉ B.erase b := fun h => hy (Finset.mem_erase.mp h).2
  have hya' : y ∉ (B.erase a).erase b := fun h => hya (Finset.mem_erase.mp h).2
  have hxy' : x ∉ insert y ((B.erase a).erase b) := by
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · exact hxy he
    · exact hxa (Finset.mem_erase.mp he).2
  rw [inter_insert_count N _ _ hxa] at h1
  rw [inter_insert_count N _ _ hya] at h2
  rw [inter_insert_count N _ _ hxb] at h3
  rw [inter_insert_count N _ _ hyb] at h4
  rw [inter_insert_count N _ _ hxy',inter_insert_count N _ _ hya'] at hJ
  have hdelA := inter_erase_count N B a
  have hdelB := inter_erase_count N B b
  have hdelAB := inter_erase_count N (B.erase a) b
  simp only [Finset.mem_inter,ha,hb,true_and,Finset.mem_erase,hab.symm,not_false_eq_true] at hdelA hdelB hdelAB
  have hdata : a ∈ N ∧ b ∈ N ∧ x ∉ N ∧ y ∉ N ∧ (B ∩ N).card = J.card+1 := by
    by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N <;>
      by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N <;>
      simp [haN,hbN,hxN,hyN,hab.symm] at hdelA hdelB hdelAB h1 h2 h3 h4 hJ ⊢ <;> omega
  have hdiff : ((B ∩ N) \ C).card = 1 := by
    rw [Finset.card_sdiff_of_subset hCN,hdata.2.2.2.2,hCcard]
    omega
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hdiff
  have hcm : c ∈ (B ∩ N) \ C := by rw [hc]; simp
  have hcB := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hcm).1).1
  have hcC := (Finset.mem_sdiff.mp hcm).2
  have heq : B ∩ N = insert c C := by
    ext v
    constructor
    · intro hv
      by_cases hvC : v ∈ C
      · exact Finset.mem_insert_of_mem hvC
      · have hv' : v ∈ (B ∩ N) \ C := Finset.mem_sdiff.mpr ⟨hv,hvC⟩
        rw [hc] at hv'
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv'))
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (Finset.mem_sdiff.mp hcm).1
      · exact hCN hv
  exact ⟨C,c,hcB,hCB,hcC,heq,hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2.1⟩

/-- The exceptional base vertex of a Hall certificate separates every
source in its neighborhood from every target outside that neighborhood.
Once a walk enters the cut, every subsequent vertex remains in it. -/
theorem exchange_cut_blocks_walk (R : V → V → Prop) (B C : Finset V) (c a x : V)
    (hcut : B ∩ slotNeighbors R C = insert c C)
    (ha : a ∈ slotNeighbors R C) (hx : x ∉ slotNeighbors R C) :
    ¬ Relation.ReflTransGen (fun u v => u ∈ B ∧ u ≠ c ∧ R u v) a x := by
  intro hp
  have hwalk : ∀ y, Relation.ReflTransGen (fun u v => u ∈ B ∧ u ≠ c ∧ R u v) a y →
      y ∈ slotNeighbors R C := by
    intro y hy
    induction hy with
    | refl => exact ha
    | tail _ hstep ih =>
      have hu := Finset.mem_inter.mpr ⟨hstep.1,ih⟩
      rw [hcut] at hu
      have huC := (Finset.mem_insert.mp hu).resolve_left hstep.2.1
      exact (mem_slotNeighbors R C _).mpr ⟨_,huC,hstep.2.2⟩
  exact hx (hwalk x hp)

/-- Reindex the tight slot system using a fixed feasible base assignment. The resulting
    relation is reflexive on the separator together with the omitted vertices of that base
    state. -/
theorem exists_base_slot_relation {k n : ℕ} (H : SimpleGraph (Vertex k n))
    (Y : Finset (Fin k)) (hY : Feasible H Y)
    (hmax : ∀ X, Feasible H X → X.card ≤ Y.card)
    (hq : 2 ≤ k-Y.card) :
    ∃ B : Finset (Vertex k n), ∃ R : Vertex k n → Vertex k n → Prop,
      (∀ b ∈ B ∪ omittedVertices Y n, R b b) ∧
      (∀ X : Finset (Fin k), X.card = Y.card →
        (Feasible H X ↔ SlotAssignment R (B ∪ omittedVertices Y n) (B ∪ omittedVertices X n))) ∧
      (∀ X, Feasible H X → X.card = Y.card → Disjoint B (omittedVertices X n)) := by
  classical
  obtain ⟨C,hC,hspec⟩ := exists_terminal_slot_system H Y hY hmax hq
  let A := C.B ∪ omittedVertices Y n
  obtain ⟨f,hf,ha⟩ := (hspec Y rfl).mp hY
  let g : Fin C.m → A := fun c => ⟨f c,(ha c).1⟩
  have hg : Function.Injective g := fun c d h => hf (congrArg Subtype.val h)
  have hlo : C.m ≤ A.card := by simpa using Fintype.card_le_of_injective g hg
  have hup : A.card ≤ C.m := by
    dsimp [A]
    rw [hC,← omittedVertices_card (n := n) Y]
    exact Finset.card_union_le _ _
  have heq : A.card = C.m := le_antisymm hup hlo
  have hs : Function.Surjective g := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective g hg hn
    simpa [heq] using hh
  let e := Equiv.ofBijective g ⟨hg,hs⟩
  let R (v w : Vertex k n) : Prop := ∃ a : A, a.val = v ∧ C.slotAdj (e.symm a) w
  have hR (a : A) (w : Vertex k n) : R a.val w ↔ C.slotAdj (e.symm a) w := by
    constructor
    · rintro ⟨b,hb,hh⟩
      have hba : b = a := Subtype.ext hb
      exact hba ▸ hh
    · intro h
      exact ⟨a,rfl,h⟩
  refine ⟨C.B,R,?_,?_,?_⟩
  · intro b hb
    let a : A := ⟨b,hb⟩
    apply (hR a b).mpr
    have hh := ha (e.symm a)
    have hfa : f (e.symm a) = b := congrArg Subtype.val (e.apply_symm_apply a)
    exact hfa ▸ hh.2
  · intro X hX
    rw [hspec X hX]
    constructor
    · rintro ⟨p,hp,hpa⟩
      refine ⟨fun a => p (e.symm a),fun a b h => e.symm.injective (hp h),fun a => ?_⟩
      exact ⟨(hpa (e.symm a)).1,(hR a _).mpr (hpa (e.symm a)).2⟩
    · rintro ⟨p,hp,hpa⟩
      refine ⟨fun c => p (e c),fun c d h => e.injective (hp h),fun c => ?_⟩
      have hh := hpa (e c)
      refine ⟨hh.1,?_⟩
      simpa only [e.symm_apply_apply] using (hR (e c) _).mp hh.2
  · intro X hX hcard
    have hm : MatchingOn H (omittedVertices X n : Set (Vertex k n))ᶜ := by
      rw [← retained_eq_compl_omitted]
      exact (feasible_iff_matchingOn H X).mp hX
    have ht : C.m = C.B.card + (omittedVertices X n).card := by rw [omittedVertices_card,hcard,hC]
    exact (C.matchingOn_to_slots (omittedVertices X n) ht hm).1

end MMN
