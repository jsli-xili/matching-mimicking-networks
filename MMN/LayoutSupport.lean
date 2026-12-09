/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ActualPadded

/-!
# Support of a regular layout

Develops the fibers and support properties of the coordinate layout used in the padded
matrix argument.
-/

set_option maxHeartbeats 1000000

namespace MMN
open Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} {S I : Set V} {C : OddBarrier G S} {f : V → V} {k : ℕ}

namespace RegularLayout

/-- Send the interior vertices of each omitted regular block to its root.
Keep all other coordinates fixed. -/
noncomputable def collapse (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) : L.Coords → L.Coords
  | .inl i => match L.label i with
    | none => .inl i
    | some r => if r ∈ B then .inl i else .inr (.inr r)
  | .inr z => .inr z

theorem collapse_cases (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (z : L.Coords) :
    L.collapse B z = z ∨ ∃ i : L.J, ∃ r : L.Roots, z = .inl i ∧ L.label i = some r ∧
      r ∉ B ∧ L.collapse B z = .inr (.inr r) := by
  cases z with
  | inr z => exact Or.inl rfl
  | inl i =>
    cases h : L.label i with
    | none => exact Or.inl (by simp [collapse,h])
    | some r =>
      by_cases hr : r ∈ B
      · exact Or.inl (by simp [collapse,h,hr])
      · exact Or.inr ⟨i,r,rfl,h,hr,by simp [collapse,h,hr]⟩

theorem collapse_idem (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (z : L.Coords) :
    L.collapse B (L.collapse B z) = L.collapse B z := by
  rcases L.collapse_cases B z with h | ⟨i,r,hz,hi,hr,he⟩
  · rw [h]
    exact h
  · rw [he]; rfl

noncomputable def fiberAt (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (z : L.Coords) : Set V :=
  {x | L.collapse B (L.e.symm x) = z}

def isOmittedRoot (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (z : L.Coords) : Prop :=
  ∃ r : L.Roots, r ∉ B ∧ z = .inr (.inr r)

theorem fiber_singleton (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (z : L.Coords)
    (hz : L.collapse B z = z) (hn : ¬ L.isOmittedRoot B z) : L.fiberAt B z = {L.e z} := by
  ext x
  constructor
  · intro hx
    change L.collapse B (L.e.symm x) = z at hx
    rcases L.collapse_cases B (L.e.symm x) with he | ⟨i,r,hi,hl,hr,he⟩
    · rw [he] at hx
      exact (L.e.symm_apply_eq).mp hx
    · exact False.elim (hn ⟨r,hr,hx.symm.trans he⟩)
  · intro hx
    have he : x = L.e z := hx
    subst x
    simpa only [fiberAt,Set.mem_setOf_eq,Equiv.symm_apply_apply] using hz

theorem fiber_root (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (r : L.Roots)
    (hr : r ∉ B) : L.fiberAt B (.inr (.inr r)) = (C.D r.val : Set V) := by
  ext x
  constructor
  · intro hx
    change L.collapse B (L.e.symm x) = .inr (.inr r) at hx
    rcases L.collapse_cases B (L.e.symm x) with he | ⟨i,s,hi,hl,hs,he⟩
    · rw [he] at hx
      have hx' := (L.e.symm_apply_eq).mp hx
      rw [hx',L.eR]; exact L.rootD r
    · have hs' : s = r := Sum.inr.inj (Sum.inr.inj (he.symm.trans hx))
      subst s
      have hx' := (L.e.symm_apply_eq).mp hi
      rw [hx',L.eJ]; exact (L.label_iff i r).mp hl
  · intro hx
    rcases L.blockCover r hx with hJ | hR
    · let i : L.J := ⟨x,hJ⟩
      have he : L.e.symm x = .inl i := (L.e.symm_apply_eq).mpr (L.eJ i).symm
      have hl := (L.label_iff i r).mpr hx
      change L.collapse B (L.e.symm x) = .inr (.inr r)
      rw [he]; simp [collapse,hl,hr]
    · have h : x = L.e (.inr (.inr r)) := hR.trans (L.eR r).symm
      change L.collapse B (L.e.symm x) = _
      rw [h,L.e.symm_apply_apply]; rfl

noncomputable def support (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (a : L.Roots → FieldExt V) : SimpleGraph V :=
  skewSupportGraph ((L.padded B a).submatrix L.e.symm L.e.symm)
    (by ext i j; exact congrFun (congrFun (L.padded_skew B a) (L.e.symm i)) (L.e.symm j))
    (by norm_num : (2 : FieldExt V) ≠ 0)

theorem support_iff (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (a : L.Roots → FieldExt V)
    (x y : L.Coords) : (L.support B a).Adj (L.e x) (L.e y) ↔ L.padded B a x y ≠ 0 := by
  change L.padded B a (L.e.symm (L.e x)) (L.e.symm (L.e y)) ≠ 0 ↔ _
  simp only [Equiv.symm_apply_apply]

/-- Omitted interior vertices have no support edge to a retained vertex. -/
theorem collapse_closed (L : RegularLayout (I := I) C f k) (hI : I ⊆ S)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V) (x y : L.Coords)
    (hx : L.collapse B x = x) (hxy : (L.support B a).Adj (L.e x) (L.e y)) :
    L.collapse B y = y := by
  rcases L.collapse_cases B y with hy | ⟨i,r,hy,hi,hr,he⟩
  · exact hy
  · exfalso
    subst y
    have h := (L.support_iff B a (.inl i) x).mp hxy.symm
    apply h
    rcases x with j | (u | s)
    · change L.matA i j = 0
      apply L.matA_zero hI
      intro hj
      have hj' : L.label j = some r := hj.symm.trans hi
      have hh : L.collapse B (.inl j) = .inr (.inr r) := by simp [collapse,hj',hr]
      rw [hh] at hx; cases hx
    · change weightedRows L.label (scaleA B a) L.matB i u = 0
      rw [weightedRows_apply,hi]; simp [scaleA,hr]
    · change weightedRows L.label (scaleB B a) L.matD i s = 0
      rw [weightedRows_apply,hi]; simp [scaleB,hr]

/-- A nonzero root entry yields a matching on the original odd block together with its
    external vertex. -/
theorem root_entry_local (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (hf : Function.Involutive f)
    (r : L.Roots) (w : L.Roots ⊕ L.W)
    (h : (L.matK + L.matD.transpose * L.matA⁻¹ * L.matB) r w ≠ 0) :
    MatchingOn G ((C.D r.val : Set V) ∪ {L.uEmb w}) := by
  let g (i : Fin 2) : V := if i = 0 then L.rEmb r else L.uEmb w
  let e : (L.J ⊕ Fin 2) ↪ V := ⟨Sum.elim L.jEmb g,by
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (L.jEmb.injective he)
    · fin_cases j <;> simp [g, jEmb, rEmb, uEmb] at he <;>
        have he' := L.e.injective he <;> cases he'
    · fin_cases i <;> simp [g, jEmb, rEmb, uEmb] at he <;>
        have he' := L.e.injective he <;> cases he'
    · fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | (exfalso
           simp only [g] at he
           have he' := L.e.injective he
           cases he')⟩
  have hA := L.matA_det hf
  have hs : principalSchur (original G) L.jEmb g 0 1 =
      (L.matK + L.matD.transpose * L.matA⁻¹ * L.matB) r w := by
    simp [principalSchur,skewSchur,matA,matB,matD,matK,g,Matrix.mul_apply]
  have hdet := (det_two_ne_zero_iff_entry _
    (principalSchur_transpose (original G) L.jEmb g (original_skew G) hA)
    (by norm_num : (2 : FieldExt V) ≠ 0)).mpr (by rwa [hs])
  have hfull := (det_ne_zero_principalSchur_iff (original G) L.jEmb g (original_skew G) hA).mpr hdet
  have hmatch := (extended_generic_range_iff G e).mp hfull
  have hrange : Set.range e = (L.J : Set V) ∪ {f (L.a r)} ∪ {L.uEmb w} := by
    ext x
    constructor
    · rintro ⟨(i | i),rfl⟩
      · exact Or.inl (Or.inl (by change L.e (.inl i) ∈ L.J; rw [L.eJ]; exact i.prop))
      · fin_cases i
        · exact Or.inl (Or.inr (by change g 0 = _; simp [g,rEmb,L.eR]))
        · exact Or.inr (by change g 1 = _; simp [g])
    · rintro ((hx | hx) | hx)
      · exact ⟨.inl ⟨x,hx⟩,L.eJ ⟨x,hx⟩⟩
      · exact ⟨.inr 0,by change g 0 = x; simpa [g,rEmb,L.eR] using hx.symm⟩
      · exact ⟨.inr 1,by change g 1 = x; simpa [g] using hx.symm⟩
  rw [hrange] at hmatch
  exact actual_root_local_witness C hI r.val (L.J : Set V) (f (L.a r)) (L.uEmb w)
    (L.rootD r) L.Jinternal L.Joutside (L.blockCover r) hmatch

/-- A support edge between surviving vertices gives a matching on the union of their
    fibers. -/
theorem kept_edge_witness (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (hf : Function.Involutive f)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V) (ha : ∀ r ∈ B, a r ≠ 0)
    (x y : L.Coords) (hx : L.collapse B x = x) (hy : L.collapse B y = y)
    (hxy : (L.support B a).Adj (L.e x) (L.e y)) :
    MatchingOn G (L.fiberAt B x ∪ L.fiberAt B y) := by
  have hJ := inverse_preserves_component_zeros L.matA L.label (L.matA_det hf) (L.matA_zero hI)
  have hrow (r : L.Roots) (u : L.Roots ⊕ L.W) := padded_root_entries L.label L.matA⁻¹ hJ
    (scaleA B a) (scaleB B a) L.matB L.matD L.matK (L.matD_zero hI) r u
  have hsingle (z : L.Coords) (hz : L.collapse B z = z) (hn : ¬ L.isOmittedRoot B z) :=
    L.fiber_singleton B z hz hn
  have hroot (r : L.Roots) (hr : r ∉ B) (z : L.Coords) (hz : L.collapse B z = z)
      (h : (L.support B a).Adj (L.e (.inr (.inr r))) (L.e z)) :
      MatchingOn G (L.fiberAt B (.inr (.inr r)) ∪ L.fiberAt B z) := by
    have hh := (L.support_iff B a _ _).mp h
    rcases z with i | (u | s)
    · exfalso; apply hh
      change -(weightedRows L.label (scaleB B a) L.matD i r) = 0
      rw [weightedRows_apply]
      by_cases he : L.label i = some r
      · rw [he]; simp [scaleB,hr]
      · simp [L.matD_zero hI i r he]
    · rw [L.fiber_root B r hr,hsingle _ hz (by rintro ⟨s,_,hs⟩; cases hs)]
      apply L.root_entry_local hI hf r u
      change paddedDirect L.label L.matA⁻¹ (scaleA B a) (scaleB B a) L.matB L.matD L.matK r u ≠ 0 at hh
      rw [(hrow r u).1 (by simp [scaleA,scaleB,hr])] at hh
      exact hh
    · exact False.elim (hh rfl)
  by_cases hrx : L.isOmittedRoot B x
  · obtain ⟨r,hr,rfl⟩ := hrx
    exact hroot r hr y hy hxy
  by_cases hry : L.isOmittedRoot B y
  · obtain ⟨r,hr,rfl⟩ := hry
    rw [Set.union_comm]
    exact hroot r hr x hx hxy.symm
  rw [hsingle x hx hrx,hsingle y hy hry]
  have hadj : G.Adj (L.e x) (L.e y) := by
    by_contra hn
    have h := (L.support_iff B a x y).mp hxy
    apply h
    have hz := original_zero G hn
    have hz' := original_zero G (fun h => hn h.symm)
    rcases x with i | (u | r) <;> rcases y with j | (v | s)
    · exact hz
    · change weightedRows L.label (scaleA B a) L.matB i v = 0
      rw [weightedRows_apply]; change L.matB i v = 0 at hz; rw [hz,mul_zero]
    · change weightedRows L.label (scaleB B a) L.matD i s = 0
      rw [weightedRows_apply]; change L.matD i s = 0 at hz; rw [hz,mul_zero]
    · change -(weightedRows L.label (scaleA B a) L.matB j u) = 0
      rw [weightedRows_apply]; change L.matB j u = 0 at hz'; simp [hz']
    · exact hz
    · have hs : s ∈ B := by by_contra h; exact hry ⟨s,h,rfl⟩
      change -(paddedDirect L.label L.matA⁻¹ (scaleA B a) (scaleB B a) L.matB L.matD L.matK s u) = 0
      rw [(hrow s u).2 (by simp [scaleA,scaleB,hs,inv_mul_cancel₀ (ha s hs)])]
      change L.matK s u = 0 at hz'; simp [hz']
    · change -(weightedRows L.label (scaleB B a) L.matD j r) = 0
      rw [weightedRows_apply]; change L.matD j r = 0 at hz'; simp [hz']
    · have hr : r ∈ B := by by_contra h; exact hrx ⟨r,h,rfl⟩
      change paddedDirect L.label L.matA⁻¹ (scaleA B a) (scaleB B a) L.matB L.matD L.matK r v = 0
      rw [(hrow r v).2 (by simp [scaleA,scaleB,hr,inv_mul_cancel₀ (ha r hr)])]
      exact hz
    · rfl
  apply matchingOn_insert_pair hadj (Or.inl rfl) (Or.inr rfl)
  have hempty : ({L.e x} ∪ {L.e y} : Set V) ∩ away (L.e x) (L.e y) = ∅ := by
    ext v; simp [away]; tauto
  rw [hempty]
  exact ⟨id,fun _ => rfl,fun _ h => False.elim h⟩

end RegularLayout
end MMN
