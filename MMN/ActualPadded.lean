/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.LayoutMatrix
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Padded matrix realization

Builds the Tutte matrix in regular-layout coordinates over an algebraic closure and
proves the block identities used by padded compression.
-/

set_option maxHeartbeats 4000000

namespace MMN
open Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} {S I : Set V} {C : OddBarrier G S} {f : V → V} {k : ℕ}

namespace RegularLayout

abbrev Coords (L : RegularLayout (I := I) C f k) := L.J ⊕ ((L.Roots ⊕ L.W) ⊕ L.Roots)
abbrev FieldExt (V : Type*) := AlgebraicClosure (TutteField V)

noncomputable def original (G : SimpleGraph V) : Matrix V V (FieldExt V) :=
  (genericTutteMatrix G).map (algebraMap (TutteField V) (FieldExt V))

theorem original_skew (G : SimpleGraph V) : (original G).transpose = -original G := by
  ext i j
  change algebraMap _ _ (genericTutteMatrix G j i) = -algebraMap _ _ (genericTutteMatrix G i j)
  rw [← map_neg]
  exact congrArg (algebraMap (TutteField V) (FieldExt V))
    (congrFun (congrFun (genericTutteMatrix_transpose G) i) j)

theorem original_zero (G : SimpleGraph V) {x y : V} (h : ¬ G.Adj x y) :
    original G x y = 0 := by
  change algebraMap _ _ (genericTutteMatrix G x y) = 0
  rw [genericTutteMatrix_apply_of_not_adj h,map_zero]

noncomputable def matA (L : RegularLayout (I := I) C f k) := (original G).submatrix L.jEmb L.jEmb
noncomputable def matB (L : RegularLayout (I := I) C f k) := (original G).submatrix L.jEmb L.uEmb
noncomputable def matD (L : RegularLayout (I := I) C f k) := (original G).submatrix L.jEmb L.rEmb
noncomputable def matH (L : RegularLayout (I := I) C f k) := (original G).submatrix L.uEmb L.uEmb
noncomputable def matK (L : RegularLayout (I := I) C f k) := (original G).submatrix L.rEmb L.uEmb

theorem matA_skew (L : RegularLayout (I := I) C f k) : L.matA.transpose = -L.matA := by
  ext i j
  exact congrFun (congrFun (original_skew G) (L.jEmb i)) (L.jEmb j)
theorem matH_skew (L : RegularLayout (I := I) C f k) : L.matH.transpose = -L.matH := by
  ext i j
  exact congrFun (congrFun (original_skew G) (L.uEmb i)) (L.uEmb j)
theorem matA_zero (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (i j : L.J)
    (h : L.label i ≠ L.label j) : L.matA i j = 0 := original_zero G (L.j_cross_zero hI i j h)
theorem matD_zero (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (i : L.J) (r : L.Roots)
    (h : L.label i ≠ some r) : L.matD i r = 0 := original_zero G (L.jr_cross_zero hI i r h)
theorem matA_det (L : RegularLayout (I := I) C f k) (hf : Function.Involutive f) : L.matA.det ≠ 0 :=
  (extended_generic_range_iff G L.jEmb).mpr (L.j_matching hf)

/-- The padded block matrix represents the original Tutte matrix in the layout coordinates. -/
theorem original_shape (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) :
    fullPaddedMatrix L.matA L.matB L.matD L.matH L.matK = (original G).submatrix L.e L.e := by
  have hsk (x y : V) : original G y x = -original G x y :=
    congrFun (congrFun (original_skew G) x) y
  ext (i | (u | r)) (j | (v | s))
  · rfl
  · rfl
  · rfl
  · exact (hsk (L.jEmb j) (L.uEmb u)).symm
  · rfl
  · exact (hsk (L.rEmb s) (L.uEmb u)).symm
  · exact (hsk (L.jEmb j) (L.rEmb r)).symm
  · rfl
  · change (0 : FieldExt V) = original G (L.rEmb r) (L.rEmb s)
    exact (original_zero G (L.rr_zero hI r s)).symm

theorem rootL_det (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) :
    (rootL (L.matK + L.matD.transpose * L.matA⁻¹ * L.matB)).det ≠ 0 := by
  have hA := L.matA_det hf
  have hJ := transpose_inv_of_skew L.matA hA L.matA_skew
  have hzero : L.matD.transpose * L.matA⁻¹ * L.matD = 0 := by
    rw [componentRows_contribution_sum L.label L.matA⁻¹
      (inverse_preserves_component_zeros L.matA L.label hA (L.matA_zero hI)) L.matD L.matD]
    simp only [single_root_contribution_zero L.label L.matA⁻¹ L.matD hJ
      (by norm_num : (2 : FieldExt V) ≠ 0) (L.matD_zero hI), Finset.sum_const_zero]
  apply rootL_of_mandatory_det L.matA L.matB L.matD L.matH L.matK hA L.matA_skew hzero
  rw [L.original_shape hI]
  exact (extended_generic_range_iff G L.mandEmb).mpr (L.mandatory_matching hf hm)

/-- Component scales: one on the background, a(r) on a selected regular
    block, and zero on an omitted block. The explicit decidable-equality
    instance matches the one in `select_full_padded_matrix`. -/
noncomputable def scaleA {R F : Type*} [Field F] [DecidableEq R]
    (B : Finset R) (a : R → F) : Option R → F := fun c => match c with
  | none => 1
  | some r => if r ∈ B then a r else 0
noncomputable def scaleB {R F : Type*} [Field F] [DecidableEq R]
    (B : Finset R) (a : R → F) : Option R → F := fun c => match c with
  | none => 1
  | some r => if r ∈ B then (a r)⁻¹ else 0
noncomputable def padded (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (a : L.Roots → FieldExt V) :
    Matrix L.Coords L.Coords (FieldExt V) :=
  fullPaddedMatrix L.matA (weightedRows L.label (scaleA B a) L.matB)
    (weightedRows L.label (scaleB B a) L.matD) L.matH
    (paddedDirect L.label L.matA⁻¹ (scaleA B a) (scaleB B a) L.matB L.matD L.matK)

theorem padded_skew (L : RegularLayout (I := I) C f k) (B : Finset L.Roots) (a : L.Roots → FieldExt V) :
    (L.padded B a).transpose = -L.padded B a :=
  fullPaddedMatrix_skew _ _ _ _ _ L.matA_skew L.matH_skew

/-- Select a single padded matrix whose support admits a matching for every feasible state containing the internal vertices. -/
theorem actual_selection (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) :
    ∃ B : Finset L.Roots, B.card ≤ L.W.card.choose 2 ∧
      ∃ a : L.Roots → FieldExt V, (∀ r ∈ B, a r ≠ 0) ∧
      ∀ (Y : Set V), I ⊆ Y → MatchingOn G Y →
        MatchingOn (skewSupportGraph ((L.padded B a).submatrix L.e.symm L.e.symm)
          (by ext i j; exact congrFun (congrFun (L.padded_skew B a) (L.e.symm i)) (L.e.symm j))
          (by norm_num : (2 : FieldExt V) ≠ 0)) Y := by
  classical
  obtain ⟨B,hB,a,ha,_,hstates⟩ := select_full_padded_matrix L.label L.matA L.matB L.matD
    L.matH L.matK (L.matA_det hf) L.matA_skew L.matH_skew (L.matA_zero hI) (L.matD_zero hI)
    (by norm_num : (2 : FieldExt V) ≠ 0) (L.rootL_det hI hf hm)
  refine ⟨B,by simpa only [Fintype.card_coe] using hB,a,ha,?_⟩
  intro Y hY hM
  let eY := L.stateEmb Y
  let j : L.BoundaryState Y → L.W := Subtype.val
  have hdet := (extended_generic_range_iff (F := FieldExt V) G eY).mpr (by rwa [L.state_range Y hY])
  have hstate := hstates (L.BoundaryState Y) j
  rw [L.original_shape hI] at hstate
  have hdet' : ((L.padded B a).submatrix (paddedStateMap j)
    (paddedStateMap j)).det ≠ 0 := by
    unfold padded scaleA scaleB
    exact hstate.mp hdet
  let M := (L.padded B a).submatrix L.e.symm L.e.symm
  have hMsk : M.transpose = -M := by
    ext i j; exact congrFun (congrFun (L.padded_skew B a) (L.e.symm i)) (L.e.symm j)
  have hshape : M.submatrix eY eY = (L.padded B a).submatrix
      (paddedStateMap j) (paddedStateMap j) := by
    ext x y
    change L.padded B a (L.e.symm (L.e (paddedStateMap j x)))
      (L.e.symm (L.e (paddedStateMap j y))) =
        L.padded B a (paddedStateMap j x) (paddedStateMap j y)
    simp only [Equiv.symm_apply_apply]
  have hnew : (M.submatrix eY eY).det ≠ 0 := by rw [hshape]; exact hdet'
  have hs := matchingOn_support_range M hMsk (by norm_num : (2 : FieldExt V) ≠ 0) eY hnew
  rwa [L.state_range Y hY] at hs

end RegularLayout
end MMN
