/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionScaling
import MMN.CloneAll

/-!
# Component compression bridge

Connects the padded determinant calculation to equivalence of feasible-state families
after component replacement.
-/

namespace MMN
open Matrix
open scoped Matrix BigOperators

variable {F I W : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The balanced block is nonsingular exactly when its cross block L is
    nonsingular. A nonzero vector x in the kernel of L gives the null vector
    (0, x) of the balanced block; for invertible L use `balanced_inverse`. -/
theorem balancedBlock_det_ne_zero_iff (Q L : Matrix I I F) :
    (balancedBlock Q L).det ≠ 0 ↔ L.det ≠ 0 := by
  constructor
  · intro h hL
    obtain ⟨x,hx,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hL
    let z : I ⊕ I → F := Sum.elim 0 x
    have hz : z ≠ 0 := by
      intro he
      apply hx
      funext i
      exact congrFun he (Sum.inr i)
    have hzl : z ∘ Sum.inl = 0 := rfl
    have hzr : z ∘ Sum.inr = x := rfl
    have hzero : balancedBlock Q L *ᵥ z = 0 := by
      rw [balancedBlock, Matrix.fromBlocks_mulVec, hzl, hzr]
      simp only [Matrix.mulVec_zero, Matrix.zero_mulVec, hker, zero_add, add_zero] <;>
        funext i <;> cases i <;> rfl
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hz,hzero⟩)
  · intro hL
    have hunit := isUnit_iff_ne_zero.mpr hL
    exact Matrix.det_ne_zero_of_left_inverse
      (balanced_inverse Q L L⁻¹ (Matrix.mul_nonsing_inv L hunit)
        (Matrix.nonsing_inv_mul L hunit)).2

/-- All restrictions to optional indices commute with the balanced
    elimination. The same L and U are used for every state. -/
theorem balanced_residual_state_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    (Q L : Matrix I I F) (P U : Matrix I W F) (D : Matrix W W F)
    (hL : L.det ≠ 0) (j : Z → W) :
    (Matrix.fromBlocks (balancedBlock Q L)
      ((Matrix.fromRows P U).submatrix id j)
      (-((Matrix.fromRows P U).submatrix id j).transpose)
      (D.submatrix j j)).det ≠ 0 ↔
      ((residual L⁻¹ Q P U D).submatrix j j).det ≠ 0 := by
  have h := (balancedBlock_det_ne_zero_iff Q L).mpr hL
  rw [det_ne_zero_skewSchur_iff _ _ _ h, ← skewSchur_submatrix,
    skewSchur_balanced Q L P U D hL]

/-- A mandatory matched set and a balanced matched root block yield an invertible cross block under the stated block decomposition. -/
theorem cross_block_invertible_of_matching {V R : Type*} [LinearOrder V]
    [Fintype R] [DecidableEq R] (G : SimpleGraph V)
    (f : R ↪ V) (g : I ⊕ I → V) (e : R ⊕ (I ⊕ I) ↪ V)
    (he : (e : R ⊕ (I ⊕ I) → V) = Sum.elim f g)
    (hfirst : MatchingOn G (Set.range f)) (hfull : MatchingOn G (Set.range e))
    (Q L : Matrix I I (TutteField V))
    (hshape : principalSchur (genericTutteMatrix G) f g = balancedBlock Q L) :
    L.det ≠ 0 := by
  have h₁ := (genericTutte_range_iff G f).mpr hfirst
  have h₂ := (genericTutte_range_iff G e).mpr hfull
  have hfull' : ((genericTutteMatrix G).submatrix (Sum.elim f g) (Sum.elim f g)).det ≠ 0 := by
    rw [← he]
    exact h₂
  have h := (det_ne_zero_principalSchur_iff (genericTutteMatrix G) f g
    (genericTutteMatrix_transpose G) h₁).mp hfull'
  rw [hshape] at h
  exact (balancedBlock_det_ne_zero_iff Q L).mp h

/-- A two-by-two skew-symmetric matrix is nonsingular precisely when its off-diagonal entry
    is nonzero. -/
theorem det_two_ne_zero_iff_entry (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) :
    A.det ≠ 0 ↔ A 0 1 ≠ 0 := by
  have hs (i j : Fin 2) : A j i = -A i j := congrFun (congrFun hA i) j
  have hd (i : Fin 2) : A i i = 0 := by
    have h := hs i i
    have hz : 2 * A i i = 0 := by linear_combination h
    exact (mul_eq_zero.mp hz).resolve_left h2
  rw [Matrix.det_fin_two, hd 0, hd 1, hs 0 1]
  simp [mul_ne_zero_iff]

/-- A nonzero root-to-external Schur entry gives a matching on the eliminated interior
    together with the root and external vertex. -/
theorem root_entry_matching {V R : Type*} [LinearOrder V]
    [Fintype R] [DecidableEq R] (G : SimpleGraph V)
    (f : R ↪ V) (g : Fin 2 → V) (e : R ⊕ Fin 2 ↪ V)
    (he : (e : R ⊕ Fin 2 → V) = Sum.elim f g)
    (hfirst : MatchingOn G (Set.range f))
    (hentry : principalSchur (genericTutteMatrix G) f g 0 1 ≠ 0) :
    MatchingOn G (Set.range e) := by
  have h₁ := (genericTutte_range_iff G f).mpr hfirst
  have hsk := genericTutteMatrix_transpose G
  have h₂ := (det_two_ne_zero_iff_entry _
    (principalSchur_transpose (genericTutteMatrix G) f g hsk h₁) (by norm_num)).mpr hentry
  have h₃ := (det_ne_zero_principalSchur_iff (genericTutteMatrix G) f g hsk h₁).mpr h₂
  apply (genericTutte_range_iff G e).mp
  rw [he]
  exact h₃

end MMN
