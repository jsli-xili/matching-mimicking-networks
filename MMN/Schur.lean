/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Skew Schur complements

Establishes transpose, determinant, and nonsingularity identities for Schur complements
of skew-symmetric matrices.
-/

namespace MMN

open Matrix

variable {F I W : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- Elimination of the mandatory first block in a skew matrix. -/
noncomputable def skewSchur (A : Matrix I I F) (C : Matrix I W F)
    (D : Matrix W W F) : Matrix W W F :=
  D + C.transpose * A⁻¹ * C

/-- Restricting the optional indices commutes with eliminating the same
mandatory indices. The restriction map can be an inclusion or a reindexing. -/
theorem skewSchur_submatrix {Z : Type*} (f : Z → W)
    (A : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F) :
    (skewSchur A C D).submatrix f f =
      skewSchur A (C.submatrix id f) (D.submatrix f f) := by
  ext i j
  simp [skewSchur, Matrix.mul_apply]

/-- Determinant formula for eliminating a mandatory invertible skew block. -/
theorem det_skewSchur [Fintype W] [DecidableEq W]
    (A : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A C (-C.transpose) D).det = A.det * (skewSchur A C D).det := by
  let _ := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  simp [skewSchur]

theorem det_ne_zero_skewSchur_iff [Fintype W] [DecidableEq W]
    (A : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A C (-C.transpose) D).det ≠ 0 ↔ (skewSchur A C D).det ≠ 0 := by
  rw [det_skewSchur A C D hA, mul_ne_zero_iff]
  simp [hA]

theorem transpose_inv_of_skew (A : Matrix I I F) (hA : A.det ≠ 0)
    (hskew : A.transpose = -A) : A⁻¹ᵀ = -A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hskew]
  apply Matrix.inv_eq_left_inv
  simpa using Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)

theorem skewSchur_transpose (A : Matrix I I F) (C : Matrix I W F)
    (D : Matrix W W F) (hA : A.det ≠ 0)
    (haskew : A.transpose = -A) (hdskew : D.transpose = -D) :
    (skewSchur A C D).transpose = -skewSchur A C D := by
  simp only [skewSchur, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_inv_of_skew A hA haskew, hdskew, Matrix.mul_neg, Matrix.neg_mul, neg_add,
    Matrix.mul_assoc]

/-- Eliminate the indices given by `f` and retain those given by `g`. -/
noncomputable def principalSchur {V : Type*} (A : Matrix V V F) (f : I → V) (g : W → V) :
    Matrix W W F :=
  skewSchur (A.submatrix f f) (A.submatrix f g) (A.submatrix g g)

theorem principalSchur_submatrix {V Z : Type*} (A : Matrix V V F)
    (f : I → V) (g : W → V) (j : Z → W) :
    (principalSchur A f g).submatrix j j = principalSchur A f (g ∘ j) := by
  rw [principalSchur, skewSchur_submatrix]
  rfl

theorem principalSchur_transpose {V : Type*} (A : Matrix V V F) (f : I → V) (g : W → V)
    (hA : A.transpose = -A) (hf : (A.submatrix f f).det ≠ 0) :
    (principalSchur A f g).transpose = -principalSchur A f g := by
  apply skewSchur_transpose _ _ _ hf
  · ext i j
    exact congrFun (congrFun hA (f i)) (f j)
  · ext i j
    exact congrFun (congrFun hA (g i)) (g j)

/-- Determinant formula for the principal submatrix containing the mandatory
and the chosen optional indices. -/
theorem det_ne_zero_principalSchur_iff {V : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix V V F) (f : I → V) (g : W → V)
    (hA : A.transpose = -A) (hf : (A.submatrix f f).det ≠ 0) :
    (A.submatrix (Sum.elim f g) (Sum.elim f g)).det ≠ 0 ↔ (principalSchur A f g).det ≠ 0 := by
  have hblock : A.submatrix (Sum.elim f g) (Sum.elim f g) =
      Matrix.fromBlocks (A.submatrix f f) (A.submatrix f g) (-(A.submatrix f g).transpose)
        (A.submatrix g g) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · have h := congrFun (congrFun hA (f j)) (g i)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simpa using h
    · rfl
  rw [hblock]
  exact det_ne_zero_skewSchur_iff _ _ _ hf

/-- The balanced root elimination is the specific Schur complement encoded
by the additive residual formula. -/
theorem skewSchur_balanced (Q L : Matrix I I F) (P U : Matrix I W F)
    (D : Matrix W W F) (hL : L.det ≠ 0) :
    skewSchur (balancedBlock Q L) (Matrix.fromRows P U) D = residual L⁻¹ Q P U D := by
  have hunit := isUnit_iff_ne_zero.mpr hL
  have hInv := (balanced_inverse Q L L⁻¹ (Matrix.mul_nonsing_inv L hunit)
    (Matrix.nonsing_inv_mul L hunit)).2
  rw [skewSchur, Matrix.inv_eq_left_inv hInv, Matrix.transpose_fromRows, balancedInverse,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul]
  unfold residual
  simp only [sub_eq_add_neg, Matrix.mul_assoc]
  abel

/-- A component's contribution is multiplied by the square of its boundary
scaling, with its root-to-boundary Schur term fixed by inverse scaling. -/
theorem component_scaling {R : Type*} (J : Matrix I I F) (B : Matrix I W F)
    (C : Matrix I R F) (a : F) (ha : a ≠ 0) :
    (a • B).transpose * J * (a • B) = a ^ 2 • (B.transpose * J * B) ∧
    (a⁻¹ • C).transpose * J * (a • B) = C.transpose * J * B := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  constructor
  · rw [pow_two]
  · rw [mul_inv_cancel₀ ha, one_smul]

end MMN
