/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.Schur
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! # Differentiating the Schur response

The matrix Leibniz rule gives the differential of the Schur complement.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Apply a scalar derivation entrywise. -/
def matrixDiff {I J : Type*} (δ : Derivation K F F) (A : Matrix I J F) : Matrix I J F :=
  fun i j => δ (A i j)

theorem matrixDiff_mul {I J L : Type*} [Fintype J]
    (δ : Derivation K F F) (A : Matrix I J F) (B : Matrix J L F) :
    matrixDiff δ (A * B) = matrixDiff δ A * B + A * matrixDiff δ B := by
  ext i j
  simp only [matrixDiff, Matrix.mul_apply, Matrix.add_apply, map_sum, δ.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  simp only [mul_comm, add_comm]

theorem matrixDiff_fromRows {I J L : Type*} (δ : Derivation K F F)
    (A : Matrix I L F) (B : Matrix J L F) :
    matrixDiff δ (Matrix.fromRows A B) = Matrix.fromRows (matrixDiff δ A) (matrixDiff δ B) := by
  ext (i | i) j <;> rfl

theorem matrixDiff_zero {I J : Type*} (δ : Derivation K F F) :
    matrixDiff δ (0 : Matrix I J F) = 0 := by
  ext i j
  simp [matrixDiff]

theorem matrixDiff_one {I : Type*} [DecidableEq I] (δ : Derivation K F F) :
    matrixDiff δ (1 : Matrix I I F) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [matrixDiff, Matrix.one_apply, h, Derivation.map_one_eq_zero]

section Response
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- The response embedding has a terminal identity block. -/
noncomputable def responseEmbedding (J : Matrix I I F) (C : Matrix I W F) :
    Matrix (I ⊕ W) W F := Matrix.fromRows (-(J⁻¹ * C)) 1

theorem responseEmbedding_right (J : Matrix I I F) (C : Matrix I W F)
    (D : Matrix W W F) (hJ : J.det ≠ 0) :
    Matrix.fromBlocks J C (-C.transpose) D * responseEmbedding J C =
      Matrix.fromRows 0 (skewSchur J C D) := by
  rw [responseEmbedding, Matrix.fromBlocks_mul_fromRows]
  simp [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), skewSchur, add_comm]

theorem responseEmbedding_left (J : Matrix I I F) (C : Matrix I W F)
    (D : Matrix W W F) (hJ : J.det ≠ 0) (hs : J.transpose = -J)
    (hd : D.transpose = -D) :
    (responseEmbedding J C).transpose * Matrix.fromBlocks J C (-C.transpose) D =
      Matrix.fromCols 0 (skewSchur J C D) := by
  have hA : (Matrix.fromBlocks J C (-C.transpose) D).transpose =
      -Matrix.fromBlocks J C (-C.transpose) D := by
    rw [Matrix.fromBlocks_transpose, hs, hd, Matrix.transpose_neg, Matrix.transpose_transpose]
    ext (i | i) (j | j) <;> simp
  have h := congrArg Matrix.transpose (responseEmbedding_right J C D hJ)
  rw [Matrix.transpose_mul, hA, Matrix.transpose_fromRows, Matrix.transpose_zero,
    skewSchur_transpose J C D hJ hs hd, Matrix.mul_neg] at h
  have hn := congrArg Neg.neg h
  simpa only [neg_neg, Matrix.fromCols_neg, neg_zero] using hn

/-- Differentiate AV=(0,Z), multiply on the left by Vᵀ, and use the
zero terminal derivative of V. No differentiation of a matrix inverse needed. -/
theorem schur_differential (δ : Derivation K F F)
    (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (hJ : J.det ≠ 0) (hs : J.transpose = -J) (hd : D.transpose = -D) :
    matrixDiff δ (skewSchur J C D) =
      (responseEmbedding J C).transpose *
        (matrixDiff δ (Matrix.fromBlocks J C (-C.transpose) D) * responseEmbedding J C) := by
  let A := Matrix.fromBlocks J C (-C.transpose) D
  let V := responseEmbedding J C
  let Z := skewSchur J C D
  have hr : A * V = Matrix.fromRows 0 Z := responseEmbedding_right J C D hJ
  have hl : V.transpose * A = Matrix.fromCols 0 Z := responseEmbedding_left J C D hJ hs hd
  have h := congrArg (matrixDiff δ) hr
  rw [matrixDiff_mul, matrixDiff_fromRows, matrixDiff_zero] at h
  have h' := congrArg (fun M => V.transpose * M) h
  change V.transpose * (matrixDiff δ A * V + A * matrixDiff δ V) =
    V.transpose * Matrix.fromRows 0 (matrixDiff δ Z) at h'
  rw [Matrix.mul_add, ← Matrix.mul_assoc V.transpose A, hl] at h'
  have hz : Matrix.fromCols (0 : Matrix W I F) Z * matrixDiff δ V = 0 := by
    dsimp only [V, responseEmbedding]
    rw [matrixDiff_fromRows, matrixDiff_one, Matrix.fromCols_mul_fromRows]
    simp
  have hright : V.transpose * Matrix.fromRows (0 : Matrix I W F) (matrixDiff δ Z) =
      matrixDiff δ Z := by
    dsimp only [V, responseEmbedding]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    simp
  rw [hz, add_zero, hright] at h'
  exact h'.symm

end Response
end MMN.RandomizedQuartic
