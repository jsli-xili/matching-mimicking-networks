/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RepairAlgebra
import MMN.RandomizedQuarticDenominator
import Mathlib.Tactic

/-! # Exterior products and change of coordinates
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators Matrix

variable {F A W : Type*} [Field F] [Fintype A] [Fintype W]

/-- The old wedge representation agrees with a difference of outer products. -/
theorem wedge_as_outer (x y : A → F) :
    wedgeRow x y = Matrix.vecMulVec x y - Matrix.vecMulVec y x := by
  ext i j
  rfl

/-- Applying a linear response map to both factors of a wedge is precisely
matrix congruence. This is the exterior transform used on Jacobian columns. -/
theorem wedge_transport (B : Matrix A W F) (x y : A → F) :
    wedgeRow (x ᵥ* B) (y ᵥ* B) = B.transpose * (wedgeRow x y * B) := by
  rw [wedge_as_outer, wedge_as_outer, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec]
  have hx : B.transpose *ᵥ x = x ᵥ* B := by
    rw [← Matrix.vecMul_transpose B.transpose x, Matrix.transpose_transpose]
  have hy : B.transpose *ᵥ y = y ᵥ* B := by
    rw [← Matrix.vecMul_transpose B.transpose y, Matrix.transpose_transpose]
  rw [hx, hy]

/-- Integral row coordinates give integral exterior coordinates, including
logarithmic derivative multipliers. -/
theorem wedge_entry_mem (R : Subring F) (x y : W → F) (c : F)
    (hx : ∀ i, x i ∈ R) (hy : ∀ i, y i ∈ R) (hc : c ∈ R) (i j : W) :
    c * wedgeRow x y i j ∈ R := by
  change c * (x i*y j-y i*x j) ∈ R
  exact R.mul_mem hc (R.sub_mem (R.mul_mem (hx i) (hy j)) (R.mul_mem (hy i) (hx j)))

/-- The local basis argument instantiated on the actual finite family of
maximal response row minors; terminal identity rows supply nonzeroness. -/
theorem exists_integral_response_basis {I : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq W] (R : Subring F)
    (cmp : ∀ a b : F, a ≠ 0 → b ≠ 0 → a/b ∈ R ∨ b/a ∈ R)
    (J : Matrix I I F) (C : Matrix I W F) :
    ∃ b : W → I ⊕ W, ((responseEmbedding J C).submatrix b id).det ≠ 0 ∧
      ∀ a i, (responseEmbedding J C * ((responseEmbedding J C).submatrix b id)⁻¹) a i ∈ R := by
  classical
  let V := responseEmbedding J C
  let f : (W → I ⊕ W) → F := fun b => (V.submatrix b id).det
  have hn : ∃ b ∈ (Finset.univ : Finset (W → I ⊕ W)), f b ≠ 0 := by
    refine ⟨Sum.inr,Finset.mem_univ _,?_⟩
    change ((responseEmbedding J C).submatrix Sum.inr id).det ≠ 0
    rw [response_terminal_minor]
    exact one_ne_zero
  obtain ⟨b,_,hb,hdiv⟩ := exists_minimal_divisor R cmp Finset.univ f hn
  exact ⟨b,hb,integral_normalized_rows R V b hb (fun q => hdiv q (Finset.mem_univ q))⟩

end MMN.RandomizedQuartic
