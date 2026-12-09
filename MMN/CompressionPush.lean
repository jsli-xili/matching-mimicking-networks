/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionAlgebra

/-!
# Transporting component bases

Proves congruence identities that transport component contributions through the Schur
residual without changing their span.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I W C : Type*} [Field F] [Fintype I] [Fintype W]
  [DecidableEq W] [DecidableEq I]

/-- Express the balanced-root residual as a congruence. The resulting linear map
    on skew-symmetric matrices preserves skew symmetry and transports linear
    combinations of component contributions. -/
theorem residual_eq_congruence (J Q : Matrix I I F) (P U : Matrix I W F)
    (D : Matrix W W F) :
    residual J Q P U D =
      (Matrix.fromRows (J.transpose * U) (1 : Matrix W W F)).transpose *
        Matrix.fromBlocks Q P (-P.transpose) D *
          Matrix.fromRows (J.transpose * U) (1 : Matrix W W F) := by
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [residual, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    sub_eq_add_neg]
  abel

/-- Pushing a skew perturbation through the fixed linear map leaves it skew. -/
theorem congruence_preserves_skew (E : Matrix I W F) (A : Matrix I I F)
    (hA : A.transpose = -A) : (E.transpose * A * E).transpose = -(E.transpose * A * E) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Select a spanning subfamily of the pushed contributions in the residual coordinate
    space. -/
theorem pushed_component_basis [Fintype C] [LinearOrder W]
    (E : Matrix I W F) (A : C → Matrix I I F)
    (h2 : (2 : F) ≠ 0) (hA : ∀ c, (A c).transpose = -A c) :
    ∃ B : Finset C, B.card ≤ (Fintype.card W).choose 2 ∧
      ∃ a : C → F, (∑ c, E.transpose * A c * E) =
        ∑ c ∈ B, a c • (E.transpose * A c * E) := by
  exact skew_component_basis (fun c => E.transpose * A c * E) h2
    (fun c => congruence_preserves_skew E (A c) (hA c))

end MMN
