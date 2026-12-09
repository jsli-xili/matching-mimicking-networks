/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticIntegralMinor
import Mathlib.Tactic

/-! # Derivations of the Schur response

The exterior-column identities identify the logarithmic Jacobian
with the matrix to which the cleared-minor theorem applies.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators Matrix

variable {K F I W P : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype I] [DecidableEq I] [Fintype W] [LinearOrder W]

/-- Coordinates of an actual family of scalar derivations of a response. -/
def derivativeColumns (δ : P → Derivation K F F) (Z : Matrix W W F) :
    Matrix (UpperPair W) P F := fun p q => upperCoordinates (matrixDiff (δ q) Z) p

/-- A derivative supported on a single oriented edge gives its weighted
 response wedge. The orientation is fixed by the order of a,b. -/
theorem schur_edge_derivative (δ : Derivation K F F)
    (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (hJ : J.det ≠ 0) (hs : J.transpose = -J) (hd : D.transpose = -D)
    (a b : I ⊕ W) (c : F)
    (hδ : matrixDiff δ (Matrix.fromBlocks J C (-C.transpose) D) =
      c • wedgeRow (Pi.single a 1) (Pi.single b 1)) :
    matrixDiff δ (skewSchur J C D) =
      c • wedgeRow (responseEmbedding J C a) (responseEmbedding J C b) := by
  have hw := wedge_transport (responseEmbedding J C)
    (Pi.single a (1:F)) (Pi.single b (1:F))
  rw [Matrix.single_vecMul,Matrix.single_vecMul,one_smul,one_smul] at hw
  rw [schur_differential δ J C D hJ hs hd,hδ,Matrix.smul_mul,Matrix.mul_smul,← hw]
  rfl

theorem derivativeColumns_eq_wedgeColumns (δ : P → Derivation K F F)
    (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (hJ : J.det ≠ 0) (hs : J.transpose = -J) (hd : D.transpose = -D)
    (x y : P → I ⊕ W) (c : P → F)
    (hδ : ∀ q, matrixDiff (δ q) (Matrix.fromBlocks J C (-C.transpose) D) =
      c q • wedgeRow (Pi.single (x q) 1) (Pi.single (y q) 1)) :
    derivativeColumns δ (skewSchur J C D) = wedgeColumns (responseEmbedding J C) x y c := by
  ext p q
  change upperCoordinates (matrixDiff (δ q) (skewSchur J C D)) p = _
  rw [schur_edge_derivative (δ q) J C D hJ hs hd (x q) (y q) (c q) (hδ q)]
  rfl

section Polynomial
variable {E Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
variable [Algebra (MvPolynomial E ℤ) F] [IsFractionRing (MvPolynomial E ℤ) F]

/-- The polynomial denominator certificate for a selected minor of
edge-supported derivations. The hypothesis `hδ` specifies the derivative
identity for the input matrix. -/
theorem integer_polynomial_cleared_jacobian (e : P ⊕ Q ≃ UpperPair W)
    (δ : P → Derivation K F F)
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W F)
    (hJ : (J.map (algebraMap (MvPolynomial E ℤ) F)).det ≠ 0)
    (hs : (J.map (algebraMap (MvPolynomial E ℤ) F)).transpose =
      -(J.map (algebraMap (MvPolynomial E ℤ) F))) (hd : D.transpose = -D)
    (x y : P → I ⊕ W) (c : P → MvPolynomial E ℤ)
    (hδ : ∀ q, matrixDiff (δ q) (Matrix.fromBlocks
      (J.map (algebraMap (MvPolynomial E ℤ) F))
      (C.map (algebraMap (MvPolynomial E ℤ) F))
      (-(C.map (algebraMap (MvPolynomial E ℤ) F)).transpose) D) =
      algebraMap (MvPolynomial E ℤ) F (c q) •
        wedgeRow (Pi.single (x q) 1) (Pi.single (y q) 1)) :
    ∃ q : MvPolynomial E ℤ, algebraMap (MvPolynomial E ℤ) F q =
      (J.map (algebraMap (MvPolynomial E ℤ) F)).det^(Fintype.card W-1) *
        ((derivativeColumns δ (skewSchur
          (J.map (algebraMap (MvPolynomial E ℤ) F))
          (C.map (algebraMap (MvPolynomial E ℤ) F)) D)).submatrix (e ∘ Sum.inl) id).det := by
  have h2 : (2:F) ≠ 0 := by
    intro h
    have he : algebraMap (MvPolynomial E ℤ) F 2 = algebraMap (MvPolynomial E ℤ) F 0 := by
      rwa [map_ofNat, map_zero]
    have hn := IsFractionRing.injective (MvPolynomial E ℤ) F he
    norm_num at hn
  rw [derivativeColumns_eq_wedgeColumns δ _ _ D hJ hs hd x y _ hδ]
  exact cleared_wedge_minor_integral e J C hJ x y c h2

end Polynomial
end MMN.RandomizedQuartic
