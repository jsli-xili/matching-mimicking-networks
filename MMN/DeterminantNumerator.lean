/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.Schur
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! # Determinantal numerators of Schur derivatives

Bordering the internal block by one row and one column clears a response
entry by the internal determinant. Differentiating this quotient clears every
Jacobian entry by the square of the internal determinant.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped Matrix BigOperators

section Border
variable {R I W : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- The bordered determinant has one additional row and column, which may
come from different terminal indices. -/
def borderedMatrix (J : Matrix I I R) (C : Matrix I W R) (D : Matrix W W R)
    (i j : W) : Matrix (I ⊕ Unit) (I ⊕ Unit) R :=
  Matrix.fromBlocks J (fun a _ => C a j) (fun _ a => -C a i) (fun _ _ => D i j)

noncomputable def borderedNumerator (J : Matrix I I R) (C : Matrix I W R)
    (D : Matrix W W R) (i j : W) : R := (borderedMatrix J C D i j).det

theorem borderedNumerator_map {S : Type*} [CommRing S] (f : R →+* S)
    (J : Matrix I I R) (C : Matrix I W R) (D : Matrix W W R) (i j : W) :
    f (borderedNumerator J C D i j) = borderedNumerator (J.map f) (C.map f) (D.map f) i j := by
  unfold borderedNumerator
  rw [f.map_det]
  congr 1
  ext (a|a) (b|b) <;> simp [borderedMatrix, Matrix.map_apply, Matrix.fromBlocks]

end Border

section Derivative
variable {K F I W : Type*} [Field K] [Field F] [Algebra K F]
  [Fintype I] [DecidableEq I]

theorem borderedNumerator_eq (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (i j : W) (hJ : J.det ≠ 0) :
    borderedNumerator J C D i j = J.det * skewSchur J C D i j := by
  let _ := J.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hJ)
  let B : Matrix I Unit F := Matrix.of fun a _ => C a j
  let L : Matrix Unit I F := Matrix.of fun _ a => -C a i
  let U : Matrix Unit Unit F := Matrix.of fun _ _ => D i j
  change (Matrix.fromBlocks J B L U).det = _
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_eq_elem_of_subsingleton _ ()]
  congr 1
  simp [B, L, U, skewSchur, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_neg_distrib,
    neg_mul, sub_eq_add_neg]

theorem borderedNumerator_div (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (i j : W) (hJ : J.det ≠ 0) :
    skewSchur J C D i j = borderedNumerator J C D i j / J.det := by
  rw [borderedNumerator_eq J C D i j hJ]
  field_simp

/-- Clearing a differentiated quotient by the square of its denominator. -/
theorem quotient_derivative_numerator (δ : Derivation K F F) (a b : F) (hb : b ≠ 0) :
    b^2 * δ (a/b) = b * δ a - a * δ b := by
  rw [δ.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem response_derivative_numerator (δ : Derivation K F F)
    (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (i j : W) (hJ : J.det ≠ 0) :
    J.det^2 * δ (skewSchur J C D i j) =
      J.det * δ (borderedNumerator J C D i j) - borderedNumerator J C D i j * δ J.det := by
  rw [borderedNumerator_div J C D i j hJ]
  exact quotient_derivative_numerator δ _ _ hJ

end Derivative

section Integral
variable {E I W P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- Logarithmic differentiation preserves the exponent vector of a monomial. -/
noncomputable def logPolynomialDerivative (e : E) (p : MvPolynomial E ℤ) : MvPolynomial E ℤ :=
  MvPolynomial.X e * MvPolynomial.pderiv e p

theorem logPolynomialDerivative_monomial (e : E) (a : E →₀ ℕ) (c : ℤ) :
    logPolynomialDerivative e (MvPolynomial.monomial a c) =
      a e • MvPolynomial.monomial a c := by
  exact MvPolynomial.X_mul_pderiv_monomial

theorem logPolynomialDerivative_coeff (e : E) (p : MvPolynomial E ℤ) (a : E →₀ ℕ) :
    (logPolynomialDerivative e p).coeff a = (a e : ℤ) * p.coeff a := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [logPolynomialDerivative_monomial, MvPolynomial.coeff_smul]
    by_cases h : b = a <;> simp_all [MvPolynomial.coeff_monomial, nsmul_eq_mul]
  | add p q hp hq =>
    have he : logPolynomialDerivative e (p+q) = logPolynomialDerivative e p + logPolynomialDerivative e q := by
      simp [logPolynomialDerivative, map_add, mul_add]
    rw [he, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, mul_add]

/-- The integer numerator matrix of a selected logarithmic Jacobian minor. -/
noncomputable def integerDerivativeNumerators
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W (MvPolynomial E ℤ)) (i j : P → W) (e : P → E) :
    Matrix P P (MvPolynomial E ℤ) := fun a b =>
  let H := borderedNumerator J C D (i a) (j a)
  J.det * logPolynomialDerivative (e b) H - H * logPolynomialDerivative (e b) J.det

/-- A polynomial whose evaluation can use ordinary determinants and integer
arithmetic, without expanding its monomials. -/
noncomputable def integerJacobianNumerator
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W (MvPolynomial E ℤ)) (i j : P → W) (e : P → E) : MvPolynomial E ℤ :=
  (integerDerivativeNumerators J C D i j e).det

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Connect the concrete polynomial numerator to field-valued log derivatives.
The compatibility is the ordinary extension of logarithmic differentiation
from the integer polynomial ring to its fraction field. -/
theorem integerJacobianNumerator_eq
    (f : MvPolynomial E ℤ →+* F) (δ : E → Derivation K F F)
    (hcompat : ∀ e p, f (logPolynomialDerivative e p) = δ e (f p))
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W (MvPolynomial E ℤ)) (i j : P → W) (e : P → E)
    (hJ : (J.map f).det ≠ 0) :
    f (integerJacobianNumerator J C D i j e) =
      (J.map f).det^(2 * Fintype.card P) *
        (Matrix.of (fun a b : P => δ (e b) (skewSchur (J.map f) (C.map f) (D.map f) (i a) (j a)))).det := by
  let A : Matrix P P F := Matrix.of (fun a b : P =>
    δ (e b) (skewSchur (J.map f) (C.map f) (D.map f) (i a) (j a)))
  have he : (integerDerivativeNumerators J C D i j e).map f = (J.map f).det^2 • A := by
    ext a b
    change f (integerDerivativeNumerators J C D i j e a b) = _
    simp only [integerDerivativeNumerators, map_sub, map_mul, hcompat, f.map_det,
      borderedNumerator_map, Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]
    exact (response_derivative_numerator (δ (e b)) (J.map f) (C.map f) (D.map f) (i a) (j a) hJ).symm
  change f (integerDerivativeNumerators J C D i j e).det = _
  rw [f.map_det]
  change ((integerDerivativeNumerators J C D i j e).map f).det = _
  rw [he, Matrix.det_smul, ← pow_mul]

end Integral
end MMN.RandomizedQuartic
