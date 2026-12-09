/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterminantNumerator
import MMN.TutteHomogeneity

/-!
# Incidence degrees of the cleared Jacobian

A bordered entry contributes one copy of each of its selected terminal
incidences in addition to the internal determinant degree. The weighted
Euler identity removes the common internal factors without a division of
polynomials.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators
open MvPolynomial Matrix

section Euler
variable {E : Type*} [Fintype E]

private theorem weightedEuler_mul (w : E → ℕ) (f g : MvPolynomial E ℤ) :
    (∑ e : E, w e • (X e * pderiv e (f * g))) =
      (∑ e : E, w e • (X e * pderiv e f)) * g +
      f * (∑ e : E, w e • (X e * pderiv e g)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.pderiv_mul]
  simp only [nsmul_eq_mul]
  ring

/-- Cancel a homogeneous nonzero factor in a weighted degree calculation. -/
theorem isWeightedHomogeneous_of_mul (w : E → ℕ) {f g : MvPolynomial E ℤ}
    (hf : f ≠ 0) {a b : ℕ} (h : f.IsWeightedHomogeneous w a)
    (hfg : (f * g).IsWeightedHomogeneous w (a + b)) : g.IsWeightedHomogeneous w b := by
  apply isWeightedHomogeneous_of_euler
  have he := hfg.sum_weight_X_mul_pderiv
  rw [weightedEuler_mul, h.sum_weight_X_mul_pderiv] at he
  apply mul_left_cancel₀ hf
  rw [add_nsmul] at he
  simp only [nsmul_eq_mul] at he ⊢
  linear_combination he

/-- The degree of the cleared polynomial follows from the numerator identity
even when the numerator has more powers of the determinant in its denominator. -/
theorem certificate_isWeightedHomogeneous (w : E → ℕ) {D P Q : MvPolynomial E ℤ}
    (hD : D ≠ 0) {a b s r : ℕ}
    (hd : D.IsWeightedHomogeneous w a) (hp : P.IsWeightedHomogeneous w (2*r*a + b))
    (h : D^(2*r)*Q = D^s*P) :
    Q.IsWeightedHomogeneous w (s*a+b) := by
  apply isWeightedHomogeneous_of_mul w (pow_ne_zero _ hD) (a := 2*r*a)
  · simpa [nsmul_eq_mul] using hd.pow (2*r)
  · rw [h]
    have hprod := (hd.pow s).mul hp
    convert hprod using 1
    simp [nsmul_eq_mul]
    <;> ring

end Euler

section Numerator
variable {E I W P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

private theorem bordered_weight (w : E → ℕ) (a : I → ℕ) (b : W → ℕ)
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W (MvPolynomial E ℤ)) (i j : W)
    (hJ : ∀ u v, (J u v).IsWeightedHomogeneous w (a u + a v))
    (hC : ∀ u v, (C u v).IsWeightedHomogeneous w (a u + b v))
    (hD : ∀ u v, (D u v).IsWeightedHomogeneous w (b u + b v)) :
    (borderedNumerator J C D i j).IsWeightedHomogeneous w ((∑ u, a u + ∑ u, a u) + (b i+b j)) := by
  have he := det_isWeightedHomogeneous w (Sum.elim a (fun _ : Unit => b i))
    (Sum.elim a (fun _ : Unit => b j)) (borderedMatrix J C D i j) (by
      rintro (u|u) (v|v)
      · exact hJ u v
      · exact hC u j
      · change (-C v i).IsWeightedHomogeneous w (b i + a v)
        simpa [add_comm] using (hC v i).neg
      · exact hD i j)
  simpa [borderedNumerator, Fintype.sum_sum_type, add_assoc, add_left_comm, add_comm] using he

/-- Every determinant term uses each selected response pair once. -/
theorem numerator_isWeightedHomogeneous (w : E → ℕ) (a : I → ℕ) (b : W → ℕ)
    (J : Matrix I I (MvPolynomial E ℤ)) (C : Matrix I W (MvPolynomial E ℤ))
    (D : Matrix W W (MvPolynomial E ℤ)) (u v : P → W) (e : P → E)
    (hJ : ∀ i j, (J i j).IsWeightedHomogeneous w (a i + a j))
    (hC : ∀ i j, (C i j).IsWeightedHomogeneous w (a i + b j))
    (hD : ∀ i j, (D i j).IsWeightedHomogeneous w (b i + b j)) :
    (integerJacobianNumerator J C D u v e).IsWeightedHomogeneous w
      (2*Fintype.card P*((∑ i, a i) + ∑ i, a i) + ∑ i, (b (u i) + b (v i))) := by
  let d := (∑ i, a i) + ∑ i, a i
  have hdet : J.det.IsWeightedHomogeneous w d := det_isWeightedHomogeneous w a a J hJ
  have hentry (i j : P) :
      (integerDerivativeNumerators J C D u v e i j).IsWeightedHomogeneous w
        ((d + d + (b (u i)+b (v i))) + 0) := by
    have hh := bordered_weight w a b J C D (u i) (v i) hJ hC hD
    have h1 := hdet.mul (IsWeightedHomogeneous.logDerivative hh (e j))
    have h2 := hh.mul (IsWeightedHomogeneous.logDerivative hdet (e j))
    unfold integerDerivativeNumerators logPolynomialDerivative
    rw [add_zero]
    apply MvPolynomial.IsWeightedHomogeneous.sub
    · simpa [d, add_assoc, add_left_comm, add_comm] using h1
    · simpa [d, add_assoc, add_left_comm, add_comm] using h2
  have htotal := det_isWeightedHomogeneous w
    (fun i => d+d+(b (u i)+b (v i))) (fun _ => 0) _ hentry
  have heq : (∑ i : P, (d+d+(b (u i)+b (v i)))) + ∑ _ : P, 0 =
      2*Fintype.card P*d + ∑ i : P, (b (u i)+b (v i)) := by
    simp [Finset.sum_add_distrib, nsmul_eq_mul]
    ring
  simpa only [heq, integerJacobianNumerator] using htotal

end Numerator
end MMN.RandomizedQuartic
