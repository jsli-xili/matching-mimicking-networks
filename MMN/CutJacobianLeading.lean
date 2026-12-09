/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutPolynomialOrder

/-! # The leading logarithmic Jacobian minor

Each response numerator and its common denominator have a factor t².
The cleared derivative entries then have a factor t⁴. The leading minor
can be calculated before or after taking these weight slices.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix
open Matrix

variable {E P : Type*} [Fintype P] [DecidableEq P]

noncomputable def cutDerivativeMatrix (D : MvPolynomial E ℤ)
    (H : P → MvPolynomial E ℤ) (e : P → E) : Matrix P P (MvPolynomial E ℤ) :=
  fun a b => D * logPolynomialDerivative (e b) (H a) - H a * logPolynomialDerivative (e b) D

noncomputable def cutLeadingMinor (w : E → ℕ) (D : MvPolynomial E ℤ)
    (H : P → MvPolynomial E ℤ) (e : P → E) : MvPolynomial E ℤ :=
  (cutDerivativeMatrix (weightSlice w 2 D) (fun a => weightSlice w 2 (H a)) e).det

/-- A factor and its constant coefficient for a single derivative entry. -/
theorem cutDerivative_entry_factor (w : E → ℕ) (D H : MvPolynomial E ℤ) (e : E)
    (hD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hH : Polynomial.X ^ 2 ∣ weightLift w H) :
    ∃ u : Polynomial (MvPolynomial E ℤ),
      weightLift w (D * logPolynomialDerivative e H - H * logPolynomialDerivative e D) =
        Polynomial.X ^ 4 * u ∧
      u.coeff 0 = weightSlice w 2 D * logPolynomialDerivative e (weightSlice w 2 H) -
        weightSlice w 2 H * logPolynomialDerivative e (weightSlice w 2 D) := by
  obtain ⟨d,hd⟩ := hD
  obtain ⟨h,hh⟩ := hH
  obtain ⟨de,hde⟩ := weightLift_logDerivative_dvd w 2 D e ⟨d,hd⟩
  obtain ⟨he,hhe⟩ := weightLift_logDerivative_dvd w 2 H e ⟨h,hh⟩
  refine ⟨d*he-h*de, ?_, ?_⟩
  · rw [map_sub, map_mul, map_mul, hd, hh, hde, hhe]
    ring
  · change Polynomial.constantCoeff (d*he-h*de) = _
    rw [map_sub, map_mul, map_mul]
    change d.coeff 0 * he.coeff 0 - h.coeff 0 * de.coeff 0 = _
    rw [← factor_leading_coeff hd, ← factor_leading_coeff hh,
      ← factor_leading_coeff hde, ← factor_leading_coeff hhe]
    change weightSlice w 2 D * weightSlice w 2 (logPolynomialDerivative e H) -
      weightSlice w 2 H * weightSlice w 2 (logPolynomialDerivative e D) = _
    rw [weightSlice_logDerivative, weightSlice_logDerivative]

/-- The cleared numerator of an r-minor is divisible by t^(4r).
Its coefficient at that degree is the determinant of the normalized
logarithmic numerator matrix at t=0. -/
theorem cutDerivative_det_factor (w : E → ℕ) (D : MvPolynomial E ℤ)
    (H : P → MvPolynomial E ℤ) (e : P → E)
    (hD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hH : ∀ a, Polynomial.X ^ 2 ∣ weightLift w (H a)) :
    ∃ u : Polynomial (MvPolynomial E ℤ),
      weightLift w (cutDerivativeMatrix D H e).det =
        Polynomial.X ^ (4 * Fintype.card P) * u ∧
      u.coeff 0 = cutLeadingMinor w D H e := by
  classical
  choose U hU using fun a b : P => cutDerivative_entry_factor w D (H a) (e b) hD (hH a)
  let A : Matrix P P (Polynomial (MvPolynomial E ℤ)) := U
  have hm : (cutDerivativeMatrix D H e).map (weightLift w) =
      (Polynomial.X : Polynomial (MvPolynomial E ℤ)) ^ 4 • A := by
    ext1 a b
    exact (hU a b).1
  have h0 : A.map Polynomial.constantCoeff =
      cutDerivativeMatrix (weightSlice w 2 D) (fun a => weightSlice w 2 (H a)) e := by
    ext1 a b
    exact (hU a b).2
  refine ⟨A.det, ?_, ?_⟩
  · rw [(weightLift w).map_det]
    change ((cutDerivativeMatrix D H e).map (weightLift w)).det = _
    rw [hm, Matrix.det_smul, ← pow_mul]
  · change Polynomial.constantCoeff A.det = _
    rw [(Polynomial.constantCoeff (R := MvPolynomial E ℤ)).map_det A]
    change (A.map Polynomial.constantCoeff).det = _
    rw [h0]
    rfl

/-- Use the cleared polynomial identity without dividing by a polynomial.
The lower bound and the equality case both follow from additivity of orders. -/
theorem cutCertificate_order (w : E → ℕ) (D Q : MvPolynomial E ℤ)
    (H : P → MvPolynomial E ℤ) (e : P → E) (s : ℕ)
    (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hDo : polynomialWeightOrder w D = 2)
    (hH : ∀ a, Polynomial.X ^ 2 ∣ weightLift w (H a))
    (h : D ^ (2*Fintype.card P) * Q = D ^ s * (cutDerivativeMatrix D H e).det) :
    2*s ≤ polynomialWeightOrder w Q ∧
      (polynomialWeightOrder w Q = 2*s → cutLeadingMinor w D H e ≠ 0) := by
  let p := (cutDerivativeMatrix D H e).det
  have hp : p ≠ 0 := by
    intro hz
    have hn : D ^ (2*Fintype.card P) * Q ≠ 0 := mul_ne_zero (pow_ne_zero _ hD) hQ
    exact hn (by simpa [p,hz] using h)
  have hdvd := weightLift_dvd_of_order w 2 D (Or.inr (by rw [hDo]))
  obtain ⟨u,hu,hu0⟩ := cutDerivative_det_factor w D H e hdvd hH
  change weightLift w p = _ at hu
  have hpn := weightLift_ne_zero w p hp
  have hpo : polynomialWeightOrder w p = 4*Fintype.card P + u.natTrailingDegree :=
    factor_order hu hpn
  have he := congrArg (polynomialWeightOrder w) h
  change polynomialWeightOrder w (D^(2*Fintype.card P)*Q) =
    polynomialWeightOrder w (D^s*p) at he
  rw [polynomialWeightOrder_mul w _ _ (pow_ne_zero _ hD) hQ,
    polynomialWeightOrder_mul w _ _ (pow_ne_zero _ hD) hp,
    polynomialWeightOrder_pow w D hD, polynomialWeightOrder_pow w D hD,
    hDo, hpo] at he
  constructor
  · omega
  · intro ht
    have hzero : u.natTrailingDegree = 0 := by omega
    have horder : (weightLift w p).natTrailingDegree = 4*Fintype.card P := by
      change polynomialWeightOrder w p = _
      rw [hpo,hzero,add_zero]
    rw [← hu0]
    exact factor_leading_ne_zero hu hpn horder

/-- A support exponent of weight `2*s` with nonzero coefficient certifies
that the leading minor is nonzero. -/
theorem cutCertificate_tight_support (w : E → ℕ) (D Q : MvPolynomial E ℤ)
    (H : P → MvPolynomial E ℤ) (e : P → E) (s : ℕ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hDo : polynomialWeightOrder w D = 2)
    (hH : ∀ a, Polynomial.X ^ 2 ∣ weightLift w (H a))
    (h : D ^ (2*Fintype.card P) * Q = D ^ s * (cutDerivativeMatrix D H e).det)
    (a : E →₀ ℕ) (ha : Q.coeff a ≠ 0) (ht : exponentWeight w a = 2*s) :
    cutLeadingMinor w D H e ≠ 0 := by
  have hc := cutCertificate_order w D Q H e s hD hQ hDo hH h
  have hle := (polynomialWeightOrder_spec w Q hQ).2 a ha
  exact hc.2 (le_antisymm (ht ▸ hle) hc.1)

end MMN.RandomizedQuartic
