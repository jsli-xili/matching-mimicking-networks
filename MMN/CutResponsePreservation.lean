/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutJacobianLeading
import MMN.CutScaledRelations
import MMN.RandomizedQuarticSpecialization

/-! A tight cut preserves every relation and nonrelation on the response
algebra. Here the algebra is the image of the multivariate response
evaluation, and the rank witness uses actual field derivations. -/

namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix

variable {E K P R : Type*} [Field K] [CharZero K]
  [Algebra (MvPolynomial E ℤ) K] [IsFractionRing (MvPolynomial E ℤ) K]
  [Fintype P] [DecidableEq P]

/-- Clear a square Jacobian minor for ratios with a common nonzero denominator. -/
theorem ratio_derivation_det_ne_zero
    (δ : E → Derivation ℚ K K) (hδ : ∀ q p,
      δ q (algebraMap (MvPolynomial E ℤ) K p) =
        algebraMap (MvPolynomial E ℤ) K (logPolynomialDerivative q p))
    (D : MvPolynomial E ℤ) (H : P → MvPolynomial E ℤ) (c : P → E)
    (hD : D ≠ 0) (hN : (cutDerivativeMatrix D H c).det ≠ 0) :
    (Matrix.of (fun i j => δ (c j)
      (algebraMap (MvPolynomial E ℤ) K (H i) / algebraMap (MvPolynomial E ℤ) K D))).det ≠ 0 := by
  let k := algebraMap (MvPolynomial E ℤ) K
  have hik : Function.Injective k := IsFractionRing.injective _ _
  have hd : k D ≠ 0 := fun h => hD (hik (h.trans (map_zero k).symm))
  have hm : Matrix.of (fun i j => δ (c j) (k (H i) / k D)) =
      (k D)⁻¹ ^ 2 • (cutDerivativeMatrix D H c).map k := by
    ext1 i j
    change δ (c j) (k (H i) / k D) =
      (k D)⁻¹ ^ 2 * k (D * logPolynomialDerivative (c j) (H i) -
        H i * logPolynomialDerivative (c j) D)
    rw [Derivation.leibniz_div, hδ, hδ, map_sub, map_mul, map_mul]
    rfl
  change (Matrix.of (fun i j => δ (c j) (k (H i) / k D))).det ≠ 0
  rw [hm, Matrix.det_smul]
  change ((k D)⁻¹ ^ 2) ^ Fintype.card P * (k.mapMatrix (cutDerivativeMatrix D H c)).det ≠ 0
  rw [← k.map_det]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hd)))
    (fun h => hN (hik (h.trans (map_zero k).symm)))

/-- A degree-tight coefficient of the integral certificate gives a
surviving Jacobian minor. Consequently the original and the specialized
response families have exactly the same polynomial identities. -/
theorem cutResponse_preserves_relations [Fintype E] [Finite R]
    (w : E → ℕ) (D Q : MvPolynomial E ℤ) (H : R → MvPolynomial E ℤ)
    (r : P → R) (c : P → E) (s : ℕ)
    (δ : E → Derivation ℚ K K) (hδ : ∀ q p,
      δ q (algebraMap (MvPolynomial E ℤ) K p) =
        algebraMap (MvPolynomial E ℤ) K (logPolynomialDerivative q p))
    (z : E → K) (hz : IsTranscendenceBasis ℚ z)
    (hbasis : Submodule.span K (Set.range (fun i j => δ j (z i))) = ⊤)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hDo : polynomialWeightOrder w D = 2)
    (hH : ∀ i, Polynomial.X ^ 2 ∣ weightLift w (H i))
    (hident : D ^ (2 * Fintype.card P) * Q = D ^ s * (cutDerivativeMatrix D (H ∘ r) c).det)
    (a : E →₀ ℕ) (ha : Q.coeff a ≠ 0) (htight : exponentWeight w a = 2 * s)
    (hrank : (Matrix.of (fun i j => δ j (algebraMap (MvPolynomial E ℤ) K (H i) /
      algebraMap (MvPolynomial E ℤ) K D))).rank ≤ Fintype.card P) :
    ∀ p : MvPolynomial R ℚ,
      MvPolynomial.aeval (fun i => algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 (H i)) /
        algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 D)) p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap (MvPolynomial E ℤ) K (H i) /
        algebraMap (MvPolynomial E ℤ) K D) p = 0 := by
  classical
  let k := algebraMap (MvPolynomial E ℤ) K
  let old (i : R) : K := k (H i) / k D
  let spec (i : R) : K := k (weightSlice w 2 (H i)) / k (weightSlice w 2 D)
  let f₁ := MvPolynomial.aeval (R := ℚ) old
  let f₂ := MvPolynomial.aeval (R := ℚ) spec
  have hdiv : Polynomial.X ^ 2 ∣ weightLift w D := weightLift_dvd_of_order w 2 D (Or.inr hDo.ge)
  have hslice : weightSlice w 2 D ≠ 0 := by
    obtain ⟨b, hb, hw⟩ := (polynomialWeightOrder_spec w D hD).1
    exact (weightSlice_ne_zero_iff w 2 D).mpr ⟨b, hb, hw.trans hDo⟩
  have hker (p : MvPolynomial R ℚ) (hp : f₁ p = 0) : f₂ p = 0 :=
    cutScaled_relation_specializes w D H hdiv hH hslice p hp
  let f := cutDescend f₁ f₂ hker
  let e := f₁.range.val
  let y (i : R) := f₁.rangeRestrict (MvPolynomial.X i)
  have hy : Algebra.adjoin ℚ (Set.range y) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have heq : MvPolynomial.aeval y = f₁.rangeRestrict := by
      ext i
      simp [y]
    rw [heq]
    apply top_unique
    intro x _
    exact f₁.rangeRestrict_surjective x
  have hey (i : R) : e (y i) = old i := by
    change f₁ (MvPolynomial.X i) = old i
    simp [f₁]
  have hfy (i : R) : f (y i) = spec i := by simp [f, y, f₂]
  have hold : (cutDerivativeMatrix D (H ∘ r) c).det ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hident
    exact mul_ne_zero (pow_ne_zero _ hD) hQ hident
  have hnew := cutCertificate_tight_support w D Q (H ∘ r) c s hD hQ hDo
    (fun i => hH (r i)) hident a ha htight
  have hd_old := ratio_derivation_det_ne_zero δ hδ D (H ∘ r) c hD hold
  have hd_new := ratio_derivation_det_ne_zero δ hδ (weightSlice w 2 D)
    (fun i => weightSlice w 2 (H (r i))) c hslice hnew
  have hinj := specialization_injective_of_rank_minors f e Subtype.val_injective
    δ z hz hbasis y hy r c (δ ∘ c)
    (by simpa only [hey, old, Function.comp_apply] using hd_old)
    (by simpa only [hey, old] using hrank)
    (by simpa only [hfy, spec, Function.comp_apply] using hd_new)
  exact cutDescend_reflect_zero f₁ f₂ hker hinj

end MMN.RandomizedQuartic
