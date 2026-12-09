/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CutResponsePreservation
import MMN.CutStateLeading
import MMN.CompressionAlgebra

/-! # Principal minors of the response algebra

The upper triangle determines the skew response. Its principal determinants
are polynomials in those coordinates, so a specialization preserving their
relations preserves every nonzero principal determinant.
-/

namespace MMN.RandomizedQuartic
open Matrix

section Coordinates
variable {W X K : Type*} [LinearOrder W] [Field K]

noncomputable def responsePrincipalPolynomial (g : X → W) :
    Matrix X X (MvPolynomial (UpperPair W) ℚ) := fun i j =>
  if h : g i < g j then MvPolynomial.X ⟨(g i,g j),h⟩
  else if h : g j < g i then -MvPolynomial.X ⟨(g j,g i),h⟩ else 0

variable [CharZero K]

theorem responsePrincipalPolynomial_eval (g : X → W) (z : UpperPair W → K) :
    (responsePrincipalPolynomial g).map (MvPolynomial.aeval (R := ℚ) z) =
      (skewFromUpper z).submatrix g g := by
  ext i j
  change MvPolynomial.aeval (R := ℚ) z (responsePrincipalPolynomial g i j) =
    skewFromUpper z (g i) (g j)
  by_cases h : g i < g j
  · simp [responsePrincipalPolynomial,skewFromUpper,h]
  · by_cases h' : g j < g i <;> simp [responsePrincipalPolynomial,skewFromUpper,h,h']

variable [Fintype W] [Fintype X] [DecidableEq X]

theorem principal_det_preserved (A B : Matrix W W K) (g : X → W)
    (hA : A.transpose = -A) (hB : B.transpose = -B)
    (hrel : ∀ p : MvPolynomial (UpperPair W) ℚ,
      MvPolynomial.aeval (upperCoordinates B) p = 0 ↔
        MvPolynomial.aeval (upperCoordinates A) p = 0) :
    (B.submatrix g g).det ≠ 0 ↔ (A.submatrix g g).det ≠ 0 := by
  let L := responsePrincipalPolynomial g
  have h2 : (2 : K) ≠ 0 := by norm_num
  have he (C : Matrix W W K) (hc : C.transpose = -C) :
      MvPolynomial.aeval (R := ℚ) (upperCoordinates C) L.det = (C.submatrix g g).det := by
    rw [(MvPolynomial.aeval (R := ℚ) (upperCoordinates C)).map_det L]
    change ((responsePrincipalPolynomial g).map
      (MvPolynomial.aeval (R := ℚ) (upperCoordinates C))).det = _
    rw [responsePrincipalPolynomial_eval,skewFromUpper_upperCoordinates C h2 hc]
  have hz := hrel L.det
  rw [he B hB,he A hA] at hz
  exact not_congr hz

end Coordinates

section Slices
variable {E W X K : Type*} [LinearOrder W] [Fintype W]
  [Fintype X] [DecidableEq X] [Field K] [CharZero K]
  [Algebra (MvPolynomial E ℤ) K] [IsFractionRing (MvPolynomial E ℤ) K]

private theorem slice_skew (w : E → ℕ) (H : Matrix W W (MvPolynomial E ℤ))
    (hH : H.transpose = -H) :
    (Matrix.of (fun i j => weightSlice w 2 (H i j))).transpose =
      -(Matrix.of (fun i j => weightSlice w 2 (H i j))) := by
  ext1 i j
  change weightSlice w 2 (H j i) = -weightSlice w 2 (H i j)
  rw [show H j i = -H i j from congrFun (congrFun hH i) j]
  simp [weightSlice]

private theorem ratio_skew (D : MvPolynomial E ℤ) (H : Matrix W W (MvPolynomial E ℤ))
    (hH : H.transpose = -H) :
    (Matrix.of (fun i j => algebraMap (MvPolynomial E ℤ) K (H i j) /
      algebraMap (MvPolynomial E ℤ) K D)).transpose =
    -(Matrix.of (fun i j => algebraMap (MvPolynomial E ℤ) K (H i j) /
      algebraMap (MvPolynomial E ℤ) K D)) := by
  ext i j
  change algebraMap (MvPolynomial E ℤ) K (H j i) / algebraMap (MvPolynomial E ℤ) K D =
    -(algebraMap (MvPolynomial E ℤ) K (H i j) / algebraMap (MvPolynomial E ℤ) K D)
  rw [show H j i = -H i j from congrFun (congrFun hH i) j, map_neg, neg_div]

private theorem ratio_principal_det_ne_zero (D : MvPolynomial E ℤ)
    (H : Matrix W W (MvPolynomial E ℤ)) (g : X → W) (hD : D ≠ 0) :
    ((Matrix.of (fun i j => algebraMap (MvPolynomial E ℤ) K (H i j) /
      algebraMap (MvPolynomial E ℤ) K D)).submatrix g g).det ≠ 0 ↔
      (H.submatrix g g).det ≠ 0 := by
  let f := algebraMap (MvPolynomial E ℤ) K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hd : f D ≠ 0 := fun h => hD (hf (h.trans (map_zero f).symm))
  have hm : (Matrix.of (fun i j => f (H i j) / f D)).submatrix g g =
      (f D)⁻¹ • (H.submatrix g g).map f := by
    ext i j
    change f (H (g i) (g j)) / f D = (f D)⁻¹ * f (H (g i) (g j))
    rw [div_eq_mul_inv,mul_comm]
  change ((Matrix.of (fun i j => f (H i j) / f D)).submatrix g g).det ≠ 0 ↔ _
  rw [hm,Matrix.det_smul]
  change (f D)⁻¹ ^ Fintype.card X * (f.mapMatrix (H.submatrix g g)).det ≠ 0 ↔ _
  rw [← f.map_det]
  constructor
  · intro hn hz
    simp [hz] at hn
  · intro hn
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd))
      (fun hz => hn (hf (hz.trans (map_zero f).symm)))

/-- The nonzero principal minors of the original response give nonzero
cut-degree-two slices of the corresponding cleared state determinants. -/
theorem cutPrincipalSlice_of_response_relations (w : E → ℕ) (D F : MvPolynomial E ℤ)
    (H : Matrix W W (MvPolynomial E ℤ)) (g : X → W)
    (hD : D ≠ 0) (hF : F ≠ 0) (hd0 : weightSlice w 2 D ≠ 0)
    (hskew : H.transpose = -H)
    (hdivD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hdivF : Polynomial.X ^ 2 ∣ weightLift w F)
    (hdivH : ∀ i j, Polynomial.X ^ 2 ∣ weightLift w (H i j))
    (hident : D * (H.submatrix g g).det = D ^ Fintype.card X * F)
    (hrel : ∀ p : MvPolynomial (UpperPair W) ℚ,
      MvPolynomial.aeval (fun q : UpperPair W =>
        algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 (H q.val.1 q.val.2)) /
          algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 D)) p = 0 ↔
      MvPolynomial.aeval (fun q : UpperPair W =>
        algebraMap (MvPolynomial E ℤ) K (H q.val.1 q.val.2) /
          algebraMap (MvPolynomial E ℤ) K D) p = 0) : weightSlice w 2 F ≠ 0 := by
  let f := algebraMap (MvPolynomial E ℤ) K
  let H₀ : Matrix W W (MvPolynomial E ℤ) := Matrix.of (fun i j => weightSlice w 2 (H i j))
  let A : Matrix W W K := Matrix.of (fun i j => f (H i j) / f D)
  let B : Matrix W W K := Matrix.of (fun i j => f (H₀ i j) / f (weightSlice w 2 D))
  have hHA : (H.submatrix g g).det ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hident
    exact mul_ne_zero (pow_ne_zero _ hD) hF hident.symm
  have hA : (A.submatrix g g).det ≠ 0 :=
    (ratio_principal_det_ne_zero (K := K) D H g hD).mpr hHA
  have hB : (B.submatrix g g).det ≠ 0 := by
    apply (principal_det_preserved A B g (ratio_skew (K := K) D H hskew)
      (ratio_skew (K := K) (weightSlice w 2 D) H₀ (slice_skew w H hskew)) hrel).mpr
    exact hA
  have hH₀ := (ratio_principal_det_ne_zero (K := K) (weightSlice w 2 D) H₀ g hd0).mp hB
  apply cutState_leading_ne_zero w D F (H.submatrix g g) hdivD hdivF
    (fun i j => hdivH (g i) (g j)) hident hd0
  exact hH₀

/-- A degree-tight term of a maximal Jacobian certificate suffices for each
principal state; the response-relation hypothesis is obtained from the minor. -/
theorem cutPrincipalSlice_of_tight_certificate {P : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] (w : E → ℕ) (D Q F : MvPolynomial E ℤ)
    (H : Matrix W W (MvPolynomial E ℤ)) (g : X → W)
    (r : P → UpperPair W) (c : P → E) (s : ℕ)
    (δ : E → Derivation ℚ K K) (hδ : ∀ e p,
      δ e (algebraMap (MvPolynomial E ℤ) K p) =
        algebraMap (MvPolynomial E ℤ) K (logPolynomialDerivative e p))
    (z : E → K) (hz : IsTranscendenceBasis ℚ z)
    (hbasis : Submodule.span K (Set.range (fun i j => δ j (z i))) = ⊤)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hF : F ≠ 0) (hDo : polynomialWeightOrder w D = 2)
    (hskew : H.transpose = -H)
    (hdivF : Polynomial.X ^ 2 ∣ weightLift w F)
    (hdivH : ∀ i j, Polynomial.X ^ 2 ∣ weightLift w (H i j))
    (hident : D * (H.submatrix g g).det = D ^ Fintype.card X * F)
    (hcert : D ^ (2*Fintype.card P) * Q = D ^ s *
      (cutDerivativeMatrix D (fun a => H (r a).val.1 (r a).val.2) c).det)
    (a : E →₀ ℕ) (ha : Q.coeff a ≠ 0) (htight : exponentWeight w a = 2*s)
    (hrank : (Matrix.of (fun (i : UpperPair W) j => δ j
      (algebraMap (MvPolynomial E ℤ) K (H i.val.1 i.val.2) /
        algebraMap (MvPolynomial E ℤ) K D))).rank ≤ Fintype.card P) :
    weightSlice w 2 F ≠ 0 := by
  have hd0 : weightSlice w 2 D ≠ 0 := by
    obtain ⟨b,hb,hw⟩ := (polynomialWeightOrder_spec w D hD).1
    exact (weightSlice_ne_zero_iff w 2 D).mpr ⟨b,hb,hw.trans hDo⟩
  have hdivD := weightLift_dvd_of_order w 2 D (Or.inr hDo.ge)
  refine cutPrincipalSlice_of_response_relations (K := K) w D F H g hD hF hd0
    hskew hdivD hdivF hdivH hident ?_
  exact cutResponse_preserves_relations w D Q (fun i : UpperPair W => H i.val.1 i.val.2)
    r c s δ hδ z hz hbasis hD hQ hDo (fun i => hdivH i.val.1 i.val.2) hcert a ha htight hrank

end Slices
end MMN.RandomizedQuartic
