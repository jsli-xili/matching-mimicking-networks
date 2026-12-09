/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutRegularSpecialization
import MMN.CutPolynomialOrder
import Mathlib.RingTheory.Localization.FractionRing

/-! # Specialization of the actual scaled rational functions -/
namespace MMN.RandomizedQuartic

variable {E K : Type*} [Field K] [CharZero K]
  [Algebra (MvPolynomial E ℤ) K] [IsFractionRing (MvPolynomial E ℤ) K]

noncomputable def cutCoefficientLift (w : E → ℕ) :
    MvPolynomial E ℤ →+* Polynomial K :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial E ℤ) K)).comp (weightLift w)

theorem cutCoefficientLift_injective (w : E → ℕ) :
    Function.Injective (cutCoefficientLift (K := K) w) := by
  have hi : Function.Injective (algebraMap (MvPolynomial E ℤ) K) :=
    IsFractionRing.injective _ _
  have hw : Function.Injective (weightLift w) := by
    intro a b hab
    apply sub_eq_zero.mp
    by_contra h
    exact weightLift_ne_zero w (a-b) h (by rw [map_sub,hab,sub_self])
  exact (Polynomial.map_injective _ hi).comp hw

set_option maxHeartbeats 500000 in
/-- All rational polynomial relations of H_i/D remain true after replacing
both numerator and denominator by their cut-degree-two slices. -/
theorem cutScaled_relation_specializes {ι : Type*} (w : E → ℕ)
    (D : MvPolynomial E ℤ) (H : ι → MvPolynomial E ℤ)
    (hD : Polynomial.X^2 ∣ weightLift w D)
    (hH : ∀ i, Polynomial.X^2 ∣ weightLift w (H i))
    (hd0 : weightSlice w 2 D ≠ 0) (p : MvPolynomial ι ℚ)
    (hp : MvPolynomial.eval₂Hom (Rat.castHom K)
      (fun i => algebraMap (MvPolynomial E ℤ) K (H i) /
        algebraMap (MvPolynomial E ℤ) K D) p = 0) :
    MvPolynomial.eval₂Hom (Rat.castHom K)
      (fun i => algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 (H i)) /
        algebraMap (MvPolynomial E ℤ) K (weightSlice w 2 D)) p = 0 := by
  classical
  let A := MvPolynomial E ℤ
  let f : A →+* K := algebraMap A K
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let T := FractionRing (Polynomial K)
  let j : Polynomial K →+* T := algebraMap _ _
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let u : A →+* Polynomial K := cutCoefficientLift w
  have hu : Function.Injective u := cutCoefficientLift_injective (K := K) w
  have hju : Function.Injective (j.comp u) := fun _ _ h => hu (hj h)
  let φ : K →+* T := IsFractionRing.lift (g := j.comp u) hju
  have hφ (a : A) : φ (f a) = j (u a) :=
    IsFractionRing.lift_algebraMap hju a
  obtain ⟨d,hd⟩ := hD
  choose h hh using hH
  let d' : Polynomial K := d.map f
  let h' (i : ι) : Polynomial K := (h i).map f
  have huD : u D = Polynomial.X^2*d' := by
    change (weightLift w D).map f = _
    simp [hd,d']
  have huH (i : ι) : u (H i) = Polynomial.X^2*h' i := by
    change (weightLift w (H i)).map f = _
    simp [hh i,h']
  have hd' : d'.coeff 0 = f (weightSlice w 2 D) := by
    change (d.map f).coeff 0 = _
    rw [Polynomial.coeff_map]
    exact congrArg f (factor_leading_coeff hd).symm
  have hh' (i : ι) : (h' i).coeff 0 = f (weightSlice w 2 (H i)) := by
    change ((h i).map f).coeff 0 = _
    rw [Polynomial.coeff_map]
    exact congrArg f (factor_leading_coeff (hh i)).symm
  have hd'0 : d'.coeff 0 ≠ 0 := by
    rw [hd']
    exact fun hz => hd0 (hf (hz.trans (map_zero f).symm))
  have hjd : j d' ≠ 0 := by
    intro hz
    have he := hj (hz.trans (map_zero j).symm)
    exact hd'0 (by simp [he])
  have hjx : j Polynomial.X ≠ 0 := fun hz =>
    Polynomial.X_ne_zero (hj (hz.trans (map_zero j).symm))
  have hrat (i : ι) : φ (f (H i) / f D) = j (h' i) / j d' := by
    rw [map_div₀,hφ,hφ,huH,huD,map_mul,map_mul,map_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hjx)
  let c : ℚ →+* Polynomial K := Polynomial.C.comp (Rat.castHom K)
  have hc : φ.comp (Rat.castHom K) = j.comp c := by
    apply RingHom.ext
    intro q
    exact (eq_ratCast (φ.comp (Rat.castHom K)) q).trans
      (eq_ratCast (j.comp c) q).symm
  have hscaled := congrArg φ hp
  rw [MvPolynomial.map_eval₂Hom,hc,map_zero] at hscaled
  change MvPolynomial.eval₂Hom (j.comp c) (fun i => φ (f (H i) / f D)) p = 0 at hscaled
  simp_rw [hrat] at hscaled
  have hspecial := cutFraction_relation_specializes j
    (Polynomial.constantCoeff (R := K)) hj d' hjd hd'0 c h' p hscaled
  have hc0 : (Polynomial.constantCoeff (R := K)).comp c = Rat.castHom K := by
    apply RingHom.ext
    intro q
    simp [c]
  rw [hc0] at hspecial
  change MvPolynomial.eval₂Hom (Rat.castHom K)
    (fun i => (h' i).coeff 0 / d'.coeff 0) p = 0 at hspecial
  simpa only [hh',hd'] using hspecial

end MMN.RandomizedQuartic
