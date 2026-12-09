/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.WeightedPolynomialOrder
import MMN.DeterminantNumerator
import Mathlib.Algebra.Polynomial.Div

/-! # Leading coefficients under cut scaling

Keep the edge indeterminates as coefficients of a polynomial in the cut
parameter. Logarithmic differentiation therefore preserves each weight slice.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {E : Type*}

noncomputable def weightSlice (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ) :
    MvPolynomial E ℤ := (weightLift w p).coeff n

theorem weightSlice_coeff (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ)
    (a : E →₀ ℕ) :
    (weightSlice w n p).coeff a = if exponentWeight w a = n then p.coeff a else 0 :=
  weightLift_coeff_coeff w p n a

theorem weightSlice_logDerivative (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ) (e : E) :
    weightSlice w n (logPolynomialDerivative e p) =
      logPolynomialDerivative e (weightSlice w n p) := by
  classical
  ext a
  simp only [weightSlice_coeff, logPolynomialDerivative_coeff]
  split <;> simp_all

theorem weightSlice_ne_zero_iff (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ) :
    weightSlice w n p ≠ 0 ↔ ∃ a : E →₀ ℕ, p.coeff a ≠ 0 ∧ exponentWeight w a = n := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha⟩ := MvPolynomial.exists_coeff_ne_zero h
    rw [weightSlice_coeff] at ha
    by_cases he : exponentWeight w a = n
    · exact ⟨a, by simpa [he] using ha, he⟩
    · simp [he] at ha
  · rintro ⟨a,ha,he⟩ hz
    have h := weightSlice_coeff w n p a
    rw [hz, MvPolynomial.coeff_zero, if_pos he] at h
    exact ha h.symm

theorem weightLift_dvd_of_support_lower (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ)
    (h : ∀ a : E →₀ ℕ, p.coeff a ≠ 0 → n ≤ exponentWeight w a) :
    Polynomial.X ^ n ∣ weightLift w p := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro m hm
  by_contra hn
  obtain ⟨a,ha,he⟩ := (weightSlice_ne_zero_iff w m p).mp hn
  exact (not_le_of_gt hm) (he ▸ h a ha)

theorem weightLift_dvd_of_order (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ)
    (h : p = 0 ∨ n ≤ polynomialWeightOrder w p) : Polynomial.X ^ n ∣ weightLift w p := by
  rcases h with rfl | h
  · simp
  · exact Polynomial.X_pow_dvd_iff.mpr fun m hm =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm h)

theorem weightLift_logDerivative_dvd (w : E → ℕ) (n : ℕ) (p : MvPolynomial E ℤ)
    (e : E) (h : Polynomial.X ^ n ∣ weightLift w p) :
    Polynomial.X ^ n ∣ weightLift w (logPolynomialDerivative e p) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro m hm
  change weightSlice w m (logPolynomialDerivative e p) = 0
  rw [weightSlice_logDerivative]
  have hz : weightSlice w m p = 0 := Polynomial.X_pow_dvd_iff.mp h m hm
  simp [hz, logPolynomialDerivative]

section Domain
variable {R : Type*} [CommRing R] [IsDomain R]

/-- A factor by a power of X is detected by vanishing lower coefficients. -/
theorem pow_X_dvd_iff_order (p : Polynomial R) (n : ℕ) :
    Polynomial.X ^ n ∣ p ↔ p = 0 ∨ n ≤ p.natTrailingDegree := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact Or.inl hp
    · exact Or.inr (Polynomial.le_natTrailingDegree hp (Polynomial.X_pow_dvd_iff.mp h))
  · rintro (rfl | h)
    · simp
    · exact Polynomial.X_pow_dvd_iff.mpr fun m hm =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hm h)

/-- The square of a bordered numerator is a product of two principal
Tutte determinants. Divisibility of the latter forces the numerator to
have the same lower order, without a Pfaffian expansion. -/
theorem pow_X_dvd_of_square_product (D F H : Polynomial R) (n : ℕ)
    (hD : Polynomial.X ^ n ∣ D) (hF : Polynomial.X ^ n ∣ F)
    (h : H ^ 2 = D * F) : Polynomial.X ^ n ∣ H := by
  by_cases hH : H = 0
  · simp [hH]
  have hprod : D * F ≠ 0 := h ▸ pow_ne_zero 2 hH
  have hD0 : D ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hF0 : F ≠ 0 := (mul_ne_zero_iff.mp hprod).2
  have hDo := ((pow_X_dvd_iff_order D n).mp hD).resolve_left hD0
  have hFo := ((pow_X_dvd_iff_order F n).mp hF).resolve_left hF0
  have he := congrArg Polynomial.natTrailingDegree h
  rw [pow_two, Polynomial.natTrailingDegree_mul hH hH,
    Polynomial.natTrailingDegree_mul hD0 hF0] at he
  exact (pow_X_dvd_iff_order H n).mpr (Or.inr (by omega))

theorem factor_leading_coeff {p q : Polynomial R} {n : ℕ}
    (h : p = Polynomial.X ^ n * q) : p.coeff n = q.coeff 0 := by
  rw [h, Polynomial.coeff_X_pow_mul', if_pos (le_refl n), Nat.sub_self]

theorem factor_order {p q : Polynomial R} {n : ℕ}
    (h : p = Polynomial.X ^ n * q) (hp : p ≠ 0) :
    p.natTrailingDegree = n + q.natTrailingDegree := by
  have hq : q ≠ 0 := fun hz => hp (by simp [h,hz])
  rw [h, Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq,
    Polynomial.natTrailingDegree_X_pow]

theorem factor_leading_ne_zero {p q : Polynomial R} {n : ℕ}
    (h : p = Polynomial.X ^ n * q) (hp : p ≠ 0) (ho : p.natTrailingDegree = n) :
    q.coeff 0 ≠ 0 := by
  rw [← factor_leading_coeff h, ← ho]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp

end Domain
end MMN.RandomizedQuartic
