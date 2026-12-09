/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-! # Prime-local subrings of a fraction field

The intersection of the prime-local subrings of a UFD is its image
in the fraction field.
-/

namespace MMN.RandomizedQuartic

variable {A F : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F]

theorem avoid_prime_nonzero {p b : A} (hb : ¬p ∣ b) :
    algebraMap A F b ≠ 0 := by
  intro h
  have hz : b = 0 := (IsFractionRing.injective A F) (by simpa using h)
  exact hb (hz.symm ▸ dvd_zero p)

/-- The subring of fractions representable with denominator not divisible by p. -/
noncomputable def primeLocal (p : A) (hp : Prime p) : Subring F where
  carrier := {x | ∃ a b : A, (¬p ∣ b) ∧ x = algebraMap A F a / algebraMap A F b}
  zero_mem' := ⟨0,1,fun h => hp.not_isUnit (isUnit_of_dvd_one h),by simp⟩
  one_mem' := ⟨1,1,fun h => hp.not_isUnit (isUnit_of_dvd_one h),by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*d+c*b,b*d,fun h => (hp.dvd_mul.mp h).elim hb hd,?_⟩
    have hb' : algebraMap A F b ≠ 0 := avoid_prime_nonzero hb
    have hd' : algebraMap A F d ≠ 0 := avoid_prime_nonzero hd
    simp only [map_add,map_mul]
    field_simp [hb',hd']
  mul_mem' := by
    rintro x y ⟨a,b,hb,rfl⟩ ⟨c,d,hd,rfl⟩
    refine ⟨a*c,b*d,fun h => (hp.dvd_mul.mp h).elim hb hd,?_⟩
    simp [map_mul,div_mul_div_comm]
  neg_mem' := by
    rintro x ⟨a,b,hb,rfl⟩
    exact ⟨-a,b,hb,by rw [map_neg, neg_div]⟩

theorem primeLocal_map (p : A) (hp : Prime p) (a : A) :
    algebraMap A F a ∈ primeLocal p hp :=
  ⟨a,1,fun h => hp.not_isUnit (isUnit_of_dvd_one h),by simp⟩

section UFD
variable [UniqueFactorizationMonoid A]

/-- Cancel a common prime power in a fraction. The surviving denominator is
 explicitly prime-free, even when the numerator contains a higher power. -/
theorem fraction_mem_of_power_order (p : A) (hp : Prime p)
    (a b u v : A) (m n : ℕ) (ha : a = p^m*u) (hb : b = p^n*v)
    (hv : ¬p ∣ v) (hle : n ≤ m) :
    algebraMap A F a / algebraMap A F b ∈ primeLocal p hp := by
  refine ⟨p^(m-n)*u,v,hv,?_⟩
  have hp' : algebraMap A F p ≠ 0 := fun h => hp.ne_zero
    ((IsFractionRing.injective A F) (by simpa using h))
  have hv' : algebraMap A F v ≠ 0 := avoid_prime_nonzero hv
  have he : m = (m-n)+n := by omega
  rw [ha,hb]
  simp only [map_mul,map_pow]
  conv_lhs => rw [he,pow_add]
  field_simp [hp',hv']

/-- Every nonzero element or its inverse lies in the prime-local subring. -/
theorem primeLocal_mem_or_inv (p : A) (hp : Prime p) (z : F) (hz : z ≠ 0) :
    z ∈ primeLocal p hp ∨ z⁻¹ ∈ primeLocal p hp := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective A z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hab
    exact hz hab.symm
  obtain ⟨m,u,hu,ha⟩ := WfDvdMonoid.max_power_factor ha0 hp.irreducible
  obtain ⟨n,v,hv,hb'⟩ := WfDvdMonoid.max_power_factor hb0 hp.irreducible
  rcases le_total n m with h | h
  · exact Or.inl (hab ▸ fraction_mem_of_power_order p hp a b u v m n ha hb' hv h)
  · right
    rw [← hab,inv_div]
    exact fraction_mem_of_power_order p hp b a v u n m hb' ha hu h

theorem primeLocal_compare (p : A) (hp : Prime p) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a/b ∈ primeLocal p hp ∨ b/a ∈ primeLocal p hp := by
  simpa only [inv_div] using primeLocal_mem_or_inv p hp (a/b) (div_ne_zero ha hb)

/-- The intersection of all prime-local subrings of a UFD is the image of
the UFD itself. Cross multiplication and prime multiplicities, including
constant primes, establish this integrality criterion. -/
theorem integral_of_all_primeLocal (z : F)
    (hz : ∀ (p : A) (hp : Prime p), z ∈ primeLocal p hp) :
    ∃ a : A, algebraMap A F a = z := by
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective A z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap A F b ≠ 0 := fun h => hb0
    ((IsFractionRing.injective A F) (by simpa using h))
  classical
  have hdvd : b ∣ a := (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hb0).mpr (by
    intro p hp
    obtain ⟨c,d,hd,hcd⟩ := hz p hp
    have hd' : algebraMap A F d ≠ 0 := avoid_prime_nonzero hd
    have hcross : a*d = c*b := (IsFractionRing.injective A F) (by
      simp only [map_mul]
      exact (div_eq_div_iff hb' hd').mp (hab.trans hcd))
    have h := congrArg (emultiplicity p) hcross
    rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_eq_zero.mpr hd,add_zero] at h
    rw [h]
    exact le_add_of_nonneg_left zero_le)
  obtain ⟨c,hc⟩ := hdvd
  refine ⟨c,?_⟩
  rw [← hab,hc,map_mul]
  field_simp [hb']

end UFD
end MMN.RandomizedQuartic
