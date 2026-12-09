/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterminantNumerator
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! # Coefficient bounds for integer determinant numerators

The coefficient mass bounds evaluation at a bounded integer vector. The
bounds below use the determinant expansion only in proofs, not in the
algorithm used for evaluating its numerator.
-/
namespace MMN.RandomizedQuartic

open scoped BigOperators Matrix
open Matrix

variable {E : Type*}

/-- Sum of absolute values of the coefficients. -/
noncomputable def coefficientMass (p : MvPolynomial E ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

theorem coefficientMass_monomial (a : E →₀ ℕ) (c : ℤ) :
    coefficientMass (MvPolynomial.monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [coefficientMass, MvPolynomial.support_monomial, hc,
    MvPolynomial.coeff_monomial]

@[simp] theorem coefficientMass_C (c : ℤ) :
    coefficientMass (MvPolynomial.C c : MvPolynomial E ℤ) = c.natAbs := by
  rw [MvPolynomial.C_apply, coefficientMass_monomial]

@[simp] theorem coefficientMass_zero : coefficientMass (0 : MvPolynomial E ℤ) = 0 := by
  simp [coefficientMass]

@[simp] theorem coefficientMass_one : coefficientMass (1 : MvPolynomial E ℤ) = 1 := by
  simpa only [map_one, Int.natAbs_one] using (coefficientMass_C (E := E) 1)

@[simp] theorem coefficientMass_X (e : E) :
    coefficientMass (MvPolynomial.X e : MvPolynomial E ℤ) = 1 := by
  change coefficientMass (MvPolynomial.monomial (Finsupp.single e 1) 1) = 1
  simp [coefficientMass_monomial]

/-- Restricting the coefficient sum to any finite index set cannot increase it. -/
theorem coefficientMass_restrict (p : MvPolynomial E ℤ) (s : Finset (E →₀ ℕ)) :
    (∑ a ∈ s, (p.coeff a).natAbs) ≤ coefficientMass p := by
  classical
  have h : (∑ a ∈ s ∩ p.support, (p.coeff a).natAbs) =
      ∑ a ∈ s, (p.coeff a).natAbs := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro a ha hn
    have hnot : a ∉ p.support := fun hmem => hn (Finset.mem_inter.mpr ⟨ha,hmem⟩)
    simp [MvPolynomial.notMem_support_iff.mp hnot]
  rw [← h]
  unfold coefficientMass
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)

theorem coefficientMass_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial E ℤ) :
    coefficientMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientMass (f i) := by
  classical
  let t := (∑ i ∈ s, f i).support
  change (∑ a ∈ t, ((∑ i ∈ s, f i).coeff a).natAbs) ≤ _
  calc
    _ = ∑ a ∈ t, (∑ i ∈ s, (f i).coeff a).natAbs := by
      simp only [MvPolynomial.coeff_sum]
    _ ≤ ∑ a ∈ t, ∑ i ∈ s, ((f i).coeff a).natAbs :=
      Finset.sum_le_sum fun a _ => Int.natAbs_sum_le s (fun i => (f i).coeff a)
    _ = ∑ i ∈ s, ∑ a ∈ t, ((f i).coeff a).natAbs := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => coefficientMass_restrict (f i) t

theorem coefficientMass_add_le (p q : MvPolynomial E ℤ) :
    coefficientMass (p+q) ≤ coefficientMass p + coefficientMass q := by
  classical
  let f : Bool → MvPolynomial E ℤ := fun b => if b then p else q
  have h := coefficientMass_sum_le Finset.univ f
  simpa [f, Fintype.sum_bool, add_comm] using h

private theorem support_neg_eq (p : MvPolynomial E ℤ) : (-p).support = p.support := by
  classical
  ext a
  simp [MvPolynomial.mem_support_iff]

theorem coefficientMass_neg (p : MvPolynomial E ℤ) :
    coefficientMass (-p) = coefficientMass p := by
  unfold coefficientMass
  rw [support_neg_eq]
  simp

theorem integerPolynomial_degree_neg (p : MvPolynomial E ℤ) :
    (-p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [support_neg_eq]

theorem coefficientMass_sub_le (p q : MvPolynomial E ℤ) :
    coefficientMass (p-q) ≤ coefficientMass p + coefficientMass q := by
  rw [sub_eq_add_neg]
  exact (coefficientMass_add_le p (-q)).trans_eq (by rw [coefficientMass_neg])

theorem coefficientMass_mul_le (p q : MvPolynomial E ℤ) :
    coefficientMass (p*q) ≤ coefficientMass p * coefficientMass q := by
  classical
  let f (a b : E →₀ ℕ) := MvPolynomial.monomial (a+b) (p.coeff a * q.coeff b)
  have he : p*q = ∑ a ∈ p.support, ∑ b ∈ q.support, f a b := by
    calc
      p*q = (∑ a ∈ p.support, MvPolynomial.monomial a (p.coeff a)) *
          (∑ b ∈ q.support, MvPolynomial.monomial b (q.coeff b)) := by
        rw [MvPolynomial.support_sum_monomial_coeff, MvPolynomial.support_sum_monomial_coeff]
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, f]
  rw [he]
  calc
    _ ≤ ∑ a ∈ p.support, coefficientMass (∑ b ∈ q.support, f a b) :=
      coefficientMass_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, coefficientMass (f a b) :=
      Finset.sum_le_sum fun a _ => coefficientMass_sum_le _ _
    _ = _ := by
      simp only [f, coefficientMass_monomial, Int.natAbs_mul]
      simp only [coefficientMass, Finset.sum_mul_sum]

theorem coefficientMass_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial E ℤ) :
    coefficientMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coefficientMass_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem logDerivative_support_subset (e : E) (p : MvPolynomial E ℤ) :
    (logPolynomialDerivative e p).support ⊆ p.support := by
  intro a ha
  rw [MvPolynomial.mem_support_iff, logPolynomialDerivative_coeff] at ha
  exact MvPolynomial.mem_support_iff.mpr (fun h => ha (by rw [h,mul_zero]))

theorem logDerivative_degree_le (e : E) (p : MvPolynomial E ℤ) :
    (logPolynomialDerivative e p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_le_of_support_subset (logDerivative_support_subset e p)

private theorem exponent_le_totalDegree (p : MvPolynomial E ℤ) (a : E →₀ ℕ)
    (ha : a ∈ p.support) (e : E) : a e ≤ p.totalDegree := by
  classical
  by_cases he : e ∈ a.support
  · exact (Finset.single_le_sum (f := fun i => a i) (fun _ _ => Nat.zero_le _) he).trans
      (MvPolynomial.le_totalDegree ha)
  · simp [Finsupp.notMem_support_iff.mp he]

theorem coefficientMass_logDerivative (e : E) (p : MvPolynomial E ℤ) :
    coefficientMass (logPolynomialDerivative e p) ≤ p.totalDegree * coefficientMass p := by
  classical
  unfold coefficientMass
  calc
    _ = ∑ a ∈ (logPolynomialDerivative e p).support, a e * (p.coeff a).natAbs := by
      simp [logPolynomialDerivative_coeff, Int.natAbs_mul]
    _ ≤ ∑ a ∈ (logPolynomialDerivative e p).support, p.totalDegree * (p.coeff a).natAbs :=
      Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
        (exponent_le_totalDegree p a (logDerivative_support_subset e p ha) e)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (coefficientMass_restrict p _)

section Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem sign_mass (p : Equiv.Perm I) :
    coefficientMass (((Equiv.Perm.sign p : ℤ) : MvPolynomial E ℤ)) = 1 := by
  rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial E ℤ), coefficientMass_C]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;> simp [h]

/-- Entrywise mass bounds give a factorial determinant bound. -/
theorem coefficientMass_det (A : Matrix I I (MvPolynomial E ℤ)) (C : ℕ)
    (hA : ∀ i j, coefficientMass (A i j) ≤ C) :
    coefficientMass A.det ≤ (Fintype.card I).factorial * C^(Fintype.card I) := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ p : Equiv.Perm I, coefficientMass (((Equiv.Perm.sign p : ℤ) : MvPolynomial E ℤ) *
        ∏ i, A (p i) i) := coefficientMass_sum_le _ _
    _ ≤ ∑ _p : Equiv.Perm I, C^(Fintype.card I) := by
      apply Finset.sum_le_sum
      intro p _
      refine (coefficientMass_mul_le _ _).trans ?_
      rw [sign_mass, one_mul]
      refine (coefficientMass_prod_le _ _).trans ?_
      exact (Finset.prod_le_prod' fun i _ => hA (p i) i).trans_eq (by simp)
    _ = _ := by simp [Fintype.card_perm, Nat.mul_comm]

private theorem sign_degree (p : Equiv.Perm I) :
    (((Equiv.Perm.sign p : ℤ) : MvPolynomial E ℤ)).totalDegree = 0 := by
  rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial E ℤ), MvPolynomial.totalDegree_C]

theorem totalDegree_det_le (A : Matrix I I (MvPolynomial E ℤ)) (d : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card I * d := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro p _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [sign_degree, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => hA (p i) i).trans_eq (by simp [Nat.mul_comm])

end Matrix

section Numerator
variable {I W P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

/-- Both bounds for the numerator of one quotient derivative. -/
theorem quotientNumerator_bounds (d h : MvPolynomial E ℤ) (e : E) (a b A B : ℕ)
    (hd : d.totalDegree ≤ a) (hh : h.totalDegree ≤ b)
    (hmD : coefficientMass d ≤ A) (hmH : coefficientMass h ≤ B) :
    (d*logPolynomialDerivative e h - h*logPolynomialDerivative e d).totalDegree ≤ a+b ∧
    coefficientMass (d*logPolynomialDerivative e h - h*logPolynomialDerivative e d) ≤
      (a+b)*A*B := by
  constructor
  · have h₁ := (MvPolynomial.totalDegree_mul d (logPolynomialDerivative e h)).trans
      (Nat.add_le_add hd ((logDerivative_degree_le e h).trans hh))
    have h₂ := (MvPolynomial.totalDegree_mul h (logPolynomialDerivative e d)).trans
      (Nat.add_le_add hh ((logDerivative_degree_le e d).trans hd))
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le h₁ ?_)
    simpa [integerPolynomial_degree_neg, Nat.add_comm] using h₂
  · refine (coefficientMass_sub_le _ _).trans ?_
    have h₁ := (coefficientMass_mul_le d (logPolynomialDerivative e h)).trans
      (Nat.mul_le_mul hmD ((coefficientMass_logDerivative e h).trans
        (Nat.mul_le_mul hh hmH)))
    have h₂ := (coefficientMass_mul_le h (logPolynomialDerivative e d)).trans
      (Nat.mul_le_mul hmH ((coefficientMass_logDerivative e d).trans
        (Nat.mul_le_mul hd hmD)))
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

end Numerator

section Evaluation
private theorem natAbs_prod_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Int.natAbs_mul, ih]

/-- Evaluation on a box of radius S is bounded by mass times S to the degree. -/
theorem eval_natAbs_le_mass_degree (p : MvPolynomial E ℤ) (y : E → ℤ) (S d : ℕ)
    (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S) (hd : p.totalDegree ≤ d) :
    (MvPolynomial.eval y p).natAbs ≤ coefficientMass p * S^d := by
  classical
  rw [MvPolynomial.eval_eq]
  calc
    _ ≤ ∑ a ∈ p.support, (p.coeff a * ∏ e ∈ a.support, y e ^ a e).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ a ∈ p.support, (p.coeff a).natAbs * S^d := by
      apply Finset.sum_le_sum
      intro a ha
      rw [Int.natAbs_mul, natAbs_prod_eq]
      apply Nat.mul_le_mul_left
      simp only [Int.natAbs_pow]
      calc
        _ ≤ ∏ e ∈ a.support, S^a e := Finset.prod_le_prod' fun e _ => Nat.pow_le_pow_left (hy e) _
        _ = S^(a.sum fun _ n => n) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ S^d := Nat.pow_le_pow_right hS ((MvPolynomial.le_totalDegree ha).trans hd)
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- A nonzero integer of absolute value below `2^j` has nonzero residue
modulo `2^j`. -/
theorem block_not_dvd_of_natAbs_lt (a : ℤ) (j : ℕ) (ha : a ≠ 0)
    (h : a.natAbs < 2^j) : ¬ (2:ℤ)^j ∣ a := by
  rintro ⟨q,hq⟩
  have hq0 : q ≠ 0 := by intro hz; apply ha; simp [hq,hz]
  have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
  have he : a.natAbs = 2^j * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_pow]; norm_num
  rw [he] at h
  exact (not_lt_of_ge (by simpa using Nat.mul_le_mul_left (2^j) hq1)) h

/-- A bounded, nonzero polynomial evaluation is a valid leading coefficient
for the signed-integer block decoder. -/
theorem eval_block_not_dvd (p : MvPolynomial E ℤ) (y : E → ℤ) (S d C j : ℕ)
    (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S) (hd : p.totalDegree ≤ d)
    (hC : coefficientMass p ≤ C) (hbase : C*S^d < 2^j)
    (hn : MvPolynomial.eval y p ≠ 0) : ¬ (2:ℤ)^j ∣ MvPolynomial.eval y p :=
  block_not_dvd_of_natAbs_lt _ _ hn ((eval_natAbs_le_mass_degree p y S d hS hy hd).trans_lt
    ((Nat.mul_le_mul_right _ hC).trans_lt hbase))

end Evaluation
end MMN.RandomizedQuartic
