/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticValuation
import MMN.RandomizedQuarticIsolation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

/-! # Weighted degrees and integer polynomial evaluation
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {E : Type*} [Fintype E]

/-- Weight of one exponent vector, with arbitrary nonnegative integer weights. -/
def monomialWeight (w : E → ℕ) (α : E →₀ ℕ) : ℕ := ∑ e, w e * α e

theorem weightedExponentScore_monomial {q : ℕ} (w : E → Fin q) (α : E →₀ ℕ) :
    weightedExponentScore (fun (β : E →₀ ℕ) e => β e) w α =
      (monomialWeight (fun e => (w e).val + 1) α : ℤ) := by
  simp [weightedExponentScore, monomialWeight]

/-- Apply isolation directly to the exponent support of a nonzero polynomial. -/
theorem polynomial_isolation_bad_count [DecidableEq E] (P : MvPolynomial E ℤ)
    (q s : ℕ) (hP : P ≠ 0) (hbound : ∀ α ∈ P.support, ∀ e, α e ≤ s) :
    (uniqueMinimumFailures P.support (fun α e => α e) q).card * q ≤
      Fintype.card (E → Fin q) * (Fintype.card E * s) :=
  generalized_isolation_bad_count P.support (fun α e => α e) q s
    (MvPolynomial.support_nonempty.mpr hP)
    (by
      intro α _ β _ hab
      exact Finsupp.ext (congrFun hab)) hbound

/-- Coefficient after collecting exactly the monomials of weight m. -/
noncomputable def leadingBlock (P : MvPolynomial E ℤ) (w : E → ℕ)
    (y : E → ℤ) (m : ℕ) : ℤ := by
  classical
  exact ∑ α ∈ P.support, if monomialWeight w α = m then
    P.coeff α * ∏ e, y e ^ α e else 0

/-- Explicit polynomial representing the minimum-weight slice. -/
noncomputable def leadingPolynomial (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ) :
    MvPolynomial E ℤ := by
  classical
  exact ∑ α ∈ P.support.filter (fun α => monomialWeight w α = m),
    MvPolynomial.monomial α (P.coeff α)

theorem leadingPolynomial_coeff (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ)
    (α : E →₀ ℕ) :
    (leadingPolynomial P w m).coeff α = if monomialWeight w α = m then P.coeff α else 0 := by
  classical
  unfold leadingPolynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases h : α ∈ P.support
  · simp [h]
  · simp [h, MvPolynomial.notMem_support_iff.mp h]

theorem leadingPolynomial_support (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ) :
    (leadingPolynomial P w m).support = P.support.filter (fun α => monomialWeight w α = m) := by
  classical
  ext α
  rw [Finset.mem_filter, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
    leadingPolynomial_coeff]
  by_cases h : monomialWeight w α = m <;> simp [h]

theorem leadingPolynomial_ne_zero (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ)
    (α : E →₀ ℕ) (hα : α ∈ P.support) (hw : monomialWeight w α = m) :
    leadingPolynomial P w m ≠ 0 := by
  intro hz
  have hc := MvPolynomial.mem_support_iff.mp hα
  have h := leadingPolynomial_coeff P w m α
  rw [hz, MvPolynomial.coeff_zero, if_pos hw] at h
  exact hc h.symm

theorem leadingPolynomial_degree (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ) :
    (leadingPolynomial P w m).totalDegree ≤ P.totalDegree := by
  classical
  apply MvPolynomial.totalDegree_le_of_support_subset
  rw [leadingPolynomial_support]
  exact Finset.filter_subset _ _

theorem leadingPolynomial_eval (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ)
    (y : E → ℤ) : MvPolynomial.eval y (leadingPolynomial P w m) = leadingBlock P w y m := by
  classical
  rw [MvPolynomial.eval_eq', leadingPolynomial_support]
  unfold leadingBlock
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α _
  by_cases h : monomialWeight w α = m <;> simp [h, leadingPolynomial_coeff]

theorem eval_weighted (P : MvPolynomial E ℤ) (w : E → ℕ)
    (y : E → ℤ) (B : ℤ) :
    MvPolynomial.eval (fun e => y e * B ^ w e) P =
      ∑ α ∈ P.support, (P.coeff α * ∏ e, y e ^ α e) * B ^ monomialWeight w α := by
  classical
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro α _
  simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    monomialWeight, mul_assoc]

/-- The coefficient at the lowest admissible weight is precisely the low
block of integer evaluation. No uniqueness of the leading monomial needed. -/
theorem eval_weighted_block (P : MvPolynomial E ℤ) (w : E → ℕ)
    (y : E → ℤ) (B : ℤ) (m : ℕ)
    (hmin : ∀ α ∈ P.support, m ≤ monomialWeight w α) :
    ∃ z : ℤ, MvPolynomial.eval (fun e => y e * B ^ w e) P =
      B ^ m * (leadingBlock P w y m + B*z) := by
  classical
  let c : (E →₀ ℕ) → ℤ := fun α => P.coeff α * ∏ e, y e ^ α e
  let z : ℤ := ∑ α ∈ P.support, if monomialWeight w α = m then 0 else
    c α * B ^ (monomialWeight w α - m - 1)
  refine ⟨z, ?_⟩
  rw [eval_weighted]
  unfold leadingBlock
  change (∑ α ∈ P.support, c α * B ^ monomialWeight w α) =
    B ^ m * ((∑ α ∈ P.support, if monomialWeight w α = m then c α else 0) + B*z)
  dsimp only [z]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro α ha
  by_cases he : monomialWeight w α = m
  · simp [he, mul_comm]
  · have hw := hmin α ha
    have hpow : monomialWeight w α = m + 1 + (monomialWeight w α-m-1) := by omega
    simp only [if_neg he, mul_zero, zero_add]
    conv_lhs => rw [hpow, pow_add, pow_add, pow_one]
    ring

/-- A genuinely evaluated nonzero low block determines the exact weight
interval, with the same 2-adic valuation used in the reference algorithm. -/
theorem eval_weighted_valuation (P : MvPolynomial E ℤ) (w : E → ℕ)
    (y : E → ℤ) (j m : ℕ)
    (hmin : ∀ α ∈ P.support, m ≤ monomialWeight w α)
    (hcoeff : ¬ (2:ℤ)^j ∣ leadingBlock P w y m) :
    j*m ≤ padicValInt 2 (MvPolynomial.eval (fun e => y e * ((2:ℤ)^j)^w e) P) ∧
      padicValInt 2 (MvPolynomial.eval (fun e => y e * ((2:ℤ)^j)^w e) P) < j*(m+1) := by
  obtain ⟨z,hz⟩ := eval_weighted_block P w y ((2:ℤ)^j) m hmin
  rw [hz, ← pow_mul]
  exact block_valuation_bounds j m (leadingBlock P w y m) z hcoeff

/-- The interval is enough to recover the weight by integer division. -/
theorem weight_from_valuation_interval (j m v : ℕ) (hj : 0 < j)
    (hl : j*m ≤ v) (hu : v < j*(m+1)) : v/j = m := by
  have h₁ : m ≤ v/j := (Nat.le_div_iff_mul_le hj).2 (by simpa [Nat.mul_comm] using hl)
  have h₂ : v/j < m+1 := (Nat.div_lt_iff_lt_mul hj).2 (by simpa [Nat.mul_comm] using hu)
  omega

end MMN.RandomizedQuartic
