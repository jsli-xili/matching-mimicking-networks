/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Tactic

/-! # Weighted orders of integer polynomials

The substitution `x_e ↦ x_e t^(w_e)` retains the original variables as
coefficients. Its trailing degree is the minimum weight of a monomial, and
is additive on products of nonzero polynomials.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators Classical

variable {E : Type*}

def exponentWeight (w : E → ℕ) (a : E →₀ ℕ) : ℕ :=
  a.sum fun e n => w e * n

noncomputable def weightLift (w : E → ℕ) :
    MvPolynomial E ℤ →+* Polynomial (MvPolynomial E ℤ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun e => Polynomial.C (MvPolynomial.X e) * Polynomial.X ^ w e)

theorem weightLift_monomial (w : E → ℕ) (a : E →₀ ℕ) (c : ℤ) :
    weightLift w (MvPolynomial.monomial a c) =
      Polynomial.C (MvPolynomial.monomial a c) * Polynomial.X ^ exponentWeight w a := by
  classical
  unfold weightLift
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  simp only [RingHom.comp_apply, mul_pow, ← map_pow, Finset.prod_mul_distrib,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, ← map_prod,
    MvPolynomial.prod_X_pow_eq_monomial]
  rw [← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
  rfl

theorem weightLift_coeff_coeff (w : E → ℕ) (p : MvPolynomial E ℤ) (n : ℕ)
    (a : E →₀ ℕ) :
    ((weightLift w p).coeff n).coeff a = if exponentWeight w a = n then p.coeff a else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [weightLift_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : b = a <;> by_cases hn : exponentWeight w b = n <;>
      simp_all [MvPolynomial.coeff_monomial, eq_comm]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq,
      MvPolynomial.coeff_add]
    split <;> simp

theorem weightLift_ne_zero (w : E → ℕ) (p : MvPolynomial E ℤ) (hp : p ≠ 0) :
    weightLift w p ≠ 0 := by
  obtain ⟨a,ha⟩ := MvPolynomial.exists_coeff_ne_zero hp
  intro hz
  have h := weightLift_coeff_coeff w p (exponentWeight w a) a
  simp [hz] at h
  exact ha h.symm

/-- Defined through an exact polynomial substitution, with no optimization oracle. -/
noncomputable def polynomialWeightOrder (w : E → ℕ) (p : MvPolynomial E ℤ) : ℕ :=
  (weightLift w p).natTrailingDegree

theorem polynomialWeightOrder_spec (w : E → ℕ) (p : MvPolynomial E ℤ) (hp : p ≠ 0) :
    (∃ a : E →₀ ℕ, p.coeff a ≠ 0 ∧ exponentWeight w a = polynomialWeightOrder w p) ∧
    (∀ a : E →₀ ℕ, p.coeff a ≠ 0 → polynomialWeightOrder w p ≤ exponentWeight w a) := by
  have hn := weightLift_ne_zero w p hp
  constructor
  · obtain ⟨a,ha⟩ := MvPolynomial.exists_coeff_ne_zero
      (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
    rw [weightLift_coeff_coeff] at ha
    change (if exponentWeight w a = polynomialWeightOrder w p then p.coeff a else 0) ≠ 0 at ha
    by_cases h : exponentWeight w a = polynomialWeightOrder w p
    · exact ⟨a, by simpa [h] using ha, h⟩
    · exact False.elim (ha (if_neg h))
  · intro a ha
    apply Polynomial.natTrailingDegree_le_of_ne_zero
    intro hz
    have h := weightLift_coeff_coeff w p (exponentWeight w a) a
    simp [hz] at h
    exact ha h.symm

theorem polynomialWeightOrder_mul (w : E → ℕ) (p q : MvPolynomial E ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    polynomialWeightOrder w (p*q) = polynomialWeightOrder w p + polynomialWeightOrder w q := by
  unfold polynomialWeightOrder
  rw [map_mul, Polynomial.natTrailingDegree_mul (weightLift_ne_zero w p hp)
    (weightLift_ne_zero w q hq)]

theorem polynomialWeightOrder_pow (w : E → ℕ) (p : MvPolynomial E ℤ) (hp : p ≠ 0) (n : ℕ) :
    polynomialWeightOrder w (p^n) = n * polynomialWeightOrder w p := by
  induction n with
  | zero => simp [polynomialWeightOrder]
  | succ n ih =>
    rw [pow_succ, polynomialWeightOrder_mul w _ _ (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

/-- The cleared identity gives the signed correction directly in terms of
polynomial weight orders. -/
theorem polynomialWeightOrder_correction (w : E → ℕ) (D Q P : MvPolynomial E ℤ)
    (hD : D ≠ 0) (hQ : Q ≠ 0) (hP : P ≠ 0) (r s : ℕ)
    (h : D^(2*r)*Q = D^s*P) :
    (polynomialWeightOrder w Q : ℤ) = (polynomialWeightOrder w P : ℤ) +
      ((s : ℤ) - 2*r) * polynomialWeightOrder w D := by
  have he := congrArg (polynomialWeightOrder w) h
  rw [polynomialWeightOrder_mul w _ _ (pow_ne_zero _ hD) hQ,
    polynomialWeightOrder_mul w _ _ (pow_ne_zero _ hD) hP,
    polynomialWeightOrder_pow w D hD, polynomialWeightOrder_pow w D hD] at he
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  push_cast at hz
  ring_nf at hz ⊢
  linarith

end MMN.RandomizedQuartic
