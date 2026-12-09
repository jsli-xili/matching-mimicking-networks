/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.PolynomialCoefficientBounds
import MMN.WeightedPolynomialOrder
import MMN.NumeratorEvaluation
import MMN.RandomizedQuarticPolynomial
import Mathlib.Data.Nat.Log

/-! # The integer evaluation threshold

The mass bound controls the low block after substitution. A nonzero
lowest-weight slice then determines the exact weighted order.
-/
namespace MMN.RandomizedQuartic

open scoped BigOperators Matrix
open Matrix
variable {E : Type*} [Fintype E]

/-- The finite-support and whole-variable definitions agree. -/
theorem exponentWeight_eq_monomialWeight (w : E → ℕ) (a : E →₀ ℕ) :
    exponentWeight w a = monomialWeight w a := by
  classical
  unfold exponentWeight Finsupp.sum monomialWeight
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  simp [Finsupp.notMem_support_iff.mp he]

theorem leadingPolynomial_mass_le (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ) :
    coefficientMass (leadingPolynomial P w m) ≤ coefficientMass P := by
  classical
  unfold coefficientMass
  rw [leadingPolynomial_support]
  calc
    _ = ∑ a ∈ P.support.filter (fun a => monomialWeight w a = m), (P.coeff a).natAbs := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [leadingPolynomial_coeff, if_pos (Finset.mem_filter.mp ha).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _)

/-- One more than the binary logarithm of the coefficient bound. -/
def evaluationBlockWidth (C S d : ℕ) : ℕ := Nat.log2 (C*S^d)+1

theorem evaluationBlockWidth_pos (C S d : ℕ) : 0 < evaluationBlockWidth C S d := by
  simp [evaluationBlockWidth]

theorem evaluationBlockWidth_bound (C S d : ℕ) : C*S^d < 2^evaluationBlockWidth C S d := by
  unfold evaluationBlockWidth
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) _

/-- The low block is nondivisible under the actual coefficient and box bounds. -/
theorem leadingBlock_not_dvd (P : MvPolynomial E ℤ) (w : E → ℕ) (m : ℕ)
    (y : E → ℤ) (C S d : ℕ) (hC : coefficientMass P ≤ C)
    (hd : P.totalDegree ≤ d) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hn : leadingBlock P w y m ≠ 0) :
    ¬ (2:ℤ)^evaluationBlockWidth C S d ∣ leadingBlock P w y m := by
  rw [← leadingPolynomial_eval] at hn ⊢
  exact eval_block_not_dvd _ y S d C _ hS hy
    ((leadingPolynomial_degree P w m).trans hd)
    ((leadingPolynomial_mass_le P w m).trans hC)
    (evaluationBlockWidth_bound C S d) hn

/-- Decode the lowest weight from the integer value, rejecting zero values. -/
def decodeIntegerWeight (j : ℕ) (v : ℤ) : Option ℕ :=
  if v = 0 then none else some (padicValInt 2 v / j)

theorem decodeWeightedEvaluation (P : MvPolynomial E ℤ) (w : E → ℕ)
    (y : E → ℤ) (C S d : ℕ) (hp : P ≠ 0)
    (hC : coefficientMass P ≤ C) (hd : P.totalDegree ≤ d)
    (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hn : leadingBlock P w y (polynomialWeightOrder w P) ≠ 0) :
    let j := evaluationBlockWidth C S d
    decodeIntegerWeight j (MvPolynomial.eval (fun e => y e*((2:ℤ)^j)^w e) P) =
      some (polynomialWeightOrder w P) := by
  dsimp only
  let m := polynomialWeightOrder w P
  let j := evaluationBlockWidth C S d
  have hmin : ∀ a ∈ P.support, m ≤ monomialWeight w a := by
    intro a ha
    rw [← exponentWeight_eq_monomialWeight]
    exact (polynomialWeightOrder_spec w P hp).2 a (MvPolynomial.mem_support_iff.mp ha)
  have hblock : ¬ (2:ℤ)^j ∣ leadingBlock P w y m :=
    leadingBlock_not_dvd P w m y C S d hC hd hS hy hn
  let v := MvPolynomial.eval (fun e => y e*((2:ℤ)^j)^w e) P
  have hv : v ≠ 0 := by
    obtain ⟨z,hz⟩ := eval_weighted_block P w y ((2:ℤ)^j) m hmin
    intro hzero
    change v = ((2:ℤ)^j)^m * (leadingBlock P w y m + (2:ℤ)^j*z) at hz
    have hb : leadingBlock P w y m + (2:ℤ)^j*z = 0 :=
      (mul_eq_zero.mp (hz.symm.trans hzero)).resolve_left (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    have hnd := block_nondivisible j (leadingBlock P w y m) z hblock
    rw [hb] at hnd
    exact hnd (dvd_zero _)
  have hval := eval_weighted_valuation P w y j m hmin hblock
  have he := weight_from_valuation_interval j m (padicValInt 2 v)
    (evaluationBlockWidth_pos C S d) hval.1 hval.2
  change decodeIntegerWeight j v = some m
  simp [decodeIntegerWeight, hv, he]

section Query
variable {h r : ℕ}

def numeratorDegreeBound (h r : ℕ) : ℕ := r*(2*h+1)

def numeratorMassBound (h r : ℕ) : ℕ := r.factorial*((2*h+1)*h.factorial*(h+1).factorial)^r

private theorem signedEntry_bounds {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (VariableEntry E)) (i j : Fin n) :
    (signedVariableMatrix B i j).totalDegree ≤ 1 ∧
    coefficientMass (signedVariableMatrix B i j) ≤ 1 := by
  cases he : B i j with
  | none => simp [signedVariableMatrix, he]
  | some z =>
    rcases z with ⟨b,a⟩
    cases b <;> simp [signedVariableMatrix, he, integerPolynomial_degree_neg,
      coefficientMass_neg, MvPolynomial.totalDegree_X]

/-- The degree and coefficient-mass bounds depend only on the matrix
dimensions. -/
theorem numeratorFromBorders_bounds
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E)) (e : Fin r → E) :
    (numeratorFromBorders J H e).totalDegree ≤ numeratorDegreeBound h r ∧
    coefficientMass (numeratorFromBorders J H e) ≤ numeratorMassBound h r := by
  let d := (signedVariableMatrix J).det
  let z (a : Fin r) := (signedVariableMatrix (H a)).det
  let A : Matrix (Fin r) (Fin r) (MvPolynomial E ℤ) :=
    Matrix.of fun a b => d*logPolynomialDerivative (e b) (z a) - z a*logPolynomialDerivative (e b) d
  have hd : d.totalDegree ≤ h := by
    simpa [d] using totalDegree_det_le (signedVariableMatrix J) 1 (fun i j => (signedEntry_bounds J i j).1)
  have hm : coefficientMass d ≤ h.factorial := by
    simpa [d] using coefficientMass_det (signedVariableMatrix J) 1 (fun i j => (signedEntry_bounds J i j).2)
  have hz (a : Fin r) : (z a).totalDegree ≤ h+1 := by
    simpa [z] using totalDegree_det_le (signedVariableMatrix (H a)) 1
      (fun i j => (signedEntry_bounds (H a) i j).1)
  have hzm (a : Fin r) : coefficientMass (z a) ≤ (h+1).factorial := by
    simpa [z] using coefficientMass_det (signedVariableMatrix (H a)) 1
      (fun i j => (signedEntry_bounds (H a) i j).2)
  have hb (a b : Fin r) : (A a b).totalDegree ≤ 2*h+1 ∧
      coefficientMass (A a b) ≤ (2*h+1)*h.factorial*(h+1).factorial := by
    have hh := quotientNumerator_bounds d (z a) (e b) h (h+1) h.factorial
      (h+1).factorial hd (hz a) hm (hzm a)
    have he : h+(h+1) = 2*h+1 := by omega
    rw [he] at hh
    exact hh
  constructor
  · change A.det.totalDegree ≤ numeratorDegreeBound h r
    simpa [numeratorDegreeBound] using totalDegree_det_le A _ (fun a b => (hb a b).1)
  · change coefficientMass A.det ≤ numeratorMassBound h r
    simpa [numeratorMassBound] using coefficientMass_det A _ (fun a b => (hb a b).2)

/-- Actual numerical query. The only polynomial objects occur in the
correctness theorem; the evaluator consumes the signed variable labels. -/
def queryNumeratorWeight [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) (w : E → ℕ) (y : E → ℤ) (S : ℕ) : Option ℕ :=
  let j := evaluationBlockWidth (numeratorMassBound h r) S (numeratorDegreeBound h r)
  decodeIntegerWeight j (evaluateNumeratorFromBorders J H e (fun a => y a*((2:ℤ)^j)^w a))

theorem queryNumeratorWeight_correct [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) (w : E → ℕ) (y : E → ℤ) (S : ℕ)
    (hp : numeratorFromBorders J H e ≠ 0) (hS : 1 ≤ S) (hy : ∀ a, (y a).natAbs ≤ S)
    (hn : leadingBlock (numeratorFromBorders J H e) w y
      (polynomialWeightOrder w (numeratorFromBorders J H e)) ≠ 0) :
    queryNumeratorWeight J H e w y S = some (polynomialWeightOrder w (numeratorFromBorders J H e)) := by
  unfold queryNumeratorWeight
  dsimp only
  rw [evaluateNumeratorFromBorders_eq]
  exact decodeWeightedEvaluation _ w y _ S _ hp (numeratorFromBorders_bounds J H e).2
    (numeratorFromBorders_bounds J H e).1 hS hy hn

end Query
end MMN.RandomizedQuartic
