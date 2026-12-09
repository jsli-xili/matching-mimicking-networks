/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterminantNumerator
import MMN.TabulatedDeterminant
import Mathlib.Algebra.DualNumber

/-! # Logarithmic derivatives by dual-number evaluation

The two coordinates of a determinant over the dual numbers are its value
and its directional derivative. In particular, no symbolic determinant or
cofactor expansion is needed to evaluate the numerator polynomials.
-/
namespace MMN.RandomizedQuartic

open scoped BigOperators Matrix
open Matrix

variable {E : Type*}

abbrev IntegerDual := TrivSqZeroExt ℤ ℤ

def dualVariable [DecidableEq E] (x : E → ℤ) (e a : E) : IntegerDual :=
  (x a, if a = e then x a else 0)

noncomputable def dualPolynomialEval [DecidableEq E] (x : E → ℤ) (e : E) :
    MvPolynomial E ℤ →+* IntegerDual :=
  MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℤ ℤ) (dualVariable x e)

theorem logDerivative_add (e : E) (p q : MvPolynomial E ℤ) :
    logPolynomialDerivative e (p+q) = logPolynomialDerivative e p + logPolynomialDerivative e q := by
  simp [logPolynomialDerivative, map_add, mul_add]

theorem logDerivative_mul (e : E) (p q : MvPolynomial E ℤ) :
    logPolynomialDerivative e (p*q) = logPolynomialDerivative e p*q + p*logPolynomialDerivative e q := by
  simp only [logPolynomialDerivative, MvPolynomial.pderiv_mul]
  ring

@[simp] theorem dualPolynomialEval_C [DecidableEq E] (x : E → ℤ) (e : E) (c : ℤ) :
    dualPolynomialEval x e (MvPolynomial.C c) = TrivSqZeroExt.inl c := by
  exact MvPolynomial.eval₂Hom_C (TrivSqZeroExt.inlHom ℤ ℤ) (dualVariable x e) c

@[simp] theorem dualPolynomialEval_X [DecidableEq E] (x : E → ℤ) (e a : E) :
    dualPolynomialEval x e (MvPolynomial.X a) = dualVariable x e a := by
  simp [dualPolynomialEval]

theorem logDerivative_X [DecidableEq E] (e a : E) :
    logPolynomialDerivative e (MvPolynomial.X a) =
      if a = e then (MvPolynomial.X a : MvPolynomial E ℤ) else 0 := by
  by_cases h : a = e
  · subst a; simp [logPolynomialDerivative]
  · simp [logPolynomialDerivative, MvPolynomial.pderiv_X_of_ne h, h]

/-- Evaluation at x(1+ε) in the selected coordinate simultaneously evaluates
p and its logarithmic derivative. -/
theorem dualPolynomialEval_spec [DecidableEq E] (x : E → ℤ) (e : E) (p : MvPolynomial E ℤ) :
    (dualPolynomialEval x e p).fst = MvPolynomial.eval x p ∧
    (dualPolynomialEval x e p).snd = MvPolynomial.eval x (logPolynomialDerivative e p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [logPolynomialDerivative]
  | add p q hp hq =>
    simp [map_add, logDerivative_add, hp.1, hp.2, hq.1, hq.2]
  | mul_X p a hp =>
    have ha : (dualVariable x e a).snd =
        MvPolynomial.eval x (logPolynomialDerivative e (MvPolynomial.X a)) := by
      by_cases h : a = e <;> simp [dualVariable, logDerivative_X, h]
    have hf : (dualVariable x e a).fst = x a := rfl
    constructor
    · simp only [map_mul, dualPolynomialEval_X, TrivSqZeroExt.fst_mul, hp.1, hf,
        MvPolynomial.eval_X]
    · simp only [map_mul, dualPolynomialEval_X, DualNumber.snd_mul, hp.1, hp.2,
        logDerivative_mul, map_add, ha, hf, MvPolynomial.eval_X]
      ring

/-- The polynomial-free evaluator for an entry of the numerator matrix. -/
def evaluatedNumeratorEntry (d h : IntegerDual) : ℤ := d.fst*h.snd - h.fst*d.snd

theorem evaluatedNumeratorEntry_spec [DecidableEq E] (x : E → ℤ) (e : E)
    (d h : MvPolynomial E ℤ) :
    evaluatedNumeratorEntry (dualPolynomialEval x e d) (dualPolynomialEval x e h) =
      MvPolynomial.eval x (d*logPolynomialDerivative e h - h*logPolynomialDerivative e d) := by
  have hd := dualPolynomialEval_spec x e d
  have hh := dualPolynomialEval_spec x e h
  simp [evaluatedNumeratorEntry, hd.1, hd.2, hh.1, hh.2, map_sub, map_mul]

/-- Evaluate the sparse input entries directly. The matrix specification can
be used with signed variables or with a stored edge-label table. -/
def evaluatedDerivativeDet [DecidableEq E] {n : ℕ} (x : E → ℤ) (e : E)
    (B : Matrix (Fin n) (Fin n) (Option (Bool × E))) : IntegerDual :=
  tabulatedDet (fun i j => match B i j with
    | none => 0
    | some (positive,a) => if positive then dualVariable x e a else -dualVariable x e a)

noncomputable def signedVariableMatrix {n : ℕ}
    (B : Matrix (Fin n) (Fin n) (Option (Bool × E))) :
    Matrix (Fin n) (Fin n) (MvPolynomial E ℤ) := fun i j =>
  match B i j with
  | none => 0
  | some (positive,a) => if positive then MvPolynomial.X a else -MvPolynomial.X a

theorem evaluatedDerivativeDet_eq [DecidableEq E] {n : ℕ} (x : E → ℤ) (e : E)
    (B : Matrix (Fin n) (Fin n) (Option (Bool × E))) :
    evaluatedDerivativeDet x e B = dualPolynomialEval x e (signedVariableMatrix B).det := by
  let A := Matrix.of fun i j => match B i j with
    | none => 0
    | some (positive,a) => if positive then dualVariable x e a else -dualVariable x e a
  change tabulatedDet A = _
  rw [tabulatedDet_eq_det, (dualPolynomialEval x e).map_det]
  congr 1
  apply Matrix.ext
  intro i j
  cases h : B i j with
  | none => simp [A, signedVariableMatrix, h]
  | some z =>
    rcases z with ⟨b,a⟩
    cases b <;> simp [A, signedVariableMatrix, h]

end MMN.RandomizedQuartic
