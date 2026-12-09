/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DualDeterminant

/-! # Evaluation of the integer Jacobian numerator

The internal determinant is evaluated once per selected direction. Bordered
minors are evaluated for every selected row and direction. The final
integer matrix contains the cleared quotient derivatives.
-/
namespace MMN.RandomizedQuartic

open Matrix
open scoped Matrix BigOperators

variable {E : Type*} {h r : ℕ}

/-- A stored zero or signed variable. `true` denotes the positive sign. -/
abbrev VariableEntry (E : Type*) := Option (Bool × E)

/-- The polynomial numerator specified by an internal matrix and its
selected bordered matrices. -/
noncomputable def numeratorFromBorders
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) : MvPolynomial E ℤ :=
  (Matrix.of fun a b : Fin r =>
    let d := (signedVariableMatrix J).det
    let z := (signedVariableMatrix (H a)).det
    d*logPolynomialDerivative (e b) z - z*logPolynomialDerivative (e b) d).det

/-- Materialize both derivative tables before taking the final determinant. -/
def evaluateNumeratorFromBorders [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) (x : E → ℤ) : ℤ :=
  let d : List.Vector IntegerDual r := List.Vector.ofFn fun b => evaluatedDerivativeDet x (e b) J
  let z : MatrixTable IntegerDual r := tabulateMatrix
    (fun a b => evaluatedDerivativeDet x (e b) (H a))
  let N := tabulateMatrix (fun a b => evaluatedNumeratorEntry (d.get b) (readMatrix z a b))
  tabulatedDet (readMatrix N)

theorem evaluateNumeratorFromBorders_eq [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) (x : E → ℤ) :
    evaluateNumeratorFromBorders J H e x =
      MvPolynomial.eval x (numeratorFromBorders J H e) := by
  let d := List.Vector.ofFn fun b : Fin r => evaluatedDerivativeDet x (e b) J
  let Z := Matrix.of fun a b : Fin r => evaluatedDerivativeDet x (e b) (H a)
  let N := Matrix.of fun a b : Fin r => evaluatedNumeratorEntry (d.get b)
    (readMatrix (tabulateMatrix Z) a b)
  change tabulatedDet (readMatrix (tabulateMatrix N)) = _
  unfold numeratorFromBorders
  rw [readMatrix_tabulate, tabulatedDet_eq_det, (MvPolynomial.eval x).map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  simp only [N, d, Z, List.Vector.get_ofFn, readMatrix_tabulate, Matrix.of_apply,
    RingHom.mapMatrix_apply, evaluatedDerivativeDet_eq]
  exact evaluatedNumeratorEntry_spec x (e b) _ _

/-- Reindexing the bordered matrices does not change their determinants.
Once their determinant identities are established, the evaluator is exactly
that of the selected integer Jacobian numerator. -/
theorem numeratorFromBorders_eq_jacobian {I W : Type*} [Fintype I] [DecidableEq I]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (e : Fin r → E) (A : Matrix I I (MvPolynomial E ℤ))
    (C : Matrix I W (MvPolynomial E ℤ)) (D : Matrix W W (MvPolynomial E ℤ))
    (i j : Fin r → W)
    (hd : (signedVariableMatrix J).det = A.det)
    (hh : ∀ a, (signedVariableMatrix (H a)).det = borderedNumerator A C D (i a) (j a)) :
    numeratorFromBorders J H e = integerJacobianNumerator A C D i j e := by
  unfold numeratorFromBorders integerJacobianNumerator
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  simp only [Matrix.of_apply, integerDerivativeNumerators, hd, hh]

end MMN.RandomizedQuartic
