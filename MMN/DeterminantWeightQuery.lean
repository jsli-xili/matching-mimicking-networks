/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.ValuationThreshold

/-! # Determinant weight queries

The denominator order is recovered by the same integer valuation routine as
that of the Jacobian numerator. No minimum-weight matching oracle is needed.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix
open Matrix
variable {E : Type*} [Fintype E] {h r : ℕ}

def evaluateSignedDet (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (x : E → ℤ) : ℤ :=
  tabulatedDet fun i j => match J i j with
    | none => 0
    | some (positive,e) => if positive then x e else -x e

theorem evaluateSignedDet_eq (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (x : E → ℤ) : evaluateSignedDet J x = MvPolynomial.eval x (signedVariableMatrix J).det := by
  let A := Matrix.of fun i j => match J i j with
    | none => 0
    | some (positive,e) => if positive then x e else -x e
  change tabulatedDet A = _
  rw [tabulatedDet_eq_det, (MvPolynomial.eval x).map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  cases he : J i j with
  | none => simp [A, signedVariableMatrix, he]
  | some z => rcases z with ⟨b,e⟩; cases b <;> simp [A, signedVariableMatrix, he]

theorem signedDet_bounds (J : Matrix (Fin h) (Fin h) (VariableEntry E)) :
    (signedVariableMatrix J).det.totalDegree ≤ h ∧
    coefficientMass (signedVariableMatrix J).det ≤ h.factorial := by
  have hb (i j : Fin h) : (signedVariableMatrix J i j).totalDegree ≤ 1 ∧
      coefficientMass (signedVariableMatrix J i j) ≤ 1 := by
    cases he : J i j with
    | none => simp [signedVariableMatrix, he]
    | some z =>
      rcases z with ⟨b,e⟩
      cases b <;> simp [signedVariableMatrix, he,
        coefficientMass_neg, MvPolynomial.totalDegree_X]
  exact ⟨by simpa using totalDegree_det_le (signedVariableMatrix J) 1 (fun i j => (hb i j).1),
    by simpa using coefficientMass_det (signedVariableMatrix J) 1 (fun i j => (hb i j).2)⟩

def queryDetWeight (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (w : E → ℕ) (y : E → ℤ) (S : ℕ) : Option ℕ :=
  let j := evaluationBlockWidth h.factorial S h
  decodeIntegerWeight j (evaluateSignedDet J (fun e => y e*((2:ℤ)^j)^w e))

theorem queryDetWeight_correct (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (w : E → ℕ) (y : E → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hn : (signedVariableMatrix J).det ≠ 0)
    (hl : leadingBlock (signedVariableMatrix J).det w y
      (polynomialWeightOrder w (signedVariableMatrix J).det) ≠ 0) :
    queryDetWeight J w y S = some (polynomialWeightOrder w (signedVariableMatrix J).det) := by
  unfold queryDetWeight
  dsimp only
  rw [evaluateSignedDet_eq]
  exact decodeWeightedEvaluation _ w y _ S _ hn (signedDet_bounds J).2
    (signedDet_bounds J).1 hS hy hl

/-- The signed correction is checked before returning a natural weight. -/
def queryCertificateWeight [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (cols : Fin r → E) (s : ℕ) (w : E → ℕ) (y : E → ℤ) (S : ℕ) : Option ℕ := do
  let p ← queryNumeratorWeight J H cols w y S
  let d ← queryDetWeight J w y S
  let a : ℤ := (p : ℤ) + ((s : ℤ)-2*r)*d
  if 0 ≤ a then some a.toNat else none

theorem queryCertificateWeight_correct [DecidableEq E]
    (J : Matrix (Fin h) (Fin h) (VariableEntry E))
    (H : Fin r → Matrix (Fin (h+1)) (Fin (h+1)) (VariableEntry E))
    (cols : Fin r → E) (s : ℕ) (Q : MvPolynomial E ℤ)
    (w : E → ℕ) (y : E → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hQ : Q ≠ 0) (hD : (signedVariableMatrix J).det ≠ 0)
    (hP : numeratorFromBorders J H cols ≠ 0)
    (hid : (signedVariableMatrix J).det^(2*r)*Q =
      (signedVariableMatrix J).det^s*numeratorFromBorders J H cols)
    (hlD : leadingBlock (signedVariableMatrix J).det w y
      (polynomialWeightOrder w (signedVariableMatrix J).det) ≠ 0)
    (hlP : leadingBlock (numeratorFromBorders J H cols) w y
      (polynomialWeightOrder w (numeratorFromBorders J H cols)) ≠ 0) :
    queryCertificateWeight J H cols s w y S = some (polynomialWeightOrder w Q) := by
  have hc := polynomialWeightOrder_correction w (signedVariableMatrix J).det Q
    (numeratorFromBorders J H cols) hD hQ hP r s hid
  unfold queryCertificateWeight
  rw [queryNumeratorWeight_correct J H cols w y S hP hS hy hlP,
    queryDetWeight_correct J w y S hS hy hD hlD]
  let a : ℤ := (polynomialWeightOrder w (numeratorFromBorders J H cols) : ℤ) +
    ((s : ℤ) - 2*r) * polynomialWeightOrder w (signedVariableMatrix J).det
  change (if 0 ≤ a then some a.toNat else none) = _
  rw [show a = (polynomialWeightOrder w Q : ℤ) from hc.symm]
  simp

end MMN.RandomizedQuartic
