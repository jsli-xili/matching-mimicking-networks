/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticDifferential
import MMN.RepairAlgebra
import MMN.TutteMatrix
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie

/-! Logarithmic derivatives of the generic Tutte entries. -/

namespace MMN.RandomizedQuartic

open scoped BigOperators Matrix

private abbrev RatPolynomial (E : Type*) := MvPolynomial E ℚ
private abbrev RatFunction (E : Type*) := FractionRing (RatPolynomial E)

variable {E : Type*}

private noncomputable local instance (E : Type*) : Module ℚ (RatFunction E) :=
  Algebra.toModule

private noncomputable local instance (E : Type*) : SMul ℚ (RatFunction E) :=
  (inferInstance : Algebra ℚ (RatFunction E)).toSMul

private noncomputable def polynomialLog (e : E) :
    Derivation ℚ (RatPolynomial E) (RatPolynomial E) :=
  (MvPolynomial.X e : RatPolynomial E) • MvPolynomial.pderiv (R := ℚ) e

private noncomputable def polynomialLogMap (e : E) :
    RatPolynomial E →+* TrivSqZeroExt (RatFunction E) (RatFunction E) where
  toFun p := ⟨algebraMap _ _ p, algebraMap _ _ (polynomialLog e p)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [Derivation.map_one_eq_zero]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add _ p q
    · change algebraMap _ _ (polynomialLog e (p + q)) =
        algebraMap _ _ (polynomialLog e p) + algebraMap _ _ (polynomialLog e q)
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ p q
    · change algebraMap _ _ (polynomialLog e (p * q)) =
        algebraMap _ _ p * algebraMap _ _ (polynomialLog e q) +
        algebraMap _ _ (polynomialLog e p) * algebraMap _ _ q
      simp only [(polynomialLog e).leibniz, smul_eq_mul, map_add, map_mul, mul_comm]

private theorem polynomialLogMap_units (e : E) (p : nonZeroDivisors (RatPolynomial E)) :
    IsUnit (polynomialLogMap e p) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units (RatFunction E) p)

private noncomputable def fractionLogMap (e : E) :
    RatFunction E →+* TrivSqZeroExt (RatFunction E) (RatFunction E) :=
  IsLocalization.lift (polynomialLogMap_units e)

private theorem fractionLogMap_apply_polynomial (e : E) (p : RatPolynomial E) :
    fractionLogMap e (algebraMap (RatPolynomial E) (RatFunction E) p) = polynomialLogMap e p :=
  IsLocalization.lift_eq (polynomialLogMap_units e) p

private theorem fractionLogMap_fst (e : E) (x : RatFunction E) : (fractionLogMap e x).fst = x := by
  have h : ((TrivSqZeroExt.fstHom (RatFunction E) (RatFunction E) (RatFunction E)).toRingHom.comp
      (fractionLogMap e)) = RingHom.id (RatFunction E) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (RatPolynomial E))
    apply RingHom.ext
    intro p
    change (fractionLogMap e (algebraMap _ _ p)).fst = _
    rw [fractionLogMap_apply_polynomial]
    rfl
  exact DFunLike.congr_fun h x

private theorem fractionLogMap_rat (e : E) (r : ℚ) :
    fractionLogMap e (algebraMap ℚ (RatFunction E) r) =
      TrivSqZeroExt.inl (algebraMap ℚ (RatFunction E) r) := by
  let f := (algebraMap (RatPolynomial E) (RatFunction E)).comp (algebraMap ℚ (RatPolynomial E))
  have h : algebraMap ℚ (RatFunction E) r = f r :=
    DFunLike.congr_fun (Subsingleton.elim _ _) r
  rw [h]
  change fractionLogMap e (algebraMap _ _ (algebraMap ℚ (RatPolynomial E) r)) = _
  rw [fractionLogMap_apply_polynomial]
  apply TrivSqZeroExt.ext
  · rfl
  · change algebraMap _ _ (polynomialLog e (algebraMap ℚ (RatPolynomial E) r)) = 0
    rw [(polynomialLog e).map_algebraMap, map_zero]

/-- The derivation extending `X e * pderiv e` from polynomials to rational functions. -/
noncomputable def fractionLogDerivation (e : E) :
    Derivation ℚ (FractionRing (MvPolynomial E ℚ)) (FractionRing (MvPolynomial E ℚ)) where
  toFun x := (fractionLogMap e x).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by
    change (fractionLogMap e (r • x)).snd = r • (fractionLogMap e x).snd
    rw [Algebra.smul_def, map_mul, fractionLogMap_rat, TrivSqZeroExt.snd_mul]
    simp [Algebra.smul_def]
  map_one_eq_zero' := by
    change (fractionLogMap e 1).snd = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' x y := by
    change (fractionLogMap e (x * y)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul]
    change (fractionLogMap e x).fst * (fractionLogMap e y).snd +
      (fractionLogMap e x).snd * (fractionLogMap e y).fst =
      x * (fractionLogMap e y).snd + y * (fractionLogMap e x).snd
    rw [fractionLogMap_fst, fractionLogMap_fst, mul_comm (fractionLogMap e x).snd y]

theorem fractionLogDerivation_apply_polynomial (e : E) (p : MvPolynomial E ℚ) :
    fractionLogDerivation e (algebraMap (MvPolynomial E ℚ) (FractionRing (MvPolynomial E ℚ)) p) =
      algebraMap (MvPolynomial E ℚ) (FractionRing (MvPolynomial E ℚ))
        (MvPolynomial.X e * MvPolynomial.pderiv e p) := by
  change (fractionLogMap e (algebraMap _ _ p)).snd = _
  rw [fractionLogMap_apply_polynomial]
  rfl

theorem fractionLogDerivation_X [DecidableEq E] (e f : E) :
    fractionLogDerivation e
      (algebraMap (MvPolynomial E ℚ) (FractionRing (MvPolynomial E ℚ)) (MvPolynomial.X f)) =
      if f = e then algebraMap (MvPolynomial E ℚ) (FractionRing (MvPolynomial E ℚ))
        (MvPolynomial.X e) else 0 := by
  rw [fractionLogDerivation_apply_polynomial, MvPolynomial.pderiv_X, Pi.single_apply]
  split <;> simp

section Tutte

variable {V : Type*}

/-- The logarithmic derivative for one variable in the generic Tutte field. -/
noncomputable abbrev tutteLogDerivation (e : Sym2 V) :
    Derivation ℚ (TutteField V) (TutteField V) := fractionLogDerivation e

theorem tutteLogDerivation_apply_polynomial (e : Sym2 V) (p : MvPolynomial (Sym2 V) ℚ) :
    tutteLogDerivation e (algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) p) =
      algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V)
        (MvPolynomial.X e * MvPolynomial.pderiv e p) :=
  fractionLogDerivation_apply_polynomial e p

/-- The Euler derivation giving weight one to the variables in `S`. -/
noncomputable def tutteEulerDerivation (S : Finset (Sym2 V)) :
    Derivation ℚ (TutteField V) (TutteField V) :=
  ∑ e ∈ S, tutteLogDerivation e

theorem tutteEulerDerivation_apply (S : Finset (Sym2 V)) (x : TutteField V) :
    tutteEulerDerivation S x = ∑ e ∈ S, tutteLogDerivation e x := by
  unfold tutteEulerDerivation
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

theorem tutteEulerDerivation_X [DecidableEq (Sym2 V)] (S : Finset (Sym2 V)) (e : Sym2 V) :
    tutteEulerDerivation S
      (algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) (MvPolynomial.X e)) =
      if e ∈ S then algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) (MvPolynomial.X e)
      else 0 := by
  rw [tutteEulerDerivation_apply]
  simp [fractionLogDerivation_X]

variable [LinearOrder V]

/-- The derivative of the generic Tutte matrix is the signed wedge on the endpoints
of the selected edge, scaled by that edge's variable. -/
theorem matrixDiff_tutteLogDerivation (G : SimpleGraph V) {a b : V}
    (hadj : G.Adj a b) (hab : a < b) :
    matrixDiff (K := ℚ) (tutteLogDerivation s(a, b)) (genericTutteMatrix G) =
      algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) (MvPolynomial.X s(a, b)) •
        wedgeRow (Pi.single a 1) (Pi.single b 1) := by
  classical
  ext i j
  by_cases h : s(i, j) = s(a, b)
  · rcases Sym2.eq_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · subst i
      subst j
      simp [matrixDiff, genericTutteMatrix, tutteMatrix, hadj, hab,
        fractionLogDerivation_X, wedgeRow, hab.ne, hab.ne.symm]
    · subst i
      subst j
      simp [matrixDiff, genericTutteMatrix, tutteMatrix, hadj.symm, not_lt_of_gt hab,
        (Sym2.eq_swap : s(b, a) = s(a, b)), fractionLogDerivation_X, wedgeRow,
        hab.ne, hab.ne.symm]
  · have hn₁ : ¬(i = a ∧ j = b) := fun hh => h (Sym2.eq_iff.mpr (Or.inl hh))
    have hn₂ : ¬(i = b ∧ j = a) := fun hh => h (Sym2.eq_iff.mpr (Or.inr hh))
    have hw : wedgeRow (Pi.single a (1 : TutteField V)) (Pi.single b 1) i j = 0 := by
      have product_zero (u v : V) (hn : ¬(i = u ∧ j = v)) :
          Pi.single (M := fun _ => TutteField V) u 1 i *
            Pi.single (M := fun _ => TutteField V) v 1 j = 0 := by
        by_cases hi : i = u
        · have hj : j ≠ v := fun hh => hn ⟨hi, hh⟩
          simp [hi, hj]
        · simp [Pi.single_apply, hi]
      simp only [wedgeRow, product_zero a b hn₁, product_zero b a hn₂, sub_zero]
    by_cases hij : G.Adj i j <;> by_cases hlt : i < j <;>
      simp [matrixDiff, genericTutteMatrix, tutteMatrix, hij, hlt, h,
        fractionLogDerivation_X, hw]

end Tutte
end MMN.RandomizedQuartic
