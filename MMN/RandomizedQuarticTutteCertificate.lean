/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticJacobianBridge
import MMN.RandomizedQuarticTutteDerivative
import Mathlib.RingTheory.MvPolynomial.Localization

/-! The cleared Jacobian minor for an actual generic Tutte Schur response. -/

namespace MMN.RandomizedQuartic

open Matrix

private abbrev IntPolynomial (V : Type*) := MvPolynomial (Sym2 V) ℤ
private abbrev RatPolynomial (V : Type*) := MvPolynomial (Sym2 V) ℚ

/-- Evaluate integer-coefficient edge polynomials in the generic Tutte field. -/
noncomputable def tutteIntegerPolynomialMap (V : Type*) : MvPolynomial (Sym2 V) ℤ →+* TutteField V :=
  (algebraMap (RatPolynomial V) (TutteField V)).comp (MvPolynomial.map (algebraMap ℤ ℚ))

theorem tutteIntegerPolynomialMap_injective (V : Type*) :
    Function.Injective (tutteIntegerPolynomialMap V) :=
  (IsFractionRing.injective (RatPolynomial V) (TutteField V)).comp
    (MvPolynomial.map_injective _ Int.cast_injective)

attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def tutteIntegerAlgebra (V : Type*) : Algebra (IntPolynomial V) (TutteField V) :=
  (tutteIntegerPolynomialMap V).toAlgebra

attribute [local instance] tutteIntegerAlgebra

private noncomputable local instance (V : Type*) : SMul (IntPolynomial V) (TutteField V) :=
  (inferInstance : Algebra (IntPolynomial V) (TutteField V)).toSMul

private noncomputable local instance (V : Type*) : SMul (RatPolynomial V) (TutteField V) :=
  (inferInstance : Algebra (RatPolynomial V) (TutteField V)).toSMul

private local instance (V : Type*) : IsScalarTower (IntPolynomial V) (RatPolynomial V) (TutteField V) :=
  IsScalarTower.of_algebraMap_eq' (R := IntPolynomial V) (S := RatPolynomial V) (A := TutteField V) rfl

theorem tutteIntegerFractionRing (V : Type*) : IsFractionRing (IntPolynomial V) (TutteField V) := by
  let S := (nonZeroDivisors ℤ).map (MvPolynomial.C : ℤ →+* IntPolynomial V)
  let : IsLocalization S (RatPolynomial V) := MvPolynomial.isLocalization _ _
  have h := IsLocalization.localization_localization_isLocalization_of_has_all_units
    S (nonZeroDivisors (RatPolynomial V)) (TutteField V) (fun _ hx => hx.mem_nonZeroDivisors)
  have hi : Function.Injective (algebraMap (IntPolynomial V) (RatPolynomial V)) :=
    MvPolynomial.map_injective _ (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))
  have he : (nonZeroDivisors (RatPolynomial V)).comap (algebraMap (IntPolynomial V) (RatPolynomial V)) =
      nonZeroDivisors (IntPolynomial V) := by
    ext p
    change algebraMap (IntPolynomial V) (RatPolynomial V) p ∈ nonZeroDivisors _ ↔
      p ∈ nonZeroDivisors _
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hi]
  simpa only [he] using h

attribute [local instance] tutteIntegerFractionRing

section Tutte

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
theorem tutteLogDerivation_apply_integerPolynomial (e : Sym2 V) (p : MvPolynomial (Sym2 V) ℤ) :
    tutteLogDerivation e (tutteIntegerPolynomialMap V p) =
      tutteIntegerPolynomialMap V (MvPolynomial.X e * MvPolynomial.pderiv e p) := by
  change tutteLogDerivation e (algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V)
    (MvPolynomial.map (algebraMap ℤ ℚ) p)) = _
  rw [tutteLogDerivation_apply_polynomial]
  simp [tutteIntegerPolynomialMap, MvPolynomial.pderiv_map]

/-- The generic Tutte matrix with integer polynomial entries. -/
noncomputable def integerTutteMatrix (G : SimpleGraph V) : Matrix V V (MvPolynomial (Sym2 V) ℤ) := by
  classical
  exact fun a b => if G.Adj a b then
    if a < b then MvPolynomial.X s(a, b) else -MvPolynomial.X s(a, b)
    else 0

theorem integerTutteMatrix_map (G : SimpleGraph V) :
    (integerTutteMatrix G).map (tutteIntegerPolynomialMap V) = genericTutteMatrix G := by
  classical
  ext a b
  by_cases hadj : G.Adj a b <;> by_cases hab : a < b <;>
    simp [integerTutteMatrix, genericTutteMatrix, tutteMatrix, tutteIntegerPolynomialMap, hadj, hab]

variable {I W P Q : Type*} [Fintype I] [DecidableEq I] [Fintype W] [LinearOrder W]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The integer polynomial clearing a selected logarithmic Jacobian minor of the
generic Schur response exists with denominator exponent `Fintype.card W - 1`. -/
theorem cleared_generic_tutte_jacobian (e : P ⊕ Q ≃ UpperPair W)
    (G : SimpleGraph V) (f : I → V) (g : W → V) (hf : Function.Injective (Sum.elim f g))
    (x y : P → I ⊕ W)
    (hadj : ∀ q, G.Adj (Sum.elim f g (x q)) (Sum.elim f g (y q)))
    (horder : ∀ q, Sum.elim f g (x q) < Sum.elim f g (y q))
    (hJ : ((genericTutteMatrix G).submatrix f f).det ≠ 0) :
    ∃ p : MvPolynomial (Sym2 V) ℤ, tutteIntegerPolynomialMap V p =
      ((genericTutteMatrix G).submatrix f f).det ^ (Fintype.card W - 1) *
        ((derivativeColumns (K := ℚ)
          (fun q => tutteLogDerivation s(Sum.elim f g (x q), Sum.elim f g (y q)))
          (principalSchur (genericTutteMatrix G) f g)).submatrix (e ∘ Sum.inl) id).det := by
  classical
  let A := genericTutteMatrix G
  let v := Sum.elim f g
  let J := A.submatrix f f
  let C := A.submatrix f g
  let D := A.submatrix g g
  let Ji := (integerTutteMatrix G).submatrix f f
  let Ci := (integerTutteMatrix G).submatrix f g
  let c (q : P) : IntPolynomial V := MvPolynomial.X s(v (x q), v (y q))
  let δ (q : P) := tutteLogDerivation s(v (x q), v (y q))
  have mapJ : Ji.map (algebraMap (IntPolynomial V) (TutteField V)) = J := by
    ext i j
    exact congrFun (congrFun (integerTutteMatrix_map G) (f i)) (f j)
  have mapC : Ci.map (algebraMap (IntPolynomial V) (TutteField V)) = C := by
    ext i j
    exact congrFun (congrFun (integerTutteMatrix_map G) (f i)) (g j)
  have skewA := genericTutteMatrix_transpose G
  have skewJ : J.transpose = -J := by
    ext i j
    exact congrFun (congrFun skewA (f i)) (f j)
  have skewD : D.transpose = -D := by
    ext i j
    exact congrFun (congrFun skewA (g i)) (g j)
  have block : Matrix.fromBlocks J C (-C.transpose) D = A.submatrix v v := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact (congrFun (congrFun skewA (f j)) (g i)).symm
    · rfl
  have single (a i : I ⊕ W) :
      Pi.single (M := fun _ => TutteField V) (v a) 1 (v i) =
        Pi.single (M := fun _ => TutteField V) a 1 i := by
    have hv : Function.Injective v := hf
    simp only [Pi.single_apply, hv.eq_iff]
  have hδ (q : P) : matrixDiff (K := ℚ) (δ q) (Matrix.fromBlocks J C (-C.transpose) D) =
      algebraMap (IntPolynomial V) (TutteField V) (c q) •
        wedgeRow (Pi.single (x q) 1) (Pi.single (y q) 1) := by
    rw [block]
    ext i j
    have hd := congrFun (congrFun (matrixDiff_tutteLogDerivation G (hadj q) (horder q)) (v i)) (v j)
    change δ q (A (v i) (v j)) =
      (tutteIntegerPolynomialMap V (c q)) *
        wedgeRow (Pi.single (x q) 1) (Pi.single (y q) 1) i j
    simpa [δ, v, c, tutteIntegerPolynomialMap, matrixDiff, wedgeRow, single, smul_eq_mul] using hd
  obtain ⟨p, hp⟩ := integer_polynomial_cleared_jacobian (K := ℚ) e δ Ji Ci D
    (by rwa [mapJ]) (by rw [mapJ]; exact skewJ) skewD x y c
    (by simpa only [mapJ, mapC] using hδ)
  rw [mapJ, mapC] at hp
  exact ⟨p, hp⟩

end Tutte
end MMN.RandomizedQuartic
