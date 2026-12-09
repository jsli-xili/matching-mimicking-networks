/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutPolynomialOrder
import MMN.Schur
import Mathlib.RingTheory.Localization.FractionRing

/-! # Principal determinants of the specialized response

All identities are cleared before extracting coefficients. In particular,
there is no inverse of a matrix over a ring of polynomials in t.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix
open Matrix

section Field
variable {F I W : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- A two-point response has determinant equal to the square of its
upper-right entry. -/
theorem skew_two_det_square (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) : A.det = A 0 1 ^ 2 := by
  have hs (i j : Fin 2) : A j i = - A i j := congrFun (congrFun hA i) j
  have hd (i : Fin 2) : A i i = 0 := by
    have he := hs i i
    have hz : 2 * A i i = 0 := by linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left h2
  rw [Matrix.det_fin_two, hd 0, hd 1, hs 0 1]
  ring

/-- A bordered numerator squared is the product of the internal determinant
and the corresponding two-point principal determinant. This identity is
valid also for zero responses. -/
theorem bordered_square_principal (J : Matrix I I F) (C : Matrix I W F)
    (D : Matrix W W F) (g : Fin 2 → W) (hJ : J.det ≠ 0)
    (hs : J.transpose = -J) (hd : D.transpose = -D) (h2 : (2:F) ≠ 0) :
    borderedNumerator J C D (g 0) (g 1) ^ 2 =
      J.det * (Matrix.fromBlocks J (C.submatrix id g)
        (-(C.submatrix id g).transpose) (D.submatrix g g)).det := by
  have hZ := skewSchur_transpose J C D hJ hs hd
  have hZ' : ((skewSchur J C D).submatrix g g).transpose =
      -(skewSchur J C D).submatrix g g := by
    rw [Matrix.transpose_submatrix, hZ]
    rfl
  have hdet := skew_two_det_square ((skewSchur J C D).submatrix g g) hZ' h2
  rw [borderedNumerator_eq J C D _ _ hJ,
    det_skewSchur J (C.submatrix id g) (D.submatrix g g) hJ,
    ← skewSchur_submatrix g J C D, hdet]
  change (J.det * skewSchur J C D (g 0) (g 1)) ^ 2 = _
  simp only [Matrix.submatrix_apply]
  ring

/-- For every principal restriction, including the empty restriction, the
matrix of bordered numerators satisfies the cleared determinant identity. -/
theorem bordered_principal_identity {X : Type*} [Fintype X] [DecidableEq X]
    (J : Matrix I I F) (C : Matrix I W F) (D : Matrix W W F)
    (g : X → W) (hJ : J.det ≠ 0) :
    J.det * (Matrix.of (fun i j : X => borderedNumerator J C D (g i) (g j))).det =
      J.det ^ Fintype.card X * (Matrix.fromBlocks J (C.submatrix id g)
        (-(C.submatrix id g).transpose) (D.submatrix g g)).det := by
  have h : Matrix.of (fun i j : X => borderedNumerator J C D (g i) (g j)) =
      J.det • (skewSchur J C D).submatrix g g := by
    ext i j
    exact borderedNumerator_eq J C D _ _ hJ
  rw [h, Matrix.det_smul, det_skewSchur J (C.submatrix id g) (D.submatrix g g) hJ,
    ← skewSchur_submatrix g J C D]
  ring

end Field

section Domain
variable {R I W X : Type*} [CommRing R] [IsDomain R]
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

private theorem cutPrincipalBlock_map {S : Type*} [CommRing S] (f : R →+* S)
    (J : Matrix I I R) (C : Matrix I W R) (D : Matrix W W R) (g : X → W) :
    (Matrix.fromBlocks J (C.submatrix id g) (-(C.submatrix id g).transpose)
      (D.submatrix g g)).map f =
    Matrix.fromBlocks (J.map f) ((C.map f).submatrix id g)
      (-((C.map f).submatrix id g).transpose) ((D.map f).submatrix g g) := by
  ext (i|i) (j|j) <;> simp [Matrix.fromBlocks, Matrix.map_apply, Matrix.submatrix_apply]

private theorem cutMap_skew {S : Type*} [CommRing S] (f : R →+* S)
    {V : Type*} (A : Matrix V V R) (hA : A.transpose = -A) :
    (A.map f).transpose = -(A.map f) := by
  ext i j
  change f (A j i) = - f (A i j)
  rw [← map_neg]
  exact congrArg f (congrFun (congrFun hA i) j)

/-- The field identity descends to the integer polynomial ring. -/
theorem bordered_square_principal_domain (J : Matrix I I R) (C : Matrix I W R)
    (D : Matrix W W R) (g : Fin 2 → W) (hJ : J.det ≠ 0)
    (hs : J.transpose = -J) (hd : D.transpose = -D) (h2 : (2:R) ≠ 0) :
    borderedNumerator J C D (g 0) (g 1)^2 =
      J.det * (Matrix.fromBlocks J (C.submatrix id g)
        (-(C.submatrix id g).transpose) (D.submatrix g g)).det := by
  let f := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hJ' : (J.map f).det ≠ 0 := by
    change (f.mapMatrix J).det ≠ 0
    rw [← f.map_det]
    exact fun h => hJ (hinj (h.trans (map_zero f).symm))
  have h2' : (2 : FractionRing R) ≠ 0 := by
    intro h
    apply h2
    apply hinj
    rwa [map_ofNat, map_zero]
  apply hinj
  rw [map_pow,map_mul,borderedNumerator_map,f.map_det,f.map_det]
  change _ = (J.map f).det * ((Matrix.fromBlocks J (C.submatrix id g)
    (-(C.submatrix id g).transpose) (D.submatrix g g)).map f).det
  rw [cutPrincipalBlock_map]
  exact bordered_square_principal _ _ _ g hJ' (cutMap_skew f J hs) (cutMap_skew f D hd) h2'

/-- The cleared principal identity holds before passing to the fraction field. -/
theorem bordered_principal_identity_domain (J : Matrix I I R) (C : Matrix I W R)
    (D : Matrix W W R) (g : X → W) (hJ : J.det ≠ 0) :
    J.det * (Matrix.of (fun i j : X => borderedNumerator J C D (g i) (g j))).det =
      J.det ^ Fintype.card X * (Matrix.fromBlocks J (C.submatrix id g)
        (-(C.submatrix id g).transpose) (D.submatrix g g)).det := by
  let f := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hJ' : (J.map f).det ≠ 0 := by
    change (f.mapMatrix J).det ≠ 0
    rw [← f.map_det]
    exact fun h => hJ (hinj (h.trans (map_zero f).symm))
  have hmap : (Matrix.of (fun i j : X => borderedNumerator J C D (g i) (g j))).map f =
      Matrix.of (fun i j : X => borderedNumerator (J.map f) (C.map f) (D.map f) (g i) (g j)) := by
    ext1 i j
    exact borderedNumerator_map f J C D (g i) (g j)
  apply hinj
  rw [map_mul,map_mul,map_pow,f.map_det,f.map_det,f.map_det]
  change (J.map f).det * ((Matrix.of (fun i j : X => borderedNumerator J C D (g i) (g j))).map f).det =
    (J.map f).det ^ Fintype.card X * ((Matrix.fromBlocks J (C.submatrix id g)
      (-(C.submatrix id g).transpose) (D.submatrix g g)).map f).det
  rw [hmap,cutPrincipalBlock_map]
  exact bordered_principal_identity _ _ _ g hJ'

end Domain

section Polynomial
variable {E X : Type*} [Fintype X] [DecidableEq X]

/-- The square identity gives the exact regularity obligation for one
response entry, even when the two-point state is infeasible. -/
theorem cutNumerator_regular (w : E → ℕ) (D F H : MvPolynomial E ℤ)
    (hD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hF : Polynomial.X ^ 2 ∣ weightLift w F)
    (h : H^2 = D*F) : Polynomial.X ^ 2 ∣ weightLift w H := by
  apply pow_X_dvd_of_square_product (weightLift w D) (weightLift w F) _ 2 hD hF
  simpa only [map_pow,map_mul] using congrArg (weightLift w) h

/-- Extracting the degree-two slice from the cleared principal determinant
identity gives the determinant of the normalized response numerators. -/
theorem cutState_leading_identity (w : E → ℕ) (D F : MvPolynomial E ℤ)
    (H : Matrix X X (MvPolynomial E ℤ))
    (hD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hF : Polynomial.X ^ 2 ∣ weightLift w F)
    (hH : ∀ i j, Polynomial.X ^ 2 ∣ weightLift w (H i j))
    (h : D*H.det = D^(Fintype.card X)*F) :
    weightSlice w 2 D * (Matrix.of (fun i j : X => weightSlice w 2 (H i j))).det =
      (weightSlice w 2 D)^(Fintype.card X) * weightSlice w 2 F := by
  classical
  obtain ⟨d,hd⟩ := hD
  obtain ⟨f,hf⟩ := hF
  choose U hU using hH
  let A : Matrix X X (Polynomial (MvPolynomial E ℤ)) := U
  have hm : H.map (weightLift w) =
      (Polynomial.X : Polynomial (MvPolynomial E ℤ)) ^ 2 • A := by
    ext1 i j
    exact hU i j
  have h0 : A.map Polynomial.constantCoeff = Matrix.of (fun i j : X => weightSlice w 2 (H i j)) := by
    ext1 i j
    exact (factor_leading_coeff (hU i j)).symm
  have he := congrArg (weightLift w) h
  rw [map_mul,map_mul,map_pow,(weightLift w).map_det] at he
  change weightLift w D * (H.map (weightLift w)).det = (weightLift w D)^_ * weightLift w F at he
  rw [hd,hf,hm,Matrix.det_smul,mul_pow] at he
  simp only [← pow_mul] at he
  have hcancel : d*A.det = d^(Fintype.card X)*f := by
    apply mul_left_cancel₀ (pow_ne_zero (2*(Fintype.card X)+2)
      (Polynomial.X_ne_zero : (Polynomial.X : Polynomial (MvPolynomial E ℤ)) ≠ 0))
    rw [pow_add]
    calc
      _ = (Polynomial.X^2*d)*((Polynomial.X^(2*Fintype.card X))*A.det) := by ring
      _ = (Polynomial.X^(2*Fintype.card X)*d^(Fintype.card X))*(Polynomial.X^2*f) := he
      _ = _ := by ring
  have hz := congrArg (Polynomial.constantCoeff (R := MvPolynomial E ℤ)) hcancel
  rw [map_mul,map_mul,map_pow,(Polynomial.constantCoeff (R := MvPolynomial E ℤ)).map_det A] at hz
  change d.coeff 0 * (A.map Polynomial.constantCoeff).det = (d.coeff 0)^_ * f.coeff 0 at hz
  rw [h0,← factor_leading_coeff hd,← factor_leading_coeff hf] at hz
  exact hz

/-- A nonzero specialized principal response forces a nonzero coefficient
of cut degree two in the original principal Tutte determinant. -/
theorem cutState_leading_ne_zero (w : E → ℕ) (D F : MvPolynomial E ℤ)
    (H : Matrix X X (MvPolynomial E ℤ))
    (hD : Polynomial.X ^ 2 ∣ weightLift w D)
    (hF : Polynomial.X ^ 2 ∣ weightLift w F)
    (hH : ∀ i j, Polynomial.X ^ 2 ∣ weightLift w (H i j))
    (h : D*H.det = D^(Fintype.card X)*F)
    (hd : weightSlice w 2 D ≠ 0)
    (hn : (Matrix.of (fun i j : X => weightSlice w 2 (H i j))).det ≠ 0) :
    weightSlice w 2 F ≠ 0 := by
  intro hz
  have he := cutState_leading_identity w D F H hD hF hH h
  rw [hz,mul_zero] at he
  exact mul_ne_zero hd hn he

end Polynomial
end MMN.RandomizedQuartic
