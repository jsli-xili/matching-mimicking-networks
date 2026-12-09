/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticCompound
import MMN.RandomizedQuarticPrimeLocal
import Mathlib.Tactic

/-! # Integral logarithmic Jacobian minors

Terminal unit wedges complete a selected minor to a full exterior
determinant. Prime-local denominator bounds imply integrality after
multiplication by the prescribed power of the internal determinant.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators Matrix

variable {F I W : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype W] [LinearOrder W]

/-- Weighted wedge columns, with arbitrary column labels. -/
def wedgeColumns {A P : Type*} (V : Matrix A W F) (x y : P → A) (c : P → F) :
    Matrix (UpperPair W) P F :=
  fun p q => c q * upperCoordinates (wedgeRow (V (x q)) (V (y q))) p

/-- Any maximal response minor multiplied by det J is integral in a subring
 containing the two input blocks. The extra rows are literal coordinate rows. -/
theorem response_minor_cleared (R : Subring F) (J : Matrix I I F) (C : Matrix I W F)
    (hJ : J.det ≠ 0) (hJi : ∀ i j, J i j ∈ R) (hCi : ∀ i j, C i j ∈ R)
    (b : W → I ⊕ W) :
    J.det * ((responseEmbedding J C).submatrix b id).det ∈ R := by
  let L : Matrix W I F := fun w i => if b w = Sum.inl i then 1 else 0
  let U : Matrix W W F := fun w t => if b w = Sum.inr t then 1 else 0
  have he : (responseEmbedding J C).submatrix b id = U - L * (J⁻¹*C) := by
    ext w t
    change responseEmbedding J C (b w) t = _
    rw [Matrix.sub_apply, Matrix.mul_apply]
    cases h : b w with
    | inl i => simp [responseEmbedding, h, L, U, ite_mul]
    | inr s => simp [responseEmbedding, h, L, U, Matrix.one_apply]
  rw [he, ← stacked_det J C L U hJ]
  apply det_mem_subring R
  rintro (i|i) (j|j)
  · exact hJi i j
  · exact hCi i j
  · change (if b i = Sum.inl j then (1:F) else 0) ∈ R
    split <;> simp
  · change (if b i = Sum.inr j then (1:F) else 0) ∈ R
    split <;> simp

/-- Changing response coordinates acts on the whole column matrix by the
 second compound of the transpose of the coordinate change. -/
theorem wedgeColumns_mul {A P : Type*} (V : Matrix A W F) (M : Matrix W W F)
    (x y : P → A) (c : P → F) (h2 : (2:F) ≠ 0) :
    wedgeColumns (V*M) x y c = compound M.transpose * wedgeColumns V x y c := by
  ext p q
  let S := wedgeRow (V (x q)) (V (y q))
  have hS : S.transpose = -S := wedgeRow_skew _ _
  have hw : wedgeRow ((V*M) (x q)) ((V*M) (y q)) = M.transpose*S*M := by
    change wedgeRow (V (x q) ᵥ* M) (V (y q) ᵥ* M) = _
    rw [wedge_transport, Matrix.mul_assoc]
  have ht := congrFun (compound_mulVec_skew M.transpose S h2 hS) p
  rw [Matrix.transpose_transpose] at ht
  calc
    _ = c q * upperCoordinates (M.transpose*S*M) p := by simp only [wedgeColumns,hw]
    _ = c q * (compound M.transpose *ᵥ upperCoordinates S) p := by rw [ht]
    _ = _ := by
      simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,wedgeColumns,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change c q * (compound M.transpose p a * upperCoordinates S a) =
        compound M.transpose p a * (c q * upperCoordinates S a)
      ring

/-- All complete exterior determinants have denominator exponent at most
 K-1 in det J. This is a local statement; it works also for rank-deficient
 completed column matrices and K=0,1. -/
theorem cleared_wedge_det_local (R : Subring F)
    (cmp : ∀ a b : F, a ≠ 0 → b ≠ 0 → a/b ∈ R ∨ b/a ∈ R)
    (J : Matrix I I F) (C : Matrix I W F) (hJ : J.det ≠ 0)
    (hJi : ∀ i j, J i j ∈ R) (hCi : ∀ i j, C i j ∈ R)
    (x y : UpperPair W → I ⊕ W) (c : UpperPair W → F)
    (hc : ∀ p, c p ∈ R) (h2 : (2:F) ≠ 0) :
    J.det^(Fintype.card W-1) * (wedgeColumns (responseEmbedding J C) x y c).det ∈ R := by
  classical
  let V := responseEmbedding J C
  obtain ⟨b,hb,hrows⟩ := exists_integral_response_basis R cmp J C
  let M := V.submatrix b id
  let U := V*M⁻¹
  have hU : U*M = V := by
    dsimp only [U]
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hb),Matrix.mul_one]
  have hInt : (wedgeColumns U x y c).det ∈ R := by
    apply det_mem_subring R
    intro p q
    exact wedge_entry_mem R _ _ _ (hrows (x q)) (hrows (y q)) (hc q) p.val.1 p.val.2
  have hM : J.det*M.det ∈ R := response_minor_cleared R J C hJ hJi hCi b
  have hW : wedgeColumns V x y c = compound M.transpose * wedgeColumns U x y c := by
    rw [← wedgeColumns_mul U M x y c h2,hU]
  change J.det^(Fintype.card W-1) * (wedgeColumns V x y c).det ∈ R
  rw [hW,Matrix.det_mul,det_compound _ h2,Matrix.det_transpose,← mul_assoc,← mul_pow]
  exact R.mul_mem (R.pow_mem hM _) hInt

/-- A terminal pair gives a coordinate unit because the terminal rows of V
 are exactly the identity. -/
theorem terminal_wedge_coordinate (J : Matrix I I F) (C : Matrix I W F)
    (q : UpperPair W) :
    upperCoordinates (wedgeRow (responseEmbedding J C (Sum.inr q.val.1))
      (responseEmbedding J C (Sum.inr q.val.2))) = Pi.single q 1 := by
  have hr (t : W) : responseEmbedding J C (Sum.inr t) = Pi.single t (1:F) := by
    funext j
    simp [responseEmbedding,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [hr q.val.1,hr q.val.2,← reconstruct_single q,upper_reconstructed]

/-- Complete a selected minor by putting its omitted terminal coordinate
 units in the remaining columns. The same equivalence reorders rows and
 columns, so the equality of determinants has no untracked sign. -/
theorem cleared_wedge_minor_local {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : P ⊕ Q ≃ UpperPair W)
    (R : Subring F) (cmp : ∀ a b : F, a ≠ 0 → b ≠ 0 → a/b ∈ R ∨ b/a ∈ R)
    (J : Matrix I I F) (C : Matrix I W F) (hJ : J.det ≠ 0)
    (hJi : ∀ i j, J i j ∈ R) (hCi : ∀ i j, C i j ∈ R)
    (x y : P → I ⊕ W) (c : P → F) (hc : ∀ p, c p ∈ R) (h2 : (2:F) ≠ 0) :
    J.det^(Fintype.card W-1) *
      ((wedgeColumns (responseEmbedding J C) x y c).submatrix (e ∘ Sum.inl) id).det ∈ R := by
  classical
  let V := responseEmbedding J C
  let xx : P ⊕ Q → I ⊕ W := Sum.elim x (fun q => Sum.inr (e (Sum.inr q)).val.1)
  let yy : P ⊕ Q → I ⊕ W := Sum.elim y (fun q => Sum.inr (e (Sum.inr q)).val.2)
  let cc : P ⊕ Q → F := Sum.elim c (fun _ => 1)
  let M := wedgeColumns V (xx ∘ e.symm) (yy ∘ e.symm) (cc ∘ e.symm)
  have hcc (p : UpperPair W) : (cc ∘ e.symm) p ∈ R := by
    change cc (e.symm p) ∈ R
    cases h : e.symm p with
    | inl t => simpa [cc,h] using hc t
    | inr t => simp [cc]
  have hlocal : J.det^(Fintype.card W-1) * M.det ∈ R :=
    cleared_wedge_det_local R cmp J C hJ hJi hCi _ _ _ hcc h2
  have hblock : M.submatrix e e = Matrix.fromBlocks
      ((wedgeColumns V x y c).submatrix (e ∘ Sum.inl) id) 0
      ((wedgeColumns V x y c).submatrix (e ∘ Sum.inr) id) (1 : Matrix Q Q F) := by
    ext (i|i) (j|j)
    · simp [M,wedgeColumns,Matrix.submatrix,xx,yy,cc,Function.comp_def]
    · change M (e (Sum.inl i)) (e (Sum.inr j)) = 0
      simp [M,wedgeColumns,xx,yy,cc,Function.comp_def,V,terminal_wedge_coordinate J C (e (Sum.inr j))]
    · simp [M,wedgeColumns,Matrix.submatrix,xx,yy,cc,Function.comp_def]
    · change M (e (Sum.inr i)) (e (Sum.inr j)) = (1 : Matrix Q Q F) i j
      simp [M,wedgeColumns,xx,yy,cc,Function.comp_def,V,terminal_wedge_coordinate J C (e (Sum.inr j)),
        Pi.single_apply,Matrix.one_apply]
  have hd := congrArg Matrix.det hblock
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one] at hd
  rw [← hd]
  exact hlocal

section UFD
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Algebra A F] [IsFractionRing A F]

/-- Every cleared selected minor is the image of an element of the UFD,
formed from the input blocks and column multipliers. -/
theorem cleared_wedge_minor_integral {P Q : Type*} [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (e : P ⊕ Q ≃ UpperPair W)
    (J : Matrix I I A) (C : Matrix I W A)
    (hJ : (J.map (algebraMap A F)).det ≠ 0)
    (x y : P → I ⊕ W) (c : P → A) (h2 : (2:F) ≠ 0) :
    ∃ q : A, algebraMap A F q = (J.map (algebraMap A F)).det^(Fintype.card W-1) *
      ((wedgeColumns (responseEmbedding (J.map (algebraMap A F))
        (C.map (algebraMap A F))) x y (fun p => algebraMap A F (c p))).submatrix
        (e ∘ Sum.inl) id).det := by
  apply integral_of_all_primeLocal
  intro p hp
  exact cleared_wedge_minor_local e (primeLocal p hp) (primeLocal_compare p hp)
    _ _ hJ (fun i j => primeLocal_map p hp (J i j))
    (fun i j => primeLocal_map p hp (C i j)) x y _
    (fun t => primeLocal_map p hp (c t)) h2

end UFD
end MMN.RandomizedQuartic
