/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticDifferential
import Mathlib.Tactic

/-! # Denominators of Schur response minors
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A finite set of scalars has a nonzero member dividing all the others
in any subring satisfying the valuation-ring comparison property. -/
theorem exists_minimal_divisor {B : Type*} [DecidableEq B] (R : Subring F)
    (cmp : ∀ a b : F, a ≠ 0 → b ≠ 0 → a/b ∈ R ∨ b/a ∈ R)
    (S : Finset B) (f : B → F) (hn : ∃ b ∈ S, f b ≠ 0) :
    ∃ b ∈ S, f b ≠ 0 ∧ ∀ a ∈ S, f a/f b ∈ R := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert x S hx ih =>
    by_cases hS : ∃ b ∈ S, f b ≠ 0
    · obtain ⟨b,hb,hbn,hdiv⟩ := ih hS
      by_cases hxn : f x = 0
      · refine ⟨b,Finset.mem_insert_of_mem hb,hbn,fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp [hxn]
        · exact hdiv a ha
      · rcases cmp (f x) (f b) hxn hbn with h | h
        · refine ⟨b,Finset.mem_insert_of_mem hb,hbn,fun a ha => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact h
          · exact hdiv a ha
        · refine ⟨x,Finset.mem_insert_self _ _,hxn,fun a ha => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | ha
          · simp [hxn]
          · have he : f a/f x = (f a/f b)*(f b/f x) := by
              field_simp [hxn,hbn]
            rw [he]
            exact R.mul_mem (hdiv a ha) h
    · have hzero (a : B) (ha : a ∈ S) : f a = 0 := by
        by_contra h
        exact hS ⟨a,ha,h⟩
      obtain ⟨b,hb,hbn⟩ := hn
      have hbx : b = x := (Finset.mem_insert.mp hb).resolve_right (fun h => hbn (hzero b h))
      subst b
      refine ⟨x,Finset.mem_insert_self _ _,hbn,fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [hbn]
      · simp [hzero a ha]

section Stacked
variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Stacking any K coordinate selection rows below the internal block
clears the determinant of the corresponding maximal response minor. -/
theorem stacked_det (J : Matrix I I F) (C : Matrix I W F)
    (L : Matrix W I F) (U : Matrix W W F) (hJ : J.det ≠ 0) :
    (Matrix.fromBlocks J C L U).det = J.det * (U - L * (J⁻¹ * C)).det := by
  let T : Matrix (I ⊕ W) (I ⊕ W) F := Matrix.fromBlocks 1 (-(J⁻¹ * C)) 0 1
  have ht : T.det = 1 := by simp [T]
  have hprod : Matrix.fromBlocks J C L U * T =
      Matrix.fromBlocks J 0 L (U - L * (J⁻¹ * C)) := by
    dsimp only [T]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), sub_eq_add_neg, add_comm]
  have h := congrArg Matrix.det hprod
  rw [Matrix.det_mul, ht, mul_one, Matrix.det_fromBlocks_zero₁₂] at h
  exact h

/-- The response embedding is integral in its terminal rows; in particular
there is always a nonzero maximal row minor, including K=0. -/
theorem response_terminal_minor (J : Matrix I I F) (C : Matrix I W F) :
    ((responseEmbedding J C).submatrix Sum.inr id).det = 1 := by
  have h : (responseEmbedding J C).submatrix Sum.inr id = (1 : Matrix W W F) := by
    ext i j
    rfl
  rw [h, Matrix.det_one]

end Stacked

section Cramer
variable {A W : Type*} [Fintype A] [Fintype W] [DecidableEq W]

/-- The determinant of a row-replaced maximal minor equals the Cramer
coordinate multiplied by the original determinant. -/
theorem row_replacement_det (V : Matrix A W F) (b : W → A) (a : A) (i : W)
    (hb : (V.submatrix b id).det ≠ 0) :
    (V.submatrix (Function.update b i a) id).det =
      (V * (V.submatrix b id)⁻¹) a i * (V.submatrix b id).det := by
  let M := V.submatrix b id
  let c : W → F := fun j => (V * M⁻¹) a j
  have hrow : (∑ j, c j • M j) = V a := by
    funext t
    have hh : (V * M⁻¹) * M = V := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hb), Matrix.mul_one]
    have h := congrFun (congrFun hh a) t
    simpa [Matrix.mul_apply, c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hreplace : V.submatrix (Function.update b i a) id = M.updateRow i (V a) := by
    ext j t
    by_cases h : j = i
    · subst j
      rw [Matrix.updateRow_self]
      simp [Matrix.submatrix]
    · rw [Matrix.updateRow_ne h]
      simp [M, Matrix.submatrix, Function.update_of_ne h]
  rw [hreplace, ← hrow, Matrix.det_updateRow_sum, smul_eq_mul]

/-- Cramer's rule plus the minimal-divisor choice gives a single row basis
in whose coordinates *all* rows lie in the local ring. -/
theorem integral_normalized_rows (R : Subring F) (V : Matrix A W F)
    (b : W → A) (hb : (V.submatrix b id).det ≠ 0)
    (hmin : ∀ q : W → A, (V.submatrix q id).det/(V.submatrix b id).det ∈ R) :
    ∀ a i, (V * (V.submatrix b id)⁻¹) a i ∈ R := by
  intro a i
  have h := hmin (Function.update b i a)
  rw [row_replacement_det V b a i hb] at h
  have he : ((V * (V.submatrix b id)⁻¹) a i * (V.submatrix b id).det) /
      (V.submatrix b id).det = (V * (V.submatrix b id)⁻¹) a i := by
    field_simp [hb]
  rwa [he] at h

/-- A square matrix with entries in a subring has determinant in that subring. -/
theorem det_mem_subring (R : Subring F) (M : Matrix W W F)
    (hM : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  let N : Matrix W W R := fun i j => ⟨M i j,hM i j⟩
  have h : (R.subtype.mapMatrix N) = M := by ext i j; rfl
  have he := R.subtype.map_det N
  rw [h] at he
  rw [← he]
  exact (N.det).property

end Cramer
end MMN.RandomizedQuartic
