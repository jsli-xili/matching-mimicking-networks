/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.PaddedStateTransfer
import MMN.BarrierRepair

/-!
# Root witnesses in the padded layout

Relates determinant nonvanishing to a root choice and extracts matching witnesses for
odd blocks.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I R W : Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype W] [DecidableEq W] [LinearOrder W]

/-- Nonsingularity on the mandatory vertices implies invertibility of the root-coupling
    matrix. -/
def paddedMandatoryMap : (I ⊕ (R ⊕ R)) → (I ⊕ ((R ⊕ W) ⊕ R))
  | .inl i => .inl i
  | .inr (.inl r) => .inr (.inl (.inl r))
  | .inr (.inr r) => .inr (.inr r)

theorem rootL_of_mandatory_det (A : Matrix I I F) (B : Matrix I (R ⊕ W) F)
    (D : Matrix I R F) (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hA : A.det ≠ 0) (hsk : A.transpose = -A)
    (hz : D.transpose * A⁻¹ * D = 0)
    (hm : ((fullPaddedMatrix A B D H K).submatrix paddedMandatoryMap paddedMandatoryMap).det ≠ 0) :
    (rootL (K + D.transpose * A⁻¹ * B)).det ≠ 0 := by
  let g : R ⊕ R → (R ⊕ W) ⊕ R := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let C := Matrix.fromCols B D
  let T := Matrix.fromBlocks H (-K.transpose) K 0
  have hshape : (fullPaddedMatrix A B D H K).submatrix paddedMandatoryMap paddedMandatoryMap =
      Matrix.fromBlocks A (C.submatrix id g) (-(C.submatrix id g).transpose) (T.submatrix g g) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      simp [fullPaddedMatrix, paddedMandatoryMap, g, C, T]
  rw [hshape, det_ne_zero_skewSchur_iff _ _ _ hA, ← skewSchur_submatrix,
    first_padded_elimination A B D H K hA hsk hz] at hm
  let H₁ := H + B.transpose * A⁻¹ * B
  let K₁ := K + D.transpose * A⁻¹ * B
  have he : (firstPaddedMatrix H₁ K₁).submatrix g g =
      balancedBlock (H₁.submatrix Sum.inl Sum.inl) (rootL K₁) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · change K₁ i (.inl j) = -(-K₁ i (.inl j))
      exact (neg_neg _).symm
    · rfl
  change ((firstPaddedMatrix H₁ K₁).submatrix g g).det ≠ 0 at hm
  rw [he] at hm
  exact (balancedBlock_det_ne_zero_iff _ _).mp hm

/-- Only the block of r contributes to the r-th root row of Dᵀ J B. -/
theorem rootRow_contribution (label : I → Option R) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (B : Matrix I (R ⊕ W) F) (D : Matrix I R F)
    (hD : ∀ i r, label i ≠ some r → D i r = 0) (r : R) (w : R ⊕ W) :
    (D.transpose * J * B) r w =
      ((componentRows label (some r) D).transpose * J * componentRows label (some r) B) r w := by
  classical
  rw [componentRows_contribution_sum label J hz D B, Matrix.sum_apply,
    Finset.sum_eq_single (some r)]
  · intro c _ hcr
    have hc (i : I) : componentRows label c D i r = 0 := by
      by_cases hi : label i = c
      · simp [componentRows,hi,hD i r (fun h => hcr (hi.symm.trans h))]
      · simp [componentRows,hi]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hc, zero_mul, Finset.sum_const_zero]
  · simp

/-- The omitted root receives exactly the original first Schur entry, while
 a retained root receives precisely its original direct entry. -/
theorem padded_root_entries (label : I → Option R) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (α β : Option R → F) (B : Matrix I (R ⊕ W) F) (D : Matrix I R F)
    (K : Matrix R (R ⊕ W) F) (hD : ∀ i r, label i ≠ some r → D i r = 0)
    (r : R) (w : R ⊕ W) :
    (β (some r) * α (some r) = 0 →
        paddedDirect label J α β B D K r w = (K + D.transpose * J * B) r w) ∧
    (β (some r) * α (some r) = 1 →
        paddedDirect label J α β B D K r w = K r w) := by
  rw [paddedDirect_row label J α β B D K hD r w,
    ← rootRow_contribution label J hz B D hD r w]
  constructor <;> intro h <;> simp [h,Matrix.add_apply]

/-- An odd block must have a matching edge to its exterior. If w is the
    sole possible exit, that edge matches w to a vertex of the block, and
    the remaining block vertices are matched internally. -/
theorem matchingOn_odd_block_plus_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) (C : Finset V) (w : V)
    (hC : (C : Set V) ⊆ S) (hw : w ∈ S) (hodd : Odd C.card)
    (hclosed : ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C ∨ y = w)
    (hM : MatchingOn G S) : MatchingOn G ((C : Set V) ∪ {w}) := by
  obtain ⟨f,hf,hm⟩ := hM
  obtain ⟨x,hx,hout⟩ := odd_block_has_exit G S C hC hodd f hf hm
  have hxw : f x = w := (hclosed x hx (f x) (hm x (hC hx)).2 (hm x (hC hx)).1).resolve_left hout
  have hmate : f w = x := by rw [← hxw,hf]
  refine ⟨f,hf,?_⟩
  intro y hy
  rcases hy with hy | hy
  · have h := hm y (hC hy)
    exact ⟨h.1,hclosed y hy (f y) h.2 h.1⟩
  · have he : y = w := hy
    subst y
    exact ⟨(hm w hw).1,Or.inl (by rw [hmate]; exact hx)⟩

end MMN
