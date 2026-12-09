/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionBridge

/-!
# Component elimination

Derives the zero-pattern and contribution identities that express component rows in the
boundary residual.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I W C : Type*} [Field F] [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype C] [DecidableEq C]

/-- A block mask, with the same ambient index type for every component. -/
noncomputable def componentMask (label : I → C) (c : C) : Matrix I I F :=
  Matrix.diagonal (fun i => if label i = c then 1 else 0)

/-- The inverse of an invertible block-diagonal matrix has the same zero pattern; the proof
    uses the commuting projections onto its blocks. -/
theorem inverse_preserves_component_zeros (A : Matrix I I F) (label : I → C)
    (hA : A.det ≠ 0) (hz : ∀ i j, label i ≠ label j → A i j = 0) :
    ∀ i j, label i ≠ label j → A⁻¹ i j = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hA
  have hAI := Matrix.mul_nonsing_inv A hu
  have hIA := Matrix.nonsing_inv_mul A hu
  have hcomm (c : C) : componentMask label c * A = A * componentMask label c := by
    ext i j
    simp only [componentMask, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : label i = c <;> by_cases hj : label j = c <;> simp [hi,hj]
    · exact hz i j (fun h => hj (h ▸ hi))
    · exact (hz i j (fun h => hi (h.symm ▸ hj))).symm
  intro i j hij
  let E : Matrix I I F := componentMask label (label i)
  have hc : E * A = A * E := hcomm _
  have hleft : A⁻¹ * (E * A) = E := by
    rw [hc, ← Matrix.mul_assoc, hIA, Matrix.one_mul]
  have hinv : A⁻¹ * E = E * A⁻¹ := by
    calc
      A⁻¹ * E = A⁻¹ * (E * (A * A⁻¹)) := by rw [hAI, Matrix.mul_one]
      _ = (A⁻¹ * (E * A)) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = E * A⁻¹ := by rw [hleft]
  have h := congrFun (congrFun hinv i) j
  simpa [E, componentMask, Matrix.diagonal_mul, Matrix.mul_diagonal, hij.symm] using h.symm

/-- Mask rows by a component, without changing the row type. -/
noncomputable def componentRows (label : I → C) (c : C) (B : Matrix I W F) : Matrix I W F :=
  fun i j => if label i = c then B i j else 0

theorem componentRows_sum (label : I → C) (B : Matrix I W F) :
    (∑ c, componentRows label c B) = B := by
  classical
  ext i j
  simp only [Matrix.sum_apply, componentRows]
  rw [Finset.sum_eq_single (label i)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- Two different component row masks have zero mixed contribution. -/
theorem componentRows_cross_zero {Z : Type*} [Fintype Z] (label : I → C) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (B : Matrix I W F) (D : Matrix I Z F) {c d : C} (hcd : c ≠ d) :
    (componentRows label c B).transpose * J * componentRows label d D = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, componentRows, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : label j = d
  · simp only [hj, if_true]
    have hsum : (∑ i, (if label i = c then B i a else 0) * J i j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : label i = c
      · have hne : label i ≠ label j := by simpa [hi,hj] using hcd
        simp [hi,hz i j hne]
      · simp [hi]
    rw [hsum,zero_mul]
  · simp [hj]

/-- The Schur contributions add over the components of the block decomposition. -/
theorem componentRows_contribution_sum {Z : Type*} [Fintype Z] (label : I → C) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (B : Matrix I W F) (D : Matrix I Z F) :
    B.transpose * J * D =
      ∑ c, (componentRows label c B).transpose * J * componentRows label c D := by
  classical
  calc
    B.transpose * J * D = (∑ c, componentRows label c B).transpose * J *
        (∑ d, componentRows label d D) := by rw [componentRows_sum, componentRows_sum]
    _ = ∑ c, ∑ d, (componentRows label c B).transpose * J * componentRows label d D := by
      rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Matrix.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_eq_single c]
      · intro d _ hd
        exact componentRows_cross_zero label J hz B D hd.symm
      · simp

/-- The square scaling formula holds even for a coefficient of zero, provided
only the boundary block is scaled. The root coupling of a discarded block
is instead stored as a direct entry (see padded_root_coupling below). -/
theorem padded_boundary_contribution (J : Matrix I I F) (B : Matrix I W F) (a : F) :
    (a • B).transpose * J * (a • B) = a^2 • (B.transpose * J * B) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

/-- Keep the Schur root-to-boundary coupling unchanged: when a component is
omitted, disconnect its interior and put the old coupling on the root edge.
For retained components use the reciprocal root scaling. This eliminates
all changing-index inverse calculations for omitted blocks. -/
theorem padded_root_coupling {R : Type*} (J : Matrix I I F) (B : Matrix I W F)
    (C₀ : Matrix I R F) (D : Matrix R W F) (keep : Prop) [Decidable keep]
    (a : F) (ha : keep → a ≠ 0) :
    (if keep then D else D + C₀.transpose * J * B) +
      (if keep then a⁻¹ • C₀ else 0).transpose * J * (if keep then a • B else 0) =
      D + C₀.transpose * J * B := by
  by_cases hk : keep
  · simp only [hk,if_true]
    rw [(component_scaling J B C₀ a (ha hk)).2]
  · simp [hk]

end MMN
