/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TwoStageMatrix

/-!
# State transfer for padded matrices

Establishes row-selection identities connecting the full padded matrix to its restricted
boundary matrix.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I R W : Type*} [Field F] [IsAlgClosed F]
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype W] [LinearOrder W]

/-- One selection and one concrete padded matrix work for every optional state.
The returned scale functions are exactly those used in its entries. -/
theorem select_full_padded_matrix (label : I → Option R)
    (A : Matrix I I F) (B : Matrix I (R ⊕ W) F) (D : Matrix I R F)
    (H : Matrix (R ⊕ W) (R ⊕ W) F) (K : Matrix R (R ⊕ W) F)
    (hA : A.det ≠ 0) (hsk : A.transpose = -A) (hH : H.transpose = -H)
    (hz : ∀ i j, label i ≠ label j → A i j = 0)
    (hD : ∀ i r, label i ≠ some r → D i r = 0)
    (h2 : (2 : F) ≠ 0) (hL : (rootL (K + D.transpose * A⁻¹ * B)).det ≠ 0) :
    ∃ S : Finset R, S.card ≤ (Fintype.card W).choose 2 ∧
      ∃ a : R → F, (∀ r ∈ S, a r ≠ 0) ∧
      let α : Option R → F := fun c => match c with
        | none => 1
        | some r => if r ∈ S then a r else 0
      let β : Option R → F := fun c => match c with
        | none => 1
        | some r => if r ∈ S then (a r)⁻¹ else 0
      let B' := weightedRows label α B
      let D' := weightedRows label β D
      let K' := paddedDirect label A⁻¹ α β B D K
      (fullPaddedMatrix A B' D' H K').transpose = -fullPaddedMatrix A B' D' H K' ∧
      ∀ (Z : Type*) [Fintype Z] [DecidableEq Z] (j : Z → W),
        let e := paddedStateMap (I := I) (R := R) j
        ((fullPaddedMatrix A B D H K).submatrix e e).det ≠ 0 ↔
        ((fullPaddedMatrix A B' D' H K').submatrix e e).det ≠ 0 := by
  classical
  let J := A⁻¹
  let E := Matrix.fromRows (((rootL (K + D.transpose * J * B))⁻¹).transpose *
    rootU (K + D.transpose * J * B)) (1 : Matrix W W F)
  have hJ : J.transpose = -J := transpose_inv_of_skew A hA hsk
  have hzJ : ∀ i j, label i ≠ label j → J i j = 0 :=
    inverse_preserves_component_zeros A label hA hz
  obtain ⟨S,hS,a,ha,hres,hcross,hzero',hzero⟩ :=
    padded_two_stage_selection label J hzJ B D H K E hJ h2 hD
  refine ⟨S,hS,a,ha,?_⟩
  dsimp only at hres hcross hzero' hzero ⊢
  let α : Option R → F := fun c => match c with
    | none => 1
    | some r => if r ∈ S then a r else 0
  let β : Option R → F := fun c => match c with
    | none => 1
    | some r => if r ∈ S then (a r)⁻¹ else 0
  let B' := weightedRows label α B
  let D' := weightedRows label β D
  let K' := paddedDirect label J α β B D K
  change (fullPaddedMatrix A B' D' H K').transpose = -fullPaddedMatrix A B' D' H K' ∧ _
  refine ⟨fullPaddedMatrix_skew A B' D' H K' hsk hH,?_⟩
  have hc : K' + D'.transpose * A⁻¹ * B' = K + D.transpose * A⁻¹ * B := hcross
  have hL' : (rootL (K' + D'.transpose * A⁻¹ * B')).det ≠ 0 := by rw [hc]; exact hL
  have hr : pushedResidual (H + B.transpose * A⁻¹ * B) (K + D.transpose * A⁻¹ * B) =
      pushedResidual (H + B'.transpose * A⁻¹ * B') (K' + D'.transpose * A⁻¹ * B') := by
    rw [hc]
    exact hres
  intro Z _ _ j
  change ((fullPaddedMatrix A B D H K).submatrix _ _).det ≠ 0 ↔
    ((fullPaddedMatrix A B' D' H K').submatrix _ _).det ≠ 0
  rw [fullPadded_state_iff A B D H K hA hsk hH hzero hL j,
    fullPadded_state_iff A B' D' H K' hA hsk hH hzero' hL' j, hr]

/-- A direct correction in row r only uses the interior of block r. This
is the exact local expression for the new root-to-boundary entry. -/
theorem paddedDirect_row (label : I → Option R) (J : Matrix I I F)
    (α β : Option R → F) (B : Matrix I (R ⊕ W) F) (D : Matrix I R F)
    (K : Matrix R (R ⊕ W) F)
    (hD : ∀ i r, label i ≠ some r → D i r = 0) (r : R) (w : R ⊕ W) :
    paddedDirect label J α β B D K r w = K r w +
      (1 - β (some r) * α (some r)) *
        ((componentRows label (some r) D).transpose * J * componentRows label (some r) B) r w := by
  classical
  unfold paddedDirect
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single (some r)]
  · intro c _ hcr
    have hcol (i : I) : componentRows label c D i r = 0 := by
      by_cases hi : label i = c
      · simp [componentRows,hi,hD i r (fun h => hcr (hi.symm.trans h))]
      · simp [componentRows,hi]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, zero_mul,
      Finset.sum_const_zero, zero_mul, mul_zero]
  · simp

end MMN
