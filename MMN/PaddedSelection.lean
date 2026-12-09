/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.PaddedCompression

/-!
# Two-stage padded selection

Proves the selection and scaling statements used to retain bounded component
contributions while preserving the boundary residual.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I U R W : Type*} [Field F] [IsAlgClosed F]
  [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype R] [DecidableEq R] [Fintype W] [LinearOrder W]

/-- Select boundary and root scales together while keeping the interior matrix fixed. -/
theorem padded_two_stage_selection (label : I → Option R) (J : Matrix I I F)
    (hz : ∀ i j, label i ≠ label j → J i j = 0)
    (B : Matrix I U F) (D : Matrix I R F) (H : Matrix U U F)
    (K : Matrix R U F) (E : Matrix U W F)
    (hJ : J.transpose = -J) (h2 : (2 : F) ≠ 0)
    (hD : ∀ i r, label i ≠ some r → D i r = 0) :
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
      let K' := paddedDirect label J α β B D K
      (E.transpose * (H + B.transpose * J * B) * E =
        E.transpose * (H + B'.transpose * J * B') * E) ∧
      K' + D'.transpose * J * B' = K + D.transpose * J * B ∧
      D'.transpose * J * D' = 0 ∧ D.transpose * J * D = 0 := by
  classical
  obtain ⟨S,hS,a,ha,he⟩ := select_padded_components label J hz B E H hJ h2
  refine ⟨S,hS,a,ha,he,?_,?_,?_⟩
  · exact paddedDirect_coupling label J hz _ _ B D K
  · exact weighted_single_root_zero label J hz D hJ h2 hD _
  · rw [componentRows_contribution_sum label J hz D D]
    simp only [single_root_contribution_zero label J D hJ h2 hD, Finset.sum_const_zero]

/-- The local legality of the direct correction: a retained component has
no correction at all, whereas an omitted component receives exactly its
old Schur contribution. The background also has no correction. -/
theorem padded_scale_coefficient (S : Finset R) (a : R → F)
    (ha : ∀ r ∈ S, a r ≠ 0) :
    let α : Option R → F := fun c => match c with
      | none => 1
      | some r => if r ∈ S then a r else 0
    let β : Option R → F := fun c => match c with
      | none => 1
      | some r => if r ∈ S then (a r)⁻¹ else 0
    (1 - β none * α none = 0) ∧
      ∀ r, 1 - β (some r) * α (some r) = if r ∈ S then 0 else 1 := by
  dsimp only
  constructor
  · simp
  · intro r
    by_cases hr : r ∈ S
    · simp [hr,inv_mul_cancel₀ (ha r hr)]
    · simp [hr]

/-- Invariance of the second-stage residual on arbitrary terminal restrictions follows from the congruence identity. -/
theorem residual_of_boundary_eq {Z : Type*}
    (L Q Q' : Matrix R R F) (P P' U₀ : Matrix R W F) (D D' : Matrix W W F)
    (h : (Matrix.fromRows ((L⁻¹).transpose * U₀) (1 : Matrix W W F)).transpose *
        Matrix.fromBlocks Q P (-P.transpose) D *
          Matrix.fromRows ((L⁻¹).transpose * U₀) (1 : Matrix W W F) =
      (Matrix.fromRows ((L⁻¹).transpose * U₀) (1 : Matrix W W F)).transpose *
        Matrix.fromBlocks Q' P' (-P'.transpose) D' *
          Matrix.fromRows ((L⁻¹).transpose * U₀) (1 : Matrix W W F)) (j : Z → W) :
    (residual L⁻¹ Q P U₀ D).submatrix j j =
      (residual L⁻¹ Q' P' U₀ D').submatrix j j := by
  rw [residual_eq_congruence,residual_eq_congruence,h]

end MMN
