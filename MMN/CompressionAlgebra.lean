/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Rank
import MMN.Schur
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates for skew-symmetric matrices

Defines upper-triangular coordinates and a basis for the space of skew-symmetric
matrices used in the rank argument.
-/

namespace MMN

open scoped BigOperators

variable {F W C : Type*} [Field F] [Fintype W] [LinearOrder W]

/-- The entries strictly above the diagonal give coordinates for skew-symmetric
    matrices in characteristic different from two. -/
def upperCoordinates (A : Matrix W W F) : UpperPair W → F :=
  fun p => A p.val.1 p.val.2

noncomputable def skewFromUpper (z : UpperPair W → F) : Matrix W W F :=
  fun i j => if h : i < j then z ⟨(i,j),h⟩
    else if h' : j < i then -z ⟨(j,i),h'⟩ else 0

noncomputable def skewFromUpperLinear : (UpperPair W → F) →ₗ[F] Matrix W W F where
  toFun := skewFromUpper
  map_add' := by
    intro x y
    ext i j
    by_cases hij : i < j <;> by_cases hji : j < i <;>
      simp [skewFromUpper, hij, hji] <;> ac_rfl
  map_smul' := by
    intro a x
    ext i j
    by_cases hij : i < j <;> by_cases hji : j < i <;>
      simp [skewFromUpper, hij, hji, smul_neg]

/-- In characteristic different from 2, skew-symmetry determines the entire
    matrix from its upper triangle. -/
theorem skewFromUpper_upperCoordinates (A : Matrix W W F)
    (h2 : (2 : F) ≠ 0) (hA : A.transpose = -A) :
    skewFromUpper (upperCoordinates A) = A := by
  ext i j
  have hs (i j : W) : A j i = -A i j := by
    exact congrFun (congrFun hA i) j
  rcases lt_trichotomy i j with hij | heq | hji
  · simp [skewFromUpper, upperCoordinates, hij]
  · subst j
    have hz : A i i = 0 := by
      have hd := hs i i
      have ht : 2 * A i i = 0 := by linear_combination hd
      exact (mul_eq_zero.mp ht).resolve_left h2
    simp [skewFromUpper, hz]
  · simp [skewFromUpper, upperCoordinates, not_lt_of_gt hji, hji, hs i j]

/-- Over a field of characteristic different from two, the sum of a finite family of skew-
    symmetric matrices on `W` is a linear combination of at most `(|W| choose 2)` members
    of that family. -/
theorem skew_component_basis [Fintype C] (A : C → Matrix W W F)
    (h2 : (2 : F) ≠ 0) (hA : ∀ c, (A c).transpose = -A c) :
    ∃ B : Finset C, B.card ≤ (Fintype.card W).choose 2 ∧
      ∃ a : C → F, (∑ c, A c) = ∑ c ∈ B, a c • A c := by
  classical
  let v : C → UpperPair W → F := fun c => upperCoordinates (A c)
  obtain ⟨B, hB, hs⟩ := small_spanning_subfamily (F := F) v
  choose coeff hc using hs
  have hrec (c : C) : skewFromUpperLinear (F := F) (W := W) (v c) = A c :=
    skewFromUpper_upperCoordinates (A c) h2 (hA c)
  have hmat (c : C) : (∑ b ∈ B, coeff c b • A b) = A c := by
    have h := congrArg (skewFromUpperLinear (F := F) (W := W)) (hc c)
    simpa only [map_sum, map_smul, hrec] using h
  refine ⟨B, ?_, fun b => ∑ c, coeff c b, ?_⟩
  · exact (by simpa using hB : B.card ≤ Fintype.card (UpperPair W)).trans
      (card_upperPair_le W)
  · calc
      (∑ c, A c) = ∑ c, ∑ b ∈ B, coeff c b • A b := by
        apply Finset.sum_congr rfl
        intro c _
        exact (hmat c).symm
      _ = ∑ b ∈ B, ∑ c, coeff c b • A b := Finset.sum_comm
      _ = ∑ b ∈ B, (∑ c, coeff c b) • A b := by
        simp only [Finset.sum_smul]

end MMN
