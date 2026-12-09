/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Weighted odd cuts

For a symmetric edge weight, the sum of the degrees in a set counts each
internal edge twice. Disjoint sets with no edges between them can charge
their cut weights to the degrees of their common exterior neighbors.
-/

namespace MMN

open scoped BigOperators Classical

variable {V C : Type*} [Fintype V] [DecidableEq V]

/-- The sum of weights incident to a vertex. -/
def weightedDegree (w : V → V → ℕ) (x : V) : ℕ := ∑ y, w x y

/-- The cut weight, with each edge oriented out of the set. -/
def cutWeight (w : V → V → ℕ) (D : Finset V) : ℕ :=
  ∑ x ∈ D, ∑ y ∈ Finset.univ \ D, w x y

theorem sum_weightedDegree (w : V → V → ℕ) (D : Finset V) :
    ∑ x ∈ D, weightedDegree w x =
      cutWeight w D + ∑ x ∈ D, ∑ y ∈ D, w x y := by
  unfold cutWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.sum_sdiff (Finset.subset_univ D)).symm

omit [Fintype V] in
private theorem internal_weight_even (w : V → V → ℕ) (hsym : ∀ x y, w x y = w y x)
    (hdiag : ∀ x, w x x = 0) (D : Finset V) :
    Even (∑ x ∈ D, ∑ y ∈ D, w x y) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hdiag a, zero_add]
    simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib]
    have h : (∑ x ∈ D, w x a) = ∑ x ∈ D, w a x :=
      Finset.sum_congr rfl (fun x _ => hsym x a)
    rw [h]
    obtain ⟨b, hb⟩ := ih
    exact ⟨(∑ x ∈ D, w a x) + b, by omega⟩

/-- An even degree sum implies an even cut weight. -/
theorem cutWeight_even (w : V → V → ℕ) (hsym : ∀ x y, w x y = w y x)
    (hdiag : ∀ x, w x x = 0) (D : Finset V)
    (hdeg : Even (∑ x ∈ D, weightedDegree w x)) : Even (cutWeight w D) := by
  obtain ⟨a, ha⟩ := hdeg
  obtain ⟨b, hb⟩ := internal_weight_even w hsym hdiag D
  rw [sum_weightedDegree, hb] at ha
  exact ⟨a - b, by omega⟩

/-- Charge disjoint cuts to a common set of exterior neighbors. -/
theorem sum_cutWeight_le (w : V → V → ℕ) (hsym : ∀ x y, w x y = w y x)
    (s : Finset C) (D : C → Finset V) (A : Finset V)
    (hdis : (s : Set C).PairwiseDisjoint D)
    (hout : ∀ c ∈ s, ∀ x ∈ D c, ∀ y, y ∉ D c → y ∉ A → w x y = 0) :
    ∑ c ∈ s, cutWeight w (D c) ≤ ∑ y ∈ A, weightedDegree w y := by
  classical
  have hlocal (c : C) (hc : c ∈ s) (x : V) (hx : x ∈ D c) :
      (∑ y ∈ Finset.univ \ D c, w x y) ≤ ∑ y ∈ A, w x y := by
    calc
      _ = ∑ y ∈ (Finset.univ \ D c) ∩ A, w x y := by
        symm
        apply Finset.sum_subset (Finset.inter_subset_left)
        intro y hy hny
        exact hout c hc x hx y (Finset.mem_sdiff.mp hy).2
          (fun h => hny (Finset.mem_inter.mpr ⟨hy, h⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)
  calc
    _ ≤ ∑ c ∈ s, ∑ x ∈ D c, ∑ y ∈ A, w x y :=
      Finset.sum_le_sum (fun c hc => Finset.sum_le_sum (hlocal c hc))
    _ = ∑ x ∈ s.biUnion D, ∑ y ∈ A, w x y := (Finset.sum_biUnion hdis).symm
    _ = ∑ y ∈ A, ∑ x ∈ s.biUnion D, w y x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hsym x y
    _ ≤ _ := Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end MMN
