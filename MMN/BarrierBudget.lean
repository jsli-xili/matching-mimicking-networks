/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TutteBarrier

/-!
# Barrier budget

Bounds the number of unreserved internal barrier vertices and converts this into a bound
on the number of repairs.
-/

namespace MMN
open scoped BigOperators

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Only terminal-free odd blocks need to be tracked. Each consumes at least
    one distinct fixed-matching endpoint in the internal barrier. A block
    with two or more crossings consumes an extra endpoint. -/
theorem single_cross_budget (S : Finset V) (good : Finset C)
    (cross : C → Finset V) (k : ℕ)
    (hsub : ∀ c ∈ good, cross c ⊆ S)
    (hdis : ∀ c ∈ good, ∀ d ∈ good, c ≠ d → Disjoint (cross c) (cross d))
    (hnonempty : ∀ c ∈ good, (cross c).Nonempty)
    (hbudget : S.card ≤ good.card + k) :
    S.card - (good.filter (fun c => (cross c).card = 1)).card ≤ 2*k := by
  classical
  let R := good.filter (fun c => (cross c).card = 1)
  let E := good.filter (fun c => (cross c).card ≠ 1)
  have hdis' : (good : Set C).PairwiseDisjoint cross := by
    intro c hc d hd hne
    exact hdis c hc d hd hne
  have hsum : (∑ c ∈ good, (cross c).card) ≤ S.card := by
    rw [← Finset.card_biUnion hdis']
    apply Finset.card_le_card
    intro x hx
    obtain ⟨c,hc,hx⟩ := Finset.mem_biUnion.mp hx
    exact hsub c hc hx
  have hpart : R.card + E.card = good.card :=
    Finset.card_filter_add_card_filter_not (s := good) (fun c => (cross c).card = 1)
  have hlocal : ∀ c ∈ good, 1 + (if (cross c).card ≠ 1 then 1 else 0) ≤ (cross c).card := by
    intro c hc
    have hp := Finset.card_pos.mpr (hnonempty c hc)
    by_cases h : (cross c).card = 1 <;> simp [h] <;> omega
  have htotal := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib] at htotal
  have hE : (∑ c ∈ good, if (cross c).card ≠ 1 then (1 : ℕ) else 0) = E.card := by
    rw [← Finset.sum_filter]
    simp [E]
  rw [hE] at htotal
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at htotal
  have hEcard : E.card ≤ k := by
    have h1 : good.card + E.card ≤ S.card := htotal.trans hsum
    omega
  have hS : S.card ≤ R.card + 2*k := by
    omega
  change S.card - R.card ≤ 2*k
  omega

/-- A general counting interface: reserve one distinct barrier endpoint for
    every single-cross block. Every other repairing pair can be charged to
    an unreserved endpoint. Only nonsingleton single-cross blocks need the
    compression bound. -/
theorem repair_count_from_reserved {P : Type*} [DecidableEq P]
    (repairs reserved : Finset P) (S : Finset V) (r k : ℕ)
    (hres : reserved.card ≤ (5*k).choose 2)
    (hex : (repairs \ reserved).card ≤ S.card - r)
    (hbudget : S.card - r ≤ 2*k) :
    repairs.card ≤ repairBound k := by
  have hc := Finset.card_le_card_sdiff_add_card (s := repairs) (t := reserved)
  unfold repairBound
  omega

end MMN
