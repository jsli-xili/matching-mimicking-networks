/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.NormalizedCounting
import MMN.MatchingQuery

/-!
# Repair search

Defines the repair oracle and a finite search procedure, with soundness and completeness
relative to the stored witness family.
-/

namespace MMN

variable {k p : ℕ}

/-- Each Boolean test is one decision on a bypass graph with its pair omitted. -/
abbrev RepairOracle (k p : ℕ) := Finset (Fin k) → Fin p → Bool

def countRepairs (test : RepairOracle k p) (X : Finset (Fin k)) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun f => test X f = true)).card

structure RepairSearchResult (k : ℕ) where
  state : Option (Finset (Fin k))
  calls : ℕ

/-- Test saved states in list order, stopping at the first sufficient repair count. -/
def searchRepairs (test : RepairOracle k p) (threshold : ℕ)
    (xs : List (Finset (Fin k))) : RepairSearchResult k :=
  let R := firstSuccess (fun X => decide (threshold < countRepairs test X)) xs
  ⟨R.value, R.tests * p⟩

theorem searchRepairs_sound (test : RepairOracle k p) (threshold : ℕ)
    (xs : List (Finset (Fin k))) (X : Finset (Fin k))
    (h : (searchRepairs test threshold xs).state = some X) :
    X ∈ xs ∧ threshold < countRepairs test X := by
  obtain ⟨hm, ht⟩ := firstSuccess_sound (fun Y => decide (threshold < countRepairs test Y)) xs X h
  exact ⟨hm, decide_eq_true_eq.mp ht⟩

theorem searchRepairs_none_iff (test : RepairOracle k p) (threshold : ℕ)
    (xs : List (Finset (Fin k))) :
    (searchRepairs test threshold xs).state = none ↔
      ∀ X ∈ xs, countRepairs test X ≤ threshold := by
  unfold searchRepairs
  change (firstSuccess (fun X => decide (threshold < countRepairs test X)) xs).value = none ↔ _
  rw [firstSuccess_none_iff]
  simp [not_lt]

theorem searchRepairs_calls_le (test : RepairOracle k p) (threshold : ℕ)
    (xs : List (Finset (Fin k))) :
    (searchRepairs test threshold xs).calls ≤ xs.length * p :=
  Nat.mul_le_mul_right p
    (firstSuccess_tests_le (fun X => decide (threshold < countRepairs test X)) xs)

/-- Correctness of a decision oracle for bypass repairs of the given pairing. -/
def RepairOracleCorrect {n : ℕ} (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n) (test : RepairOracle k p) : Prop :=
  ∀ X f, test X f = true ↔
    MatchingOn (bypass G (.inr (e (f,false))) (.inr (e (f,true))))
      (retained X ∩ away (.inr (e (f,false))) (.inr (e (f,true))))

theorem countRepairs_eq_card {n : ℕ} (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n) (test : RepairOracle k p)
    (h : RepairOracleCorrect G e test) (X : Finset (Fin k)) :
    countRepairs test X = (bypassRepairSet G e X).card := by
  classical
  unfold countRepairs bypassRepairSet
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h X f

/-- Both state tests and bypass tests can use the same perfect matching routine. -/
def repairOracleOf {n : ℕ} (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (e : Fin p × Bool ≃ Fin n) : RepairOracle k p :=
  fun X f =>
    let u : Vertex k n := .inr (e (f,false))
    let v : Vertex k n := .inr (e (f,true))
    oracle (bypassGraph G u v) (bypassVertices X u v)

theorem repairOracleOf_correct {n : ℕ} (oracle : MatchingOracle k n)
    (h : MatchingOracleCorrect oracle) (G : EdgeListGraph k n)
    (e : Fin p × Bool ≃ Fin n) : RepairOracleCorrect G.toGraph e (repairOracleOf oracle G e) := by
  intro X f
  change oracle (bypassGraph G (.inr (e (f,false))) (.inr (e (f,true))))
    (bypassVertices X (.inr (e (f,false))) (.inr (e (f,true)))) = true ↔ _
  rw [h, toGraph_bypassGraph, coe_bypassVertices]

end MMN
