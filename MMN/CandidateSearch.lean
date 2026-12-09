/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CandidateGraph
import MMN.StateSearch

/-!
# Candidate search

Defines matching-oracle families and state-cap conditions used by the deterministic
construction.
-/

open scoped symmDiff

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

abbrev GraphWithSize (k : ℕ) := Σ n : ℕ, EdgeListGraph k n
abbrev MatchingOracleFamily (k : ℕ) := (n : ℕ) → MatchingOracle k n

def MatchingOracleFamilyCorrect (oracle : MatchingOracleFamily k) : Prop :=
  ∀ n, MatchingOracleCorrect (oracle n)

/-- An upper bound on feasible state cardinalities in the requested coordinates. -/
def StateCap (G : EdgeListGraph k n) (Y : Finset (Fin k)) (b : ℕ) : Prop :=
  ∀ Z : Finset (Fin k), Feasible G.toGraph (Z ∆ Y) → Z.card ≤ b

theorem StateCap.ofEquivalent {m : ℕ} {G : EdgeListGraph k n} {H : EdgeListGraph k m}
    {Y : Finset (Fin k)} {b : ℕ} (h : StateCap G Y b) (he : Equivalent G.toGraph H.toGraph) :
    StateCap H Y b := fun Z hz => h Z ((he _).mpr hz)

structure RootSearchResult (k : ℕ) where
  next : Option (GraphWithSize k)
  calls : ℕ

/-- A root candidate must retain the terminal labels and remove at least two internal
    vertices. -/
def rootCandidateValid (D : Finset (Vertex k n)) (r : Vertex k n) : Bool :=
  decide (r ∈ D ∧ D ⊆ retainedVertices (∅ : Finset (Fin k)) ∧ (rootKeep D r).card + 2 ≤ n)

theorem rootCandidateValid_iff (D : Finset (Vertex k n)) (r : Vertex k n) :
    rootCandidateValid D r = true ↔
      r ∈ D ∧ (D : Set (Vertex k n)) ⊆ retained ∅ ∧ (rootKeep D r).card + 2 ≤ n := by
  simp only [rootCandidateValid,decide_eq_true_eq]
  constructor
  · rintro ⟨hr,hD,hsize⟩
    exact ⟨hr,fun x hx => (mem_retainedVertices ∅ x).mp (hD hx),hsize⟩
  · rintro ⟨hr,hD,hsize⟩
    exact ⟨hr,fun x hx => (mem_retainedVertices ∅ x).mpr (hD hx),hsize⟩

def compareGraphs (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    {m : ℕ} (H : EdgeListGraph k m) (Y : Finset (Fin k)) (b : ℕ) : StateSearchResult (Fin k) :=
  compareStates (stateOracleOf (oracle n) G) (stateOracleOf (oracle m) H)
    (List.ofFn (fun t : Fin k => t)) Y b

/-- Under the original state cap, bounded comparison decides equivalence for a
    candidate whose feasible states form a subset of the original family. -/
theorem compareGraphs_exact (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) {m : ℕ} (H : EdgeListGraph k m) (Y : Finset (Fin k)) (b : ℕ)
    (hcap : StateCap G Y b) (hsub : ∀ X, Feasible H.toGraph X → Feasible G.toGraph X) :
    (compareGraphs oracle G H Y b).witness = none ↔ Equivalent G.toGraph H.toGraph := by
  have hG := stateOracleOf_correct (oracle n) (hok n)
  have hH := stateOracleOf_correct (oracle m) (hok m)
  have hout (Z : Finset (Fin k)) (hz : b < Z.card) :
      stateOracleOf (oracle n) G (Z ∆ Y) = stateOracleOf (oracle m) H (Z ∆ Y) := by
    have h₁ : ¬ Feasible G.toGraph (Z ∆ Y) := fun h => (not_le_of_gt hz) (hcap Z h)
    have h₂ : ¬ Feasible H.toGraph (Z ∆ Y) := fun h => h₁ (hsub _ h)
    cases hleft : stateOracleOf (oracle n) G (Z ∆ Y) <;>
      cases hright : stateOracleOf (oracle m) H (Z ∆ Y)
    · rfl
    · exact False.elim (h₂ ((hH _ _).mp hright))
    · exact False.elim (h₁ ((hG _ _).mp hleft))
    · exact False.elim (h₁ ((hG _ _).mp hleft))
  unfold compareGraphs
  rw [compareStates_exact _ _ _ _ _ (fun t => by simp [List.mem_ofFn]) hout]
  constructor
  · intro he X
    rw [← hG G X,← hH H X,he X]
  · intro he X
    have hh := (hG G X).trans ((he X).trans (hH H X).symm)
    cases hleft : stateOracleOf (oracle n) G X <;>
      cases hright : stateOracleOf (oracle m) H X <;> simp [hleft,hright] at hh ⊢

theorem compareGraphs_tests_le (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    {m : ℕ} (H : EdgeListGraph k m) (Y : Finset (Fin k)) (b : ℕ) :
    (compareGraphs oracle G H Y b).tests ≤ stateLeaves k b := by
  simpa only [compareGraphs,compareStates,List.length_ofFn] using
    searchStates_tests_le (fun Z => stateOracleOf (oracle n) G (Z ∆ Y) !=
      stateOracleOf (oracle m) H (Z ∆ Y)) (List.ofFn (fun t : Fin k => t)) b ∅

/-- Materialize one compact candidate and compare its feasible states by bounded search. -/
def tryRootCandidate (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (D : Finset (Vertex k n)) (r : Vertex k n) : RootSearchResult k :=
  if rootCandidateValid D r then
    let H := materializeRoot (oracle n) G D r
    let C := compareGraphs oracle G H Y b
    let calls := (rootQueryVertices D).length + 2*C.tests
    match C.witness with
    | none => ⟨some ⟨_,H⟩,calls⟩
    | some _ => ⟨none,calls⟩
  else ⟨none,0⟩

private theorem tryRootCandidate_spec (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (hcap : StateCap G Y b)
    (D : Finset (Vertex k n)) (r : Vertex k n) (H : GraphWithSize k)
    (h : (tryRootCandidate oracle G Y b D r).next = some H) :
    H.1 + 2 ≤ n ∧ Equivalent G.toGraph H.2.toGraph := by
  by_cases hv : rootCandidateValid D r = true
  · obtain ⟨hr,hD,hsize⟩ := (rootCandidateValid_iff D r).mp hv
    let K := materializeRoot (oracle n) G D r
    cases hc : (compareGraphs oracle G K Y b).witness with
    | none =>
      have he : (⟨_,K⟩ : GraphWithSize k) = H := by
        simpa [tryRootCandidate,hv,K,hc] using h
      subst H
      exact ⟨hsize,(compareGraphs_exact oracle hok G K Y b hcap
        (fun X => feasible_of_materializeRoot (oracle n) (hok n) G D r hr hD X)).mp hc⟩
    | some X => simp [tryRootCandidate,hv,K,hc] at h
  · simp [tryRootCandidate,hv] at h

private theorem tryRootCandidate_accept (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (hcap : StateCap G Y b)
    (D : Finset (Vertex k n)) (r : Vertex k n) (hv : rootCandidateValid D r = true)
    (he : Equivalent G.toGraph (materializeRoot (oracle n) G D r).toGraph) :
    (tryRootCandidate oracle G Y b D r).next = some ⟨_,materializeRoot (oracle n) G D r⟩ := by
  obtain ⟨hr,hD,_⟩ := (rootCandidateValid_iff D r).mp hv
  have hc := (compareGraphs_exact oracle hok G _ Y b hcap
    (fun X => feasible_of_materializeRoot (oracle n) (hok n) G D r hr hD X)).mpr he
  simp [tryRootCandidate,hv,hc]

theorem tryRootCandidate_calls_le (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (D : Finset (Vertex k n)) (r : Vertex k n) :
    (tryRootCandidate oracle G Y b D r).calls ≤ k+n+2*stateLeaves k b := by
  by_cases hv : rootCandidateValid D r = true
  · have h := Nat.add_le_add (rootQueryVertices_length_le D)
      (Nat.mul_le_mul_left 2 (compareGraphs_tests_le oracle G (materializeRoot (oracle n) G D r) Y b))
    cases hc : (compareGraphs oracle G (materializeRoot (oracle n) G D r) Y b).witness <;>
      simpa [tryRootCandidate,hv,hc] using h
  · simp [tryRootCandidate,hv]

/-- Return the first accepted candidate; previous candidates are discarded. -/
def searchRootCandidates (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) : List (Finset (Vertex k n) × Vertex k n) → RootSearchResult k
  | [] => ⟨none,0⟩
  | (D,r) :: cs =>
    let A := tryRootCandidate oracle G Y b D r
    match A.next with
    | some _ => A
    | none =>
      let R := searchRootCandidates oracle G Y b cs
      ⟨R.next,A.calls+R.calls⟩

theorem searchRootCandidates_spec (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (hcap : StateCap G Y b)
    (cs : List (Finset (Vertex k n) × Vertex k n)) (H : GraphWithSize k)
    (h : (searchRootCandidates oracle G Y b cs).next = some H) :
    H.1+2 ≤ n ∧ Equivalent G.toGraph H.2.toGraph := by
  induction cs with
  | nil => simp [searchRootCandidates] at h
  | cons c cs ih =>
    rcases c with ⟨D,r⟩
    cases ha : (tryRootCandidate oracle G Y b D r).next with
    | none => exact ih (by simpa [searchRootCandidates,ha] using h)
    | some K =>
      have he : K = H := by simpa [searchRootCandidates,ha] using h
      subst K
      exact tryRootCandidate_spec oracle hok G Y b hcap D r H ha

theorem searchRootCandidates_none_iff (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (cs : List (Finset (Vertex k n) × Vertex k n)) :
    (searchRootCandidates oracle G Y b cs).next = none ↔
      ∀ c ∈ cs, (tryRootCandidate oracle G Y b c.1 c.2).next = none := by
  induction cs with
  | nil => simp [searchRootCandidates]
  | cons c cs ih =>
    rcases c with ⟨D,r⟩
    cases ha : (tryRootCandidate oracle G Y b D r).next with
    | none => simp [searchRootCandidates,ha,ih]
    | some H => simp [searchRootCandidates,ha]

theorem searchRootCandidates_calls_le (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (b : ℕ) (cs : List (Finset (Vertex k n) × Vertex k n)) :
    (searchRootCandidates oracle G Y b cs).calls ≤ cs.length*(k+n+2*stateLeaves k b) := by
  induction cs with
  | nil => simp [searchRootCandidates]
  | cons c cs ih =>
    rcases c with ⟨D,r⟩
    have h := tryRootCandidate_calls_le oracle G Y b D r
    cases ha : (tryRootCandidate oracle G Y b D r).next with
    | none =>
      simpa [searchRootCandidates,ha,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add h ih
    | some H =>
      simp only [searchRootCandidates,ha,List.length_cons]
      rw [Nat.succ_mul]
      exact h.trans (Nat.le_add_left _ _)

/-- With more than `repairBound k` repairers of an infeasible state, the
    completion supplies a candidate that preserves every feasible state and
    removes at least two internal vertices. The query bound includes completion
    and candidate search. -/
theorem search_completed_candidates (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n)
    {p : ℕ} (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X Y : Finset (Fin k)) (b : ℕ) (hcap : StateCap G Y b)
    (hbad : ¬ Feasible G.toGraph X) (hrepair : repairBound k < (bypassRepairSet G.toGraph e X).card) :
    let R := completeState (oracle n) (retainedVertices X) G
    let cs := completedRootCandidates R.graph (retainedVertices X)
    let A := searchRootCandidates oracle G Y b cs
    (∃ H, A.next = some H ∧ H.1+2 ≤ n ∧ Equivalent G.toGraph H.2.toGraph) ∧
      R.calls + A.calls ≤ (k+n)*(k+n)+(k+n)*(k+n+2*stateLeaves k b) := by
  dsimp only
  let R := completeState (oracle n) (retainedVertices X) G
  let cs := completedRootCandidates R.graph (retainedVertices X)
  let A := searchRootCandidates oracle G Y b cs
  obtain ⟨D,r,hm,hr,hD,hodd,hlarge,hsafe⟩ := exists_safe_completed_candidate
    (oracle n) (hok n) G e hedge X hbad hrepair
  have hv := (rootCandidateValid_iff D r).mpr
    ⟨hr,hD,rootKeep_card_add_two_le D r hr hD hodd hlarge⟩
  have he : Equivalent G.toGraph (materializeRoot (oracle n) G D r).toGraph :=
    fun Z => (hsafe Z).trans (feasible_materializeRoot (oracle n) (hok n) G D r hr hD Z).symm
  have ha := tryRootCandidate_accept oracle hok G Y b hcap D r hv he
  constructor
  · cases hout : A.next with
    | none =>
      have hn := (searchRootCandidates_none_iff oracle G Y b cs).mp hout (D,r) hm
      rw [ha] at hn
      contradiction
    | some H => exact ⟨H,rfl,searchRootCandidates_spec oracle hok G Y b hcap cs H hout⟩
  · have hn : ¬ MatchingOn G.toGraph
        ((retainedVertices X : Finset (Vertex k n)) : Set (Vertex k n)) := by
      rw [coe_retainedVertices]
      exact fun h => hbad ((feasible_iff_matchingOn _ _).mpr h)
    have h₁ := completeState_calls_le (oracle n) (hok n) (retainedVertices X) G hn
    have h₂ := searchRootCandidates_calls_le oracle G Y b cs
    have hlen : cs.length = k+n := completedRootCandidates_length _ _
    rw [hlen] at h₂
    exact Nat.add_le_add h₁ h₂

end MMN
