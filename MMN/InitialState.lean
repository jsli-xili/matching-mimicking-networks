/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TerminalPadding
import MMN.CandidateSearch

/-!
# Initial feasible states

Uses terminal padding and matching self-reduction to find a maximum-cardinality feasible
state and bounds the number of tests.
-/

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

/-- Search an interval of natural numbers, starting at its least element. -/
def searchInterval (test : ℕ → Bool) (start : ℕ) : ℕ → FirstSuccess ℕ
  | 0 => ⟨none,0⟩
  | fuel + 1 =>
    if test start then ⟨some start,1⟩
    else let R := searchInterval test (start + 1) fuel; ⟨R.value,R.tests + 1⟩

theorem searchInterval_sound (test : ℕ → Bool) (start fuel q : ℕ)
    (h : (searchInterval test start fuel).value = some q) :
    start ≤ q ∧ q < start + fuel ∧ test q = true ∧
      ∀ a, start ≤ a → a < q → test a = false := by
  induction fuel generalizing start with
  | zero => simp [searchInterval] at h
  | succ fuel ih =>
    cases ht : test start with
    | true =>
      have he : start = q := by simpa [searchInterval,ht] using h
      subst q
      exact ⟨le_rfl,by omega,ht,fun a ha hb => False.elim (by omega)⟩
    | false =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (start + 1) (by simpa [searchInterval,ht] using h)
      refine ⟨by omega,by omega,h₃,fun a ha hb => ?_⟩
      by_cases he : a = start
      · simpa [he] using ht
      · exact h₄ a (by omega) hb

theorem searchInterval_none_iff (test : ℕ → Bool) (start fuel : ℕ) :
    (searchInterval test start fuel).value = none ↔
      ∀ a, start ≤ a → a < start + fuel → test a = false := by
  induction fuel generalizing start with
  | zero =>
    constructor
    · intro _ a ha hb
      omega
    · intro _
      rfl
  | succ fuel ih =>
    cases ht : test start with
    | true =>
      have hstep : (searchInterval test start (fuel + 1)).value = some start := by
        simp [searchInterval,ht]
      rw [hstep]
      constructor
      · intro h
        cases h
      · intro h
        have h' := h start le_rfl (by omega)
        simp [ht] at h'
    | false =>
      have hstep : (searchInterval test start (fuel + 1)).value =
          (searchInterval test (start + 1) fuel).value := by simp [searchInterval,ht]
      rw [hstep,ih]
      constructor
      · intro h a ha hb
        by_cases he : a = start
        · simpa [he] using ht
        · exact h a (by omega) (by omega)
      · intro h a ha hb
        exact h a (by omega) (by omega)

theorem searchInterval_tests_le (test : ℕ → Bool) (start fuel : ℕ) :
    (searchInterval test start fuel).tests ≤ fuel := by
  induction fuel generalizing start with
  | zero => simp [searchInterval]
  | succ fuel ih =>
    cases ht : test start with
    | true => simp [searchInterval,ht]
    | false => simpa [searchInterval,ht] using Nat.succ_le_succ (ih (start + 1))

def paddingDecision (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n) (q : ℕ) : Bool :=
  oracle (n+q) (padTerminals G q) Finset.univ

theorem paddingDecision_correct (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n) (q : ℕ) :
    paddingDecision oracle G q = true ↔
      ∃ X : Finset (Fin k), Feasible G.toGraph X ∧ X.card + q = k := by
  unfold paddingDecision
  rw [hok (n+q),Finset.coe_univ,padTerminals_matching_iff]

structure InitialStateResult (k : ℕ) where
  state : Option (Finset (Fin k))
  calls : ℕ

/-- The least successful auxiliary count yields a largest feasible state.
    Only one successful padded graph needs a matching extraction. -/
def findInitialState (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n) : InitialStateResult k :=
  let R := searchInterval (paddingDecision oracle G) 0 (k+1)
  match R.value with
  | none => ⟨none,R.tests⟩
  | some q =>
    let M := extractMatching (oracle (n+q)) (padTerminals G q) (vertices k (n+q)) Finset.univ
    ⟨M.partner.map (decodePadding (n := n) (q := q)),R.tests + M.tests⟩

/-- Return a feasible state of maximum cardinality, or `none` if the feasible-state family
    is empty. -/
theorem findInitialState_spec (oracle : MatchingOracleFamily k)
    (hok : MatchingOracleFamilyCorrect oracle) (G : EdgeListGraph k n) :
    match (findInitialState oracle G).state with
    | none => ∀ X, ¬ Feasible G.toGraph X
    | some Y => Feasible G.toGraph Y ∧ ∀ X, Feasible G.toGraph X → X.card ≤ Y.card := by
  cases hR : (searchInterval (paddingDecision oracle G) 0 (k+1)).value with
  | none =>
    simp only [findInitialState,hR]
    intro X hX
    have hc : X.card ≤ k := by simpa using Finset.card_le_univ X
    have hf := (searchInterval_none_iff (paddingDecision oracle G) 0 (k+1)).mp hR
      (k-X.card) (by omega) (by omega)
    have ht := (paddingDecision_correct oracle hok G (k-X.card)).mpr ⟨X,hX,by omega⟩
    rw [ht] at hf
    contradiction
  | some q =>
    obtain ⟨_,hq,ht,hmin⟩ := searchInterval_sound _ _ _ _ hR
    have hm : MatchingOn (padTerminals G q).toGraph
        ((Finset.univ : Finset (Vertex k (n+q))) : Set (Vertex k (n+q))) :=
      (hok (n+q) (padTerminals G q) Finset.univ).mp ht
    obtain ⟨f,hf,hpart⟩ := extractMatching_spec (oracle (n+q)) (hok (n+q)) (padTerminals G q)
      (vertices k (n+q)) Finset.univ (fun x _ => mem_vertices x) hm
    simp only [findInitialState,hR,hf,Option.map_some]
    obtain ⟨hY,hcard⟩ := decodePadding_spec G q f hpart
    refine ⟨hY,fun X hX => ?_⟩
    have hc : X.card ≤ k := by simpa using Finset.card_le_univ X
    by_contra! hlt
    have hf' := hmin (k-X.card) (by omega) (by omega)
    have ht' := (paddingDecision_correct oracle hok G (k-X.card)).mpr ⟨X,hX,by omega⟩
    rw [ht'] at hf'
    contradiction

theorem findInitialState_calls_le (oracle : MatchingOracleFamily k) (G : EdgeListGraph k n) :
    (findInitialState oracle G).calls ≤ k+1+(k+n+k)*(k+n+k) := by
  have hR := searchInterval_tests_le (paddingDecision oracle G) 0 (k+1)
  cases hr : (searchInterval (paddingDecision oracle G) 0 (k+1)).value with
  | none =>
    simp only [findInitialState,hr]
    omega
  | some q =>
    have hq := (searchInterval_sound _ _ _ _ hr).2.1
    have hM := extractMatching_tests_le (oracle (n+q)) (padTerminals G q)
      (vertices k (n+q)) Finset.univ
    rw [vertices_length] at hM
    have hsize : k+(n+q) ≤ k+n+k := by omega
    have hprod := Nat.mul_le_mul hsize hsize
    simp only [findInitialState,hr]
    exact Nat.add_le_add hR (hM.trans hprod)

end MMN
