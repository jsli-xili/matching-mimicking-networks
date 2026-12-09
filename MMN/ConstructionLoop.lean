/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ConstructionRound
import MMN.ReductionLoop

/-!
# Deterministic construction loop

Connects a normalized reduction round to the iterative construction and proves its
state, output-size, and query-count invariants.
-/

namespace MMN
open EdgeListGraph
open scoped symmDiff

variable {k : ℕ}

/-- An oversized normalized graph is reduced by extracting an internal
    perfect matching and checking its partner involution before applying
    `reduceLarge`. -/
def normalizedRound (oracle : MatchingOracleFamily k) (Y : Finset (Fin k)) (r : ℕ)
    (G : GraphWithSize k) : ReductionStep (GraphWithSize k) :=
  if G.1 ≤ internalBound k then ⟨none,0⟩ else
    let M := extractMatching (oracle G.1) G.2 (vertices k G.1) (retainedVertices ∅)
    match M.partner with
    | none => ⟨none,M.tests⟩
    | some f =>
      let g := internalPartnerOf f
      if h : ∀ i, g (g i) = i ∧ i ≠ g i then
        let e := pairingOfPartner g (fun i => (h i).1) (fun i => (h i).2)
        let A := reduceLarge oracle G.2 e Y r
        ⟨A.next,M.tests+A.calls⟩
      else ⟨none,M.tests⟩

theorem normalizedRound_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (Y : Finset (Fin k)) (r : ℕ) (G : GraphWithSize k)
    (hnorm : Feasible G.2.toGraph ∅) (hcap : StateCap G.2 Y r) :
    (match (normalizedRound oracle Y r G).next with
      | none => G.1 ≤ internalBound k
      | some H => H.1+2 ≤ G.1 ∧ Equivalent G.2.toGraph H.2.toGraph) ∧
    (normalizedRound oracle Y r G).calls ≤ roundBudget (k+G.1) (stateBudget k r) := by
  rcases G with ⟨n,G⟩
  by_cases hsmall : n ≤ internalBound k
  · simp [normalizedRound,hsmall]
  · let M := extractMatching (oracle n) G (vertices k n) (retainedVertices ∅)
    have hm : MatchingOn G.toGraph ((retainedVertices (∅ : Finset (Fin k)) : Finset (Vertex k n)) : Set (Vertex k n)) := by
      rw [coe_retainedVertices]
      exact (feasible_iff_matchingOn _ _).mp hnorm
    obtain ⟨f,hf,hpart⟩ := extractMatching_spec (oracle n) (hok n) G (vertices k n)
      (retainedVertices ∅) (fun x _ => mem_vertices x) hm
    let g := internalPartnerOf f
    have hg := internalPartnerOf_spec G f hpart
    have hcheck : ∀ i, g (g i) = i ∧ i ≠ g i :=
      fun i => ⟨hg.1 i,fun he => (hg.2 i).ne (congrArg Sum.inr he)⟩
    let e := pairingOfPartner g (fun i => (hcheck i).1) (fun i => (hcheck i).2)
    have hedge : ∀ j, G.toGraph.Adj (.inr (e (j,false))) (.inr (e (j,true))) :=
      pairingOfPartner_edge G g _ _ hg.2
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hcard
    have hlarge : k.choose 2 * repairBound k < (pairRepresentatives g).card := by
      unfold internalBound at hsmall
      omega
    obtain ⟨⟨H,hH,hsize,he⟩,hc⟩ := reduceLarge_spec oracle hok G e Y r hnorm hcap hedge hlarge
    have hM := extractMatching_tests_le (oracle n) G (vertices k n) (retainedVertices ∅)
    rw [vertices_length] at hM
    have hout : normalizedRound oracle Y r ⟨n,G⟩ =
        ⟨(reduceLarge oracle G e Y r).next,M.tests+(reduceLarge oracle G e Y r).calls⟩ := by
      simp [normalizedRound,hsmall,M,hf,g,hcheck,e]
    rw [hout,hH]
    exact ⟨⟨hsize,he⟩,Nat.add_le_add hM hc⟩

theorem normalizedRound_next (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (Y : Finset (Fin k)) (r : ℕ) (G H : GraphWithSize k)
    (hnorm : Feasible G.2.toGraph ∅) (hcap : StateCap G.2 Y r)
    (h : (normalizedRound oracle Y r G).next = some H) :
    H.1+2 ≤ G.1 ∧ Equivalent G.2.toGraph H.2.toGraph := by
  have hs := (normalizedRound_spec oracle hok Y r G hnorm hcap).1
  rw [h] at hs
  exact hs

/-- The total cost is bounded by the fuel times a per-step bound that holds on an invariant
    preserved by the reduction. -/
theorem runReduction_calls_le_of_invariant {α : Type*} (step : α → ReductionStep α)
    (P : α → Prop) (C : ℕ) (hp : ∀ x y, P x → (step x).next = some y → P y)
    (hc : ∀ x, P x → (step x).calls ≤ C) (fuel : ℕ) (x : α) (hx : P x) :
    (runReduction step fuel x).calls ≤ fuel*C := by
  induction fuel generalizing x with
  | zero => simp [runReduction]
  | succ fuel ih =>
    cases h : (step x).next with
    | none =>
      simp only [runReduction,h,Nat.succ_mul]
      exact (hc x hx).trans (Nat.le_add_left _ _)
    | some y =>
      have hy := ih y (hp x y hx h)
      have hcx := hc x hx
      simp only [runReduction,h,Nat.succ_mul]
      omega

/-- A fixed fuel budget is sufficient because every successful round deletes
at least two internal vertices. -/
def reduceNormalized (oracle : MatchingOracleFamily k) (Y : Finset (Fin k)) (r : ℕ)
    (G : GraphWithSize k) : ReductionResult (GraphWithSize k) :=
  runReduction (normalizedRound oracle Y r) (G.1+1) G

theorem reduceNormalized_spec (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (Y : Finset (Fin k)) (r : ℕ) (G : GraphWithSize k)
    (hnorm : Feasible G.2.toGraph ∅) (hcap : StateCap G.2 Y r) :
    let A := reduceNormalized oracle Y r G
    Equivalent G.2.toGraph A.output.2.toGraph ∧ A.output.1 ≤ internalBound k ∧
      A.output.1 ≤ G.1 ∧ A.rounds ≤ G.1+1 ∧
      A.calls ≤ (G.1+1)*roundBudget (k+G.1) (stateBudget k r) := by
  let step := normalizedRound oracle Y r
  let P (H : GraphWithSize k) := H.1 ≤ G.1 ∧ Equivalent G.2.toGraph H.2.toGraph
  have hP : P G := ⟨le_rfl,fun _ => Iff.rfl⟩
  have hinv (H : GraphWithSize k) (h : P H) : Feasible H.2.toGraph ∅ ∧ StateCap H.2 Y r :=
    ⟨(h.2 ∅).mp hnorm,hcap.ofEquivalent h.2⟩
  have hnext (H J : GraphWithSize k) (h : P H) (hj : (step H).next = some J) :
      J.1+2 ≤ H.1 ∧ Equivalent H.2.toGraph J.2.toGraph :=
    normalizedRound_next oracle hok Y r H J (hinv H h).1 (hinv H h).2 hj
  have hp (H J : GraphWithSize k) (h : P H) (hj : (step H).next = some J) : P J := by
    obtain ⟨hd,he⟩ := hnext H J h hj
    exact ⟨(by have hh := h.1; omega),fun X => (h.2 X).trans (he X)⟩
  have hdec (H J : GraphWithSize k) (h : P H) (hj : (step H).next = some J) : J.1 < H.1 := by
    have hd := (hnext H J h hj).1
    omega
  have hstop (H : GraphWithSize k) (h : P H) (hs : (step H).next = none) : H.1 ≤ internalBound k := by
    have hspec := (normalizedRound_spec oracle hok Y r H (hinv H h).1 (hinv H h).2).1
    change (normalizedRound oracle Y r H).next = none at hs
    rw [hs] at hspec
    exact hspec
  have hc (H : GraphWithSize k) (h : P H) : (step H).calls ≤ roundBudget (k+G.1) (stateBudget k r) :=
    (normalizedRound_spec oracle hok Y r H (hinv H h).1 (hinv H h).2).2.trans
      (roundBudget_mono (Nat.add_le_add_left h.1 k))
  have hpres := runReduction_preserves step P hp (G.1+1) G hP
  have hgood := runReduction_good step P (fun H : GraphWithSize k => H.1 ≤ internalBound k)
    (fun H => H.1) hp hdec hstop (G.1+1) G hP (Nat.lt_succ_self _)
  exact ⟨hpres.2,hgood,hpres.1,runReduction_rounds_le step (G.1+1) G,
    runReduction_calls_le_of_invariant step P _ hp hc (G.1+1) G hP⟩

end MMN
