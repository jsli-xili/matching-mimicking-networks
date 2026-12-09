/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RepairSearch

/-!
# Cross-edge witness search

Finds a rejected cross edge and its feasible-state witness for each matched pair, and
proves the scan's correctness.
-/

namespace MMN
open EdgeListGraph

variable {k n p : ℕ}

/-- Search the rejection table for an edge crossing the given internal pair. -/
def findCrossWitness (G : EdgeListGraph k n) (u v : Vertex k n)
    (ws : List (Rejection k n)) : Option (Rejection k n) :=
  (firstSuccess (fun w => crossBool G u v w.1.1 w.1.2) ws).value

theorem findCrossWitness_sound (G : EdgeListGraph k n) (u v : Vertex k n)
    (ws : List (Rejection k n)) (w : Rejection k n)
    (h : findCrossWitness G u v ws = some w) :
    w ∈ ws ∧ CrossAdj G.toGraph u v w.1.1 w.1.2 := by
  obtain ⟨hm, ht⟩ := firstSuccess_sound
    (fun a : Rejection k n => crossBool G u v a.1.1 a.1.2) ws w (by
      simpa only [findCrossWitness] using h)
  exact ⟨hm, (crossBool_eq_true ..).mp ht⟩

theorem findCrossWitness_none_iff (G : EdgeListGraph k n) (u v : Vertex k n)
    (ws : List (Rejection k n)) :
    findCrossWitness G u v ws = none ↔
      ∀ w ∈ ws, ¬ CrossAdj G.toGraph u v w.1.1 w.1.2 := by
  unfold findCrossWitness
  rw [firstSuccess_none_iff]
  constructor
  · intro h w hw hc
    have ht := (crossBool_eq_true ..).mpr hc
    rw [h w hw] at ht
    contradiction
  · intro h w hw
    cases ht : crossBool G u v w.1.1 w.1.2 with
    | false => rfl
    | true => exact False.elim (h w hw ((crossBool_eq_true ..).mp ht))

/-- The first pair without a witness is returned for direct deletion; otherwise
exactly one rejection state per pair is retained for the repair-rank search. -/
inductive PairScanResult (k p : ℕ) where
  | safePair : Fin p → PairScanResult k p
  | witnesses : List (Finset (Fin k)) → PairScanResult k p

def scanPairs (get : Fin p → Option (Finset (Fin k))) :
    List (Fin p) → PairScanResult k p
  | [] => .witnesses []
  | f :: fs =>
    match get f with
    | none => .safePair f
    | some X =>
      match scanPairs get fs with
      | .safePair g => .safePair g
      | .witnesses xs => .witnesses (X :: xs)

theorem scanPairs_safe (get : Fin p → Option (Finset (Fin k))) (fs : List (Fin p))
    (f : Fin p) (h : scanPairs get fs = .safePair f) : f ∈ fs ∧ get f = none := by
  induction fs with
  | nil => simp [scanPairs] at h
  | cons g gs ih =>
    cases hg : get g with
    | none =>
      have he : g = f := by simpa [scanPairs, hg] using h
      subst f
      exact ⟨by simp, hg⟩
    | some X =>
      cases hr : scanPairs get gs with
      | safePair j =>
        have he : j = f := by simpa [scanPairs, hg, hr] using h
        subst f
        obtain ⟨hm, hn⟩ := ih hr
        exact ⟨List.mem_cons_of_mem _ hm, hn⟩
      | witnesses xs => simp [scanPairs, hg, hr] at h

/-- Witness mode has no skipped pair, and it has no unrelated state. -/
theorem scanPairs_witnesses (get : Fin p → Option (Finset (Fin k))) (fs : List (Fin p))
    (xs : List (Finset (Fin k))) (h : scanPairs get fs = .witnesses xs) :
    xs.length = fs.length ∧
    (∀ f ∈ fs, ∃ X ∈ xs, get f = some X) ∧
    (∀ X ∈ xs, ∃ f ∈ fs, get f = some X) := by
  induction fs generalizing xs with
  | nil =>
    have he : xs = [] := by simpa [scanPairs] using h.symm
    subst xs
    simp
  | cons f fs ih =>
    cases hf : get f with
    | none => simp [scanPairs, hf] at h
    | some X =>
      cases hr : scanPairs get fs with
      | safePair g => simp [scanPairs, hf, hr] at h
      | witnesses ys =>
        have he : X :: ys = xs := by simpa [scanPairs, hf, hr] using h
        subst xs
        obtain ⟨hlen, hcover, hsound⟩ := ih ys hr
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨X, by simp, hf⟩
          · obtain ⟨Y, hY, he⟩ := hcover g hg
            exact ⟨Y, List.mem_cons_of_mem _ hY, he⟩
        · intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY
          · exact ⟨f, by simp, hf⟩
          · obtain ⟨g, hg, he⟩ := hsound Y hY
            exact ⟨g, List.mem_cons_of_mem _ hg, he⟩

def pairWitness (R : SaturationResult k n) (e : Fin p × Bool ≃ Fin n)
    (f : Fin p) : Option (Finset (Fin k)) :=
  (findCrossWitness R.graph (.inr (e (f,false))) (.inr (e (f,true))) R.rejected).map Prod.snd

def scanMatchedPairs (R : SaturationResult k n) (e : Fin p × Bool ≃ Fin n) : PairScanResult k p :=
  scanPairs (pairWitness R e) (List.ofFn (fun f : Fin p => f))

private theorem pairWitness_none_safe (G : EdgeListGraph k n) (R : SaturationResult k n)
    (hs : SaturationSpec G (edgeCandidates k n) R) (e : Fin p × Bool ≃ Fin n) (f : Fin p)
    (h : pairWitness R e f = none) : ∀ a b,
      CrossAdj R.graph.toGraph (.inr (e (f,false))) (.inr (e (f,true))) a b →
        R.graph.toGraph.Adj a b := by
  have hn : findCrossWitness R.graph (.inr (e (f,false))) (.inr (e (f,true))) R.rejected = none := by
    cases he : findCrossWitness R.graph (.inr (e (f,false))) (.inr (e (f,true))) R.rejected with
    | none => rfl
    | some w => simp [pairWitness, he] at h
  have hc := (findCrossWitness_none_iff ..).mp hn
  intro a b hab
  by_contra hm
  obtain ⟨X,hX⟩ := hs.covered (a,b) (mem_edgeCandidates (a,b)) hab.2.2.1 hm
  exact hc ((a,b),X) hX hab

private theorem pairWitness_some_clone (G : EdgeListGraph k n) (R : SaturationResult k n)
    (hs : SaturationSpec G (edgeCandidates k n) R) (e : Fin p × Bool ≃ Fin n) (f : Fin p)
    (X : Finset (Fin k)) (h : pairWitness R e f = some X) :
    ¬ Feasible R.graph.toGraph X ∧
    MatchingOn (clonePair R.graph.toGraph (.inr (e (f,false))) (.inr (e (f,true))))
      (cloneState (retained (n := n) X)) := by
  let u : Vertex k n := .inr (e (f,false))
  let v : Vertex k n := .inr (e (f,true))
  change (findCrossWitness R.graph u v R.rejected).map Prod.snd = some X at h
  cases hw : findCrossWitness R.graph u v R.rejected with
  | none => simp [hw] at h
  | some w =>
    have he : w.2 = X := by simpa [hw] using h
    subst X
    obtain ⟨hm, hc⟩ := findCrossWitness_sound R.graph u v R.rejected w hw
    have hv := hs.valid w hm
    obtain ⟨ha,hb,hne,hcross⟩ := hc
    have hb' : ¬ MatchingOn R.graph.toGraph (retained w.2) :=
      fun hmatch => hv.1 ((feasible_iff_matchingOn _ _).mpr hmatch)
    have hg : MatchingOn (R.graph.toGraph ⊔ SimpleGraph.edge w.1.1 w.1.2) (retained w.2) := by
      have hmatch := (feasible_iff_matchingOn _ _).mp hv.2
      simpa only [toGraph_addEdge] using hmatch
    refine ⟨hv.1, ?_⟩
    rcases hcross with ⟨hau,hvb⟩ | ⟨hav,hub⟩
    · exact matchingOn_clone_of_rejected_cross_edge _ _ ha hb hne hau hvb.symm hb' hg
    · have hg' : MatchingOn (R.graph.toGraph ⊔ SimpleGraph.edge w.1.2 w.1.1) (retained w.2) := by
        rw [SimpleGraph.edge_comm w.1.2 w.1.1]
        exact hg
      exact matchingOn_clone_of_rejected_cross_edge _ _ hb ha hne.symm hub.symm hav hb' hg'

theorem scanMatchedPairs_safe (G : EdgeListGraph k n) (R : SaturationResult k n)
    (hs : SaturationSpec G (edgeCandidates k n) R) (e : Fin p × Bool ≃ Fin n) (f : Fin p)
    (h : scanMatchedPairs R e = .safePair f) : ∀ a b,
      CrossAdj R.graph.toGraph (.inr (e (f,false))) (.inr (e (f,true))) a b →
        R.graph.toGraph.Adj a b :=
  pairWitness_none_safe G R hs e f (scanPairs_safe _ _ _ h).2

/-- The stored witnesses, one for each pair, give the clone-repair hypotheses for the
    counting theorem. -/
theorem scanMatchedPairs_many_repairs (G : EdgeListGraph k n) (R : SaturationResult k n)
    (hs : SaturationSpec G (edgeCandidates k n) R) (e : Fin p × Bool ≃ Fin n)
    (hnorm : Feasible G.toGraph ∅)
    (hedge : ∀ f, G.toGraph.Adj (.inr (e (f,false))) (.inr (e (f,true))))
    (hlarge : k.choose 2 * repairBound k < p)
    (xs : List (Finset (Fin k))) (h : scanMatchedPairs R e = .witnesses xs) :
    xs.length = p ∧ (∀ X ∈ xs, ¬ Feasible R.graph.toGraph X) ∧
      ∃ X ∈ xs, repairBound k < (bypassRepairSet R.graph.toGraph e X).card := by
  have hscan := scanPairs_witnesses (pairWitness R e) (List.ofFn (fun f : Fin p => f)) xs h
  refine ⟨by simpa using hscan.1, ?_, ?_⟩
  · intro X hX
    obtain ⟨f,_,hf⟩ := hscan.2.2 X hX
    exact (pairWitness_some_clone G R hs e f X hf).1
  · have hw : ∀ f : Fin p, ∃ X ∈ xs.toFinset, ¬ Feasible R.graph.toGraph X ∧
        MatchingOn (clonePair R.graph.toGraph (.inr (e (f,false))) (.inr (e (f,true))))
          (cloneState (retained (n := n) X)) := by
      intro f
      obtain ⟨X,hX,hf⟩ := hscan.2.1 f (by simp [List.mem_ofFn])
      exact ⟨X, List.mem_toFinset.mpr hX, pairWitness_some_clone G R hs e f X hf⟩
    obtain ⟨X,hX,_,hc⟩ := exists_many_repairs_of_stored_witnesses R.graph.toGraph e
      ((hs.equivalent ∅).mp hnorm) (fun f => hs.le_graph (hedge f)) xs.toFinset hw hlarge
    exact ⟨X, List.mem_toFinset.mp hX, hc⟩

/-- Searching the selected list uses at most `p*p` matching decisions. -/
theorem scanMatchedPairs_repair_search {G : EdgeListGraph k n} (R : SaturationResult k n)
    (hs : SaturationSpec G (edgeCandidates k n) R) (e : Fin p × Bool ≃ Fin n)
    (hnorm : Feasible G.toGraph ∅)
    (hedge : ∀ f, G.toGraph.Adj (.inr (e (f,false))) (.inr (e (f,true))))
    (hlarge : k.choose 2 * repairBound k < p) (xs : List (Finset (Fin k)))
    (h : scanMatchedPairs R e = .witnesses xs)
    (test : RepairOracle k p) (hok : RepairOracleCorrect R.graph.toGraph e test) :
    (∃ X, (searchRepairs test (repairBound k) xs).state = some X ∧
      ¬ Feasible R.graph.toGraph X ∧ repairBound k < (bypassRepairSet R.graph.toGraph e X).card) ∧
    (searchRepairs test (repairBound k) xs).calls ≤ p * p := by
  obtain ⟨hlen,hbad,X,hX,hcount⟩ := scanMatchedPairs_many_repairs G R hs e hnorm hedge hlarge xs h
  constructor
  · cases hr : (searchRepairs test (repairBound k) xs).state with
    | none =>
      have hn := (searchRepairs_none_iff test (repairBound k) xs).mp hr X hX
      rw [countRepairs_eq_card _ e test hok] at hn
      exact False.elim ((not_lt_of_ge hn) hcount)
    | some Y =>
      obtain ⟨hY,hc⟩ := searchRepairs_sound test (repairBound k) xs Y hr
      rw [countRepairs_eq_card _ e test hok] at hc
      exact ⟨Y,rfl,hbad Y hY,hc⟩
  · simpa only [hlen] using searchRepairs_calls_le test (repairBound k) xs

end MMN
