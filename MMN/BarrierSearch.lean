/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.MatchingQuery
import MMN.LocalCandidate

/-!
# Barrier search

Completes an infeasible state and extracts a Tutte obstruction, with specifications for
the local candidate search.
-/

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

/-- Edge completion for a fixed infeasible state, used to obtain a Tutte barrier. -/
structure NonmatchingCompletion (k n : ℕ) where
  graph : EdgeListGraph k n
  calls : ℕ

def completeNonmatching (oracle : MatchingOracle k n) (S : Finset (Vertex k n)) :
    List (Edge k n) → EdgeListGraph k n → NonmatchingCompletion k n
  | [], G => ⟨G, 0⟩
  | e :: es, G =>
    if e.1 = e.2 ∨ G.adjacent e.1 e.2 = true then
      completeNonmatching oracle S es G
    else
      let H := if oracle (G.addEdge e) S then G else G.addEdge e
      let R := completeNonmatching oracle S es H
      ⟨R.graph, R.calls + 1⟩

private theorem matchingOn_of_le {V : Type*} {G H : SimpleGraph V}
    (hle : G ≤ H) {S : Set V} (h : MatchingOn G S) : MatchingOn H S := by
  obtain ⟨f,hf,hm⟩ := h
  exact ⟨f,hf,fun x hx => ⟨hle (hm x hx).1,(hm x hx).2⟩⟩

structure NonmatchingCompletionSpec (G : EdgeListGraph k n) (S : Finset (Vertex k n))
    (es : List (Edge k n)) (R : NonmatchingCompletion k n) : Prop where
  le_graph : G.toGraph ≤ R.graph.toGraph
  no_matching : ¬ MatchingOn R.graph.toGraph (S : Set (Vertex k n))
  maximal : ∀ e ∈ es, e.1 ≠ e.2 → ¬ R.graph.toGraph.Adj e.1 e.2 →
    MatchingOn (R.graph.addEdge e).toGraph (S : Set (Vertex k n))
  calls_le : R.calls ≤ es.length

/-- Every rejected missing edge remains rejected after subsequent additions. -/
theorem completeNonmatching_spec (oracle : MatchingOracle k n)
    (hok : MatchingOracleCorrect oracle) (S : Finset (Vertex k n))
    (es : List (Edge k n)) (G : EdgeListGraph k n)
    (hbad : ¬ MatchingOn G.toGraph (S : Set (Vertex k n))) :
    NonmatchingCompletionSpec G S es (completeNonmatching oracle S es G) := by
  induction es generalizing G with
  | nil => exact ⟨le_rfl,hbad,by simp,by simp [completeNonmatching]⟩
  | cons e es ih =>
    by_cases hs : e.1 = e.2 ∨ G.adjacent e.1 e.2 = true
    · have hr := ih G hbad
      simp only [completeNonmatching,if_pos hs]
      refine ⟨hr.le_graph,hr.no_matching,?_,hr.calls_le.trans (Nat.le_succ _)⟩
      intro f hf hne hn
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases hs with he | ha
        · exact False.elim (hne he)
        · exact False.elim (hn (hr.le_graph ((adjacent_eq_true ..).mp ha)))
      · exact hr.maximal f hf hne hn
    · cases ht : oracle (G.addEdge e) S with
      | false =>
        have hbad' : ¬ MatchingOn (G.addEdge e).toGraph (S : Set (Vertex k n)) := by
          intro h
          have hh := (hok _ _).mpr h
          rw [ht] at hh
          contradiction
        have hr := ih (G.addEdge e) hbad'
        simp only [completeNonmatching, if_neg hs, ht]
        refine ⟨(G.le_addEdge e).trans hr.le_graph,hr.no_matching,?_,?_⟩
        · intro f hf hne hn
          rcases List.mem_cons.mp hf with rfl | hf
          · exact False.elim (hn (hr.le_graph (G.addEdge_adj f hne)))
          · exact hr.maximal f hf hne hn
        · exact Nat.succ_le_succ hr.calls_le
      | true =>
        have hr := ih G hbad
        simp only [completeNonmatching, if_neg hs, ht]
        refine ⟨hr.le_graph,hr.no_matching,?_,Nat.succ_le_succ hr.calls_le⟩
        intro f hf hne hn
        rcases List.mem_cons.mp hf with rfl | hf
        · apply matchingOn_of_le (G := (G.addEdge f).toGraph) _ ((hok _ _).mp ht)
          rw [toGraph_addEdge,toGraph_addEdge]
          exact sup_le_sup hr.le_graph le_rfl
        · exact hr.maximal f hf hne hn

def completeState (oracle : MatchingOracle k n) (S : Finset (Vertex k n))
    (G : EdgeListGraph k n) : NonmatchingCompletion k n :=
  completeNonmatching oracle S (edgeCandidates k n) G

theorem completeState_spec (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (S : Finset (Vertex k n)) (G : EdgeListGraph k n)
    (hbad : ¬ MatchingOn G.toGraph (S : Set (Vertex k n))) :
    NonmatchingCompletionSpec G S (edgeCandidates k n) (completeState oracle S G) :=
  completeNonmatching_spec oracle hok S _ G hbad

theorem completeState_calls_le (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (S : Finset (Vertex k n)) (G : EdgeListGraph k n)
    (hbad : ¬ MatchingOn G.toGraph (S : Set (Vertex k n))) :
    (completeState oracle S G).calls ≤ (k+n)*(k+n) := by
  simpa only [edgeCandidates_length] using (completeState_spec oracle hok S G hbad).calls_le

namespace OddBarrier

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {S : Set V}

/-- An obstruction in a supergraph is an obstruction in every subgraph. -/
def ofLE (C : OddBarrier H S) (hle : G ≤ H) : OddBarrier G S :=
  ⟨C.B,C.m,C.D,C.Bsub,C.Dsub,C.Dout,C.Ddis,C.Dodd,
    fun c x hx y hy ha hn => C.Dclosed c x hx y hy (hle ha) hn,C.defect⟩

/-- Transport the active set while retaining the separator and odd blocks. -/
def changeSet {S' : Set V} (C : OddBarrier G S) (h : S = S') : OddBarrier G S' :=
  ⟨C.B,C.m,C.D,fun x hx => h ▸ C.Bsub hx,
    fun c x hx => h ▸ C.Dsub c hx,C.Dout,C.Ddis,C.Dodd,
    fun c x hx y hy ha hn => C.Dclosed c x hx y (h.symm ▸ hy) ha hn,C.defect⟩

theorem no_matching (C : OddBarrier G S) : ¬ MatchingOn G S := by
  intro hm
  have h := odd_blocks_card_le G S C.B (Finset.univ : Finset (Fin C.m)) C.D
    (fun c _ => C.Dsub c) (fun c _ d _ h => C.Ddis c d h)
    (fun c _ => C.Dodd c) (fun c _ => C.Dclosed c) hm
  have h' : C.m ≤ C.B.card := by simpa using h
  exact (not_le_of_gt C.defect) h'

/-- Adding an edge that respects closure outside the separator preserves the odd-block
    obstruction. -/
theorem no_matching_sup_edge (C : OddBarrier G S) (a b : V)
    (h : ∀ c, ∀ x ∈ C.D c, ∀ y ∈ S,
      (SimpleGraph.edge a b).Adj x y → y ∉ C.B → y ∈ C.D c) :
    ¬ MatchingOn (G ⊔ SimpleGraph.edge a b) S := by
  let C' : OddBarrier (G ⊔ SimpleGraph.edge a b) S :=
    ⟨C.B,C.m,C.D,C.Bsub,C.Dsub,C.Dout,C.Ddis,C.Dodd,
      fun c x hx y hy ha hn => ((SimpleGraph.sup_adj ..).mp ha).elim
        (fun ha => C.Dclosed c x hx y hy ha hn) (fun ha => h c x hx y hy ha hn),C.defect⟩
  exact C'.no_matching

end OddBarrier

/-- Universal vertices and closed neighborhoods in the active vertex set. -/
def universalOn (G : EdgeListGraph k n) (S : Finset (Vertex k n)) : Finset (Vertex k n) :=
  S.filter (fun x => (vertices k n).all (fun y =>
    decide (y ∉ S ∨ x = y ∨ G.adjacent x y = true)) = true)

theorem mem_universalOn (G : EdgeListGraph k n) (S : Finset (Vertex k n)) (x : Vertex k n) :
    x ∈ universalOn G S ↔ x ∈ S ∧ ∀ y ∈ S, x ≠ y → G.toGraph.Adj x y := by
  simp only [universalOn,Finset.mem_filter,List.all_eq_true,decide_eq_true_eq,adjacent_eq_true]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun y hy hn => ?_⟩
    have hh := h y (mem_vertices y)
    tauto
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun y _ => ?_⟩
    by_cases hy : y ∈ S
    · by_cases he : x = y
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (h y hy he))
    · exact Or.inl hy

def blockAround (G : EdgeListGraph k n) (S B : Finset (Vertex k n))
    (x : Vertex k n) : Finset (Vertex k n) :=
  (S \ B).filter (fun y => y = x ∨ G.adjacent x y = true)

/-- In an edge-maximal nonmatching graph every barrier vertex is universal.
If there are at least two disjoint odd blocks, no other vertex is universal. -/
theorem universalOn_eq_barrier (G : EdgeListGraph k n) (S : Finset (Vertex k n))
    (C : OddBarrier G.toGraph (S : Set (Vertex k n))) (hm : 2 ≤ C.m)
    (hmax : ∀ a b : Vertex k n, a ≠ b → ¬ G.toGraph.Adj a b →
      MatchingOn (G.addEdge (a,b)).toGraph (S : Set (Vertex k n))) :
    universalOn G S = C.B := by
  ext a
  rw [mem_universalOn]
  constructor
  · rintro ⟨ha,hu⟩
    by_contra hn
    have hall (c : Fin C.m) : a ∈ C.D c := by
      have hp : 0 < (C.D c).card := by obtain ⟨j,hj⟩ := C.Dodd c; omega
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
      by_cases he : a = x
      · exact he.symm ▸ hx
      · exact C.Dclosed c x hx a ha (hu x (C.Dsub c hx) he).symm hn
    let i : Fin C.m := ⟨0,by omega⟩
    let j : Fin C.m := ⟨1,by omega⟩
    have hij : i ≠ j := by intro he; have hh := congrArg Fin.val he; simp [i,j] at hh
    exact Finset.disjoint_left.mp (C.Ddis i j hij) (hall i) (hall j)
  · intro ha
    refine ⟨C.Bsub ha,fun b hb hne => ?_⟩
    by_contra hn
    have hbad := C.no_matching_sup_edge a b (by
      intro c x hx y hy he hyB
      rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨hxa,_⟩ | ⟨_,hya⟩
      · exact False.elim (C.Dout c x hx (hxa.symm ▸ ha))
      · exact False.elim (hyB (hya.symm ▸ ha)))
    apply hbad
    simpa only [toGraph_addEdge] using hmax a b hne hn

/-- All members of an odd block become a clique in a maximal nonmatching
supergraph. Its closed neighborhood outside the separator is the block. -/
theorem blockAround_eq (G : EdgeListGraph k n) (S : Finset (Vertex k n))
    (C : OddBarrier G.toGraph (S : Set (Vertex k n)))
    (hmax : ∀ a b : Vertex k n, a ≠ b → ¬ G.toGraph.Adj a b →
      MatchingOn (G.addEdge (a,b)).toGraph (S : Set (Vertex k n)))
    (c : Fin C.m) (a : Vertex k n) (ha : a ∈ C.D c) :
    blockAround G S C.B a = C.D c := by
  ext b
  simp only [blockAround,Finset.mem_filter,Finset.mem_sdiff,adjacent_eq_true]
  constructor
  · rintro ⟨⟨hb,hn⟩,he | hadj⟩
    · exact he.symm ▸ ha
    · exact C.Dclosed c a ha b hb hadj hn
  · intro hb
    refine ⟨⟨C.Dsub c hb,C.Dout c b hb⟩,?_⟩
    by_cases he : b = a
    · exact Or.inl he
    · right
      by_contra hn
      have hbad := C.no_matching_sup_edge a b (by
        intro d x hx y hy hed hyB
        rcases ((SimpleGraph.edge_adj ..).mp hed).1 with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩
        · have hdc : d = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (C.Ddis d c hne) hx (hxa.symm ▸ ha)
          subst d
          exact hyb.symm ▸ hb
        · have hdc : d = c := by
            by_contra hne
            exact Finset.disjoint_left.mp (C.Ddis d c hne) hx (hxb.symm ▸ hb)
          subst d
          exact hya.symm ▸ ha)
      apply hbad
      simpa only [toGraph_addEdge] using hmax a b (Ne.symm he) hn

/-- One root candidate for each vertex, formed from the edge-maximal
completion of the fixed infeasible state. -/
def completedRootCandidates (G : EdgeListGraph k n) (S : Finset (Vertex k n)) :
    List (Finset (Vertex k n) × Vertex k n) :=
  let B := universalOn G S
  (vertices k n).map (fun r => (blockAround G S B r,r))

theorem completedRootCandidates_length (G : EdgeListGraph k n) (S : Finset (Vertex k n)) :
    (completedRootCandidates G S).length = k+n := by simp [completedRootCandidates]

/-- For a highly repairable state, completion contains a root candidate that
is safe in the original graph. The witness of safety is only used in the proof. -/
theorem exists_safe_completed_candidate (oracle : MatchingOracle k n)
    (hok : MatchingOracleCorrect oracle) (G : EdgeListGraph k n)
    {p : ℕ} (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (X : Finset (Fin k)) (hbad : ¬ Feasible G.toGraph X)
    (hrepair : repairBound k < (bypassRepairSet G.toGraph e X).card) :
    ∃ D r, (D,r) ∈ completedRootCandidates
      (completeState oracle (retainedVertices X) G).graph (retainedVertices X) ∧
      r ∈ D ∧ (D : Set (Vertex k n)) ⊆ retained ∅ ∧ Odd D.card ∧ D.card ≠ 1 ∧
      ∀ Y : Finset (Fin k), Feasible G.toGraph Y ↔
        MatchingOn (rootQuotient G.toGraph D r) (rootState D r (retained Y)) := by
  classical
  let S := retainedVertices (n := n) X
  have hn : ¬ MatchingOn G.toGraph (S : Set (Vertex k n)) := by
    rw [show (S : Set (Vertex k n)) = retained X from coe_retainedVertices X]
    exact fun h => hbad ((feasible_iff_matchingOn _ _).mpr h)
  let R := completeState oracle S G
  have hs := completeState_spec oracle hok S G hn
  obtain ⟨C⟩ := exists_oddBarrier_of_no_matching R.graph.toGraph (S : Set (Vertex k n)) hs.no_matching
  let C₀ := C.ofLE hs.le_graph
  have hS : (S : Set (Vertex k n)) = retained X := coe_retainedVertices X
  let C' := C₀.changeSet hS
  have hB : C'.B.Nonempty := by
    have hp : 0 < (bypassRepairSet G.toGraph e X).card := by omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
    have hj' := (Finset.mem_filter.mp hj).2
    rcases bypass_repair_meets_barrier C' (hedge j) (by trivial) (by trivial) hj' with h | h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  have hm : 2 ≤ C.m := by
    have hb : 0 < C.B.card := by
      exact Finset.card_pos.mpr hB
    have hd := C.defect
    omega
  have hmax (a b : Vertex k n) (hne : a ≠ b) (hn : ¬ R.graph.toGraph.Adj a b) :=
    hs.maximal (a,b) (mem_edgeCandidates (a,b)) hne hn
  have hu := universalOn_eq_barrier R.graph S C hm hmax
  obtain ⟨c,a,_,hr,hD,hlarge,hsafe⟩ := exists_safe_candidate_of_many_repairs
    G.toGraph e hedge X C' hrepair
  let r := fixedPairMate e a
  have he : C'.D c.val = C.D c.val := rfl
  have hr' : r ∈ C.D c.val := by rw [← he]; exact hr
  have hd := blockAround_eq R.graph S C hmax c.val r hr'
  refine ⟨C'.D c.val,r,?_,hr,hD,C'.Dodd c.val,hlarge,hsafe⟩
  unfold completedRootCandidates
  apply List.mem_map.mpr
  exact ⟨r,mem_vertices r,by rw [hu,hd,he]⟩

end MMN
