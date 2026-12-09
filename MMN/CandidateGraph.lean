/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.BarrierSearch
import Mathlib.Data.Finset.Sort

/-!
# Candidate quotient graphs

Defines restriction and relabeling maps for candidate quotients and proves their
injectivity and state correspondence.
-/

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

/-- A finite vertex order for the quotient lemmas in `MMN.SingleBlock`. -/
noncomputable local instance instLinearOrderVertex : LinearOrder (Vertex k n) :=
  LinearOrder.lift' (Fintype.equivFin (Vertex k n)) (Fintype.equivFin (Vertex k n)).injective

/-- The increasing relabelling of retained internal vertices fixes all terminals. -/
def keepEquiv (k : ℕ) (keep : Finset (Fin n)) :
    Vertex k keep.card ≃ (Fin k ⊕ keep) :=
  Equiv.sumCongr (Equiv.refl _) (keep.orderIsoOfFin rfl).toEquiv

def keepMap (k : ℕ) (keep : Finset (Fin n)) : Vertex k keep.card → Vertex k n :=
  fun v => keptEmbedding keep (keepEquiv k keep v)

theorem keepMap_injective (keep : Finset (Fin n)) : Function.Injective (keepMap k keep) :=
  (keptEmbedding keep).injective.comp (keepEquiv k keep).injective

/-- Materialize an induced subgraph with compact internal labels. -/
def restrictInternal (G : EdgeListGraph k n) (keep : Finset (Fin n)) : EdgeListGraph k keep.card :=
  fromAdjacency (fun x y => G.adjacent (keepMap k keep x) (keepMap k keep y))

theorem restrictInternal_toGraph (G : EdgeListGraph k n) (keep : Finset (Fin n)) :
    (restrictInternal G keep).toGraph = G.toGraph.comap (keepMap k keep) := by
  ext x y
  rw [restrictInternal,fromAdjacency_adj]
  simp only [adjacent_eq_true,SimpleGraph.comap_adj]
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun he => h.ne (congrArg (keepMap k keep) he),Or.inl h⟩

/-- The root-neighbor queries are evaluated once, before constructing the
adjacency list. There is at most one call per old vertex. -/
def rootQueryVertices (D : Finset (Vertex k n)) : List (Vertex k n) :=
  (vertices k n).filter (fun y => decide (y ∉ D))

def rootNeighbors (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (D : Finset (Vertex k n)) : List (Vertex k n) :=
  (rootQueryVertices D).filter (fun y => oracle G (insert y D))

private theorem mem_rootNeighbors_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n))) (D : Finset (Vertex k n)) (y : Vertex k n) :
    y ∈ rootNeighbors oracle G D ↔ y ∉ D ∧ MatchingOn G.toGraph ((D : Set (Vertex k n)) ∪ {y}) := by
  have he : ((insert y D : Finset (Vertex k n)) : Set (Vertex k n)) =
      (D : Set (Vertex k n)) ∪ {y} := by
    ext z
    simp [or_comm]
  simp only [rootNeighbors,rootQueryVertices,List.mem_filter,mem_vertices,true_and,decide_eq_true_eq]
  rw [hok (insert y D),he]

def rootAdjacency (G : EdgeListGraph k n) (r : Vertex k n)
    (neighbors : List (Vertex k n)) (x y : Vertex k n) : Bool :=
  if x = y then false
  else if x = r then decide (y ∈ neighbors)
  else if y = r then decide (x ∈ neighbors)
  else G.adjacent x y

private theorem rootAdjacency_correct_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n))) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (x y : Vertex k n) (hx : x ∉ D ∨ x = r) (hy : y ∉ D ∨ y = r) :
    rootAdjacency G r (rootNeighbors oracle G D) x y = true ↔
      (rootQuotient G.toGraph D r).Adj x y := by
  by_cases he : x = y
  · subst y
    simp [rootAdjacency]
  · by_cases hxr : x = r
    · subst x
      have hyD : y ∉ D := hy.resolve_right (Ne.symm he)
      rw [rootAdjacency,if_neg he,if_pos rfl,decide_eq_true_eq,mem_rootNeighbors_on oracle G hok,
        rootQuotient_adj_root G.toGraph D r hr hyD]
      simp [hyD]
    · by_cases hyr : y = r
      · subst y
        have hxD : x ∉ D := hx.resolve_right hxr
        rw [rootAdjacency,if_neg he,if_neg hxr,if_pos rfl,decide_eq_true_eq,
          mem_rootNeighbors_on oracle G hok]
        rw [show (rootQuotient G.toGraph D r).Adj x r ↔ (rootQuotient G.toGraph D r).Adj r x from
          ⟨fun h => h.symm,fun h => h.symm⟩,rootQuotient_adj_root G.toGraph D r hr hxD]
        simp [hxD]
      · rw [rootAdjacency,if_neg he,if_neg hxr,if_neg hyr,adjacent_eq_true,
          rootQuotient_adj_outside G.toGraph D r hr (hx.resolve_right hxr) (hy.resolve_right hyr)]

/-- The compact graph uses the retained internal vertices as its internal labels. -/
def materializeRoot (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (D : Finset (Vertex k n)) (r : Vertex k n) : EdgeListGraph k (rootKeep D r).card :=
  let neighbors := rootNeighbors oracle G D
  let keep := rootKeep D r
  fromAdjacency (fun x y => rootAdjacency G r neighbors (keepMap k keep x) (keepMap k keep y))

private theorem keepMap_outside_or_root (D : Finset (Vertex k n)) (r : Vertex k n)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (x : Vertex k (rootKeep D r).card) :
    keepMap k (rootKeep D r) x ∉ D ∨ keepMap k (rootKeep D r) x = r := by
  cases x with
  | inl t =>
    left
    intro h
    have ht := hD h
    change t ∈ (∅ : Finset (Fin k)) at ht
    simpa using ht
  | inr i =>
    exact (Finset.mem_filter.mp ((rootKeep D r).orderIsoOfFin rfl i).property).2

private theorem materializeRoot_toGraph_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n))) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) :
    (materializeRoot oracle G D r).toGraph =
      (rootQuotient G.toGraph D r).comap (keepMap k (rootKeep D r)) := by
  ext x y
  rw [materializeRoot,fromAdjacency_adj]
  simp only [SimpleGraph.comap_adj]
  have hx := keepMap_outside_or_root D r hD x
  have hy := keepMap_outside_or_root D r hD y
  rw [rootAdjacency_correct_on oracle G hok D r hr _ _ hx hy,
    rootAdjacency_correct_on oracle G hok D r hr _ _ hy hx]
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun he => h.ne (congrArg (keepMap k (rootKeep D r)) he),Or.inl h⟩

theorem feasible_materializeRoot_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n))) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (X : Finset (Fin k)) :
    Feasible (materializeRoot oracle G D r).toGraph X ↔
      MatchingOn (rootQuotient G.toGraph D r) (rootState D r (retained X)) := by
  rw [feasible_iff_matchingOn,materializeRoot_toGraph_on oracle G hok D r hr hD]
  let e := keepEquiv k (rootKeep D r)
  have hpre : e ⁻¹' quotientState X = retained X := by
    ext v
    cases v <;> rfl
  have htransport := matchingOn_comap_equiv e (rootCandidate G.toGraph D r) (quotientState X)
  rw [hpre] at htransport
  exact htransport.trans (rootCandidate_matching_iff G.toGraph D r hD X)

theorem mem_rootNeighbors (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (D : Finset (Vertex k n)) (y : Vertex k n) :
    y ∈ rootNeighbors oracle G D ↔ y ∉ D ∧ MatchingOn G.toGraph ((D : Set (Vertex k n)) ∪ {y}) :=
  mem_rootNeighbors_on oracle G (hok G) D y

theorem feasible_materializeRoot (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (X : Finset (Fin k)) :
    Feasible (materializeRoot oracle G D r).toGraph X ↔
      MatchingOn (rootQuotient G.toGraph D r) (rootState D r (retained X)) :=
  feasible_materializeRoot_on oracle G (hok G) D r hr hD X

/-- Regardless of the equivalence test, every state of a legitimate root
candidate is a state of the original graph. -/
theorem feasible_of_materializeRoot (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (X : Finset (Fin k))
    (h : Feasible (materializeRoot oracle G D r).toGraph X) : Feasible G.toGraph X := by
  have hsub : (D : Set (Vertex k n)) ⊆ retained X := by
    intro v hv
    have hi := hD hv
    cases v with
    | inl t => exact False.elim (by simpa [retained] using hi)
    | inr i => trivial
  exact (feasible_iff_matchingOn _ _).mpr (matchingOn_of_rootQuotient G.toGraph D r hr
    (retained X) hsub ((feasible_materializeRoot oracle hok G D r hr hD X).mp h))

/-- Each attempted root requires exactly one oracle decision per member of
this query list, irrespective of the number of successful queries. -/
theorem rootQueryVertices_length_le (D : Finset (Vertex k n)) :
    (rootQueryVertices D).length ≤ k+n := by
  unfold rootQueryVertices
  exact (List.length_filter_le ..).trans (le_of_eq (vertices_length k n))

/-- For a nonsingleton odd internal block, compact relabelling removes at
least two internal vertices. -/
theorem rootKeep_card_add_two_le (D : Finset (Vertex k n)) (r : Vertex k n)
    (hr : r ∈ D) (hD : (D : Set (Vertex k n)) ⊆ retained ∅)
    (hodd : Odd D.card) (hlarge : D.card ≠ 1) : (rootKeep D r).card + 2 ≤ n := by
  let e : Fin n ↪ Vertex k n := ⟨Sum.inr,Sum.inr_injective⟩
  let U := retainedVertices (n := n) (∅ : Finset (Fin k))
  have hU : U = Finset.univ.map e := by
    ext v
    cases v with
    | inl t => simp [U,retainedVertices,retainedBool,e]
    | inr i => simp [U,retainedVertices,retainedBool,e]
  have hUc : U.card = n := by rw [hU,Finset.card_map]; simp
  have hsub : D ⊆ U := fun x hx => (mem_retainedVertices ∅ x).mpr (hD hx)
  have he : (rootKeep D r).map e = rootReplacementVertices U D r := by
    ext v
    rw [mem_rootReplacementVertices]
    cases v with
    | inl t => simp [e,rootState,U,retainedVertices,retainedBool]
    | inr i => simp [e,rootKeep,rootState,U,retainedVertices,retainedBool]
  have hc := rootReplacementVertices_card_add_two_le U D r hsub hr hodd hlarge
  rw [← he,Finset.card_map,hUc] at hc
  exact hc

theorem rootAdjacency_correct (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (x y : Vertex k n) (hx : x ∉ D ∨ x = r) (hy : y ∉ D ∨ y = r) :
    rootAdjacency G r (rootNeighbors oracle G D) x y = true ↔
      (rootQuotient G.toGraph D r).Adj x y :=
  rootAdjacency_correct_on oracle G (hok G) D r hr x y hx hy

theorem materializeRoot_toGraph (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) :
    (materializeRoot oracle G D r).toGraph =
      (rootQuotient G.toGraph D r).comap (keepMap k (rootKeep D r)) :=
  materializeRoot_toGraph_on oracle G (hok G) D r hr hD

end MMN
