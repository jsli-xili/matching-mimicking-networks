/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedQuarticLocal
import MMN.ReductionPotential
import MMN.CandidateSearch
import MMN.WeightedRepair
import MMN.MaterializedContraction
import MMN.PrincipalMatchingQueries
import MMN.CutGraphAdapter

/-! # Graph reductions

A selected pair either supplies a missing cross edge or can be deleted.
The progress measure counts distinct oriented edges, independently of
repetitions in the edge-list representation.
-/

namespace MMN.RandomizedQuartic
open EdgeListGraph

variable {k n : ℕ}

def missingCrossEdge (G : EdgeListGraph k n) (i j : Fin n) : Option (Edge k n) :=
  (firstSuccess (fun e => crossBool G (.inr i) (.inr j) e.1 e.2 &&
    !G.adjacent e.1 e.2) (edgeCandidates k n)).value

theorem missingCrossEdge_some (G : EdgeListGraph k n) (i j : Fin n)
    (e : Edge k n) (h : missingCrossEdge G i j = some e) :
    CrossAdj G.toGraph (.inr i) (.inr j) e.1 e.2 ∧ ¬ G.toGraph.Adj e.1 e.2 := by
  unfold missingCrossEdge at h
  have ht := (firstSuccess_sound _ _ e h).2
  change (crossBool G (.inr i) (.inr j) e.1 e.2 && !G.adjacent e.1 e.2) = true at ht
  simp only [Bool.and_eq_true] at ht
  obtain ⟨hc, hn⟩ := ht
  refine ⟨(crossBool_eq_true ..).mp hc, fun ha => ?_⟩
  have he := (G.adjacent_eq_true e.1 e.2).mpr ha
  simp [he] at hn

theorem missingCrossEdge_none (G : EdgeListGraph k n) (i j : Fin n)
    (h : missingCrossEdge G i j = none) :
    ∀ a b, CrossAdj G.toGraph (.inr i) (.inr j) a b → G.toGraph.Adj a b := by
  intro a b hab
  unfold missingCrossEdge at h
  have hf := (firstSuccess_none_iff _ _).mp h (a,b) (mem_edgeCandidates (a,b))
  change (crossBool G (.inr i) (.inr j) a b && !G.adjacent a b) = false at hf
  have ht := (crossBool_eq_true G (.inr i) (.inr j) a b).mpr hab
  have he : G.adjacent a b = true := by
    cases hx : G.adjacent a b with
    | false => simp [ht,hx] at hf
    | true => rfl
  exact (G.adjacent_eq_true a b).mp he

/-- The selected pair produces exactly one graph operation. -/
def reducePair (G : EdgeListGraph k n) (i j : Fin n) : GraphWithSize k :=
  match missingCrossEdge G i j with
  | some e => ⟨n,G.addEdge e⟩
  | none => ⟨_,deleteInternalPair G i j⟩

def orientedEdges (G : EdgeListGraph k n) : Finset (Edge k n) :=
  Finset.univ.filter (fun e => G.adjacent e.1 e.2 = true)

theorem orientedEdges_card_le (G : EdgeListGraph k n) :
    (orientedEdges G).card ≤ (k+n)*(k+n) := by
  have h := Finset.card_le_univ (orientedEdges G)
  simpa [EdgeListGraph.Edge, Vertex, Fintype.card_prod, Fintype.card_sum] using h

theorem orientedEdges_card_add_lt (G : EdgeListGraph k n) (e : Edge k n)
    (hne : e.1 ≠ e.2) (hnew : ¬ G.toGraph.Adj e.1 e.2) :
    (orientedEdges G).card < (orientedEdges (G.addEdge e)).card := by
  have hs : orientedEdges G ⊆ orientedEdges (G.addEdge e) := by
    intro a ha
    simp only [orientedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      adjacent_eq_true] at ha ⊢
    exact G.le_addEdge e ha
  have he : e ∈ orientedEdges (G.addEdge e) := by
    simp only [orientedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      adjacent_eq_true]
    exact G.addEdge_adj e hne
  have hnot : e ∉ orientedEdges G := by
    simpa [orientedEdges] using hnew
  apply Finset.card_lt_card
  refine lt_of_le_of_ne hs ?_
  intro heq
  exact hnot (heq.symm ▸ he)

/-- Both possible operations preserve every state. -/
theorem reducePair_spec (G : EdgeListGraph k n) (i j : Fin n)
    (hij : G.toGraph.Adj (.inr i) (.inr j))
    (hno : ∀ X : Finset (Fin k), ¬ Feasible G.toGraph X →
      ¬ MatchingOn (clonePair G.toGraph (.inr i) (.inr j)) (cloneState (retained X))) :
    Equivalent G.toGraph (reducePair G i j).2.toGraph ∧
      ((reducePair G i j).1 + 2 ≤ n ∨
        ((reducePair G i j).1 = n ∧
          (orientedEdges G).card < (orientedEdges (reducePair G i j).2).card)) := by
  cases h : missingCrossEdge G i j with
  | none =>
    have hne : i ≠ j := fun he => hij.ne (show (Sum.inr i : Vertex k n) = Sum.inr j from congrArg Sum.inr he)
    have hred : reducePair G i j = ⟨(pairKeep i j).card, deleteInternalPair G i j⟩ := by
      unfold reducePair
      rw [h]
    rw [hred]
    exact ⟨feasible_deleteInternalPair G i j hij (missingCrossEdge_none G i j h),
      Or.inl (le_of_eq (pairKeep_card i j hne))⟩
  | some e =>
    obtain ⟨⟨ha,hb,hne,hcross⟩,hnew⟩ := missingCrossEdge_some G i j e h
    have hs : Equivalent G.toGraph (G.addEdge e).toGraph := by
      rcases hcross with ⟨hau,hvb⟩ | ⟨hav,hub⟩
      · exact safe_cross_add_edgeList G _ _ _ _ ha hb hne hau hvb.symm hno
      · rw [toGraph_addEdge]
        rw [SimpleGraph.edge_comm e.1 e.2]
        exact safe_cross_add G.toGraph _ _ _ _ hb ha hne.symm hub.symm hav hno
    have hred : reducePair G i j = ⟨n, G.addEdge e⟩ := by
      unfold reducePair
      rw [h]
    rw [hred]
    exact ⟨hs,Or.inr ⟨rfl,orientedEdges_card_add_lt G e hne hnew⟩⟩

/-- Repair support in the numerical representation is bounded by the bypass
repair set, since a clone matching projects to a bypass matching. -/
theorem numericalRepairSupport_le {p : ℕ} {F A : Type*} [Field F] [DecidableEq F]
    (G : SimpleGraph (Vertex k n)) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (col : Fin p → A → F) (row : (A → F) →ₗ[F] F) (X : Finset (Fin k))
    (hs : ∀ j, row (col j) ≠ 0 →
      MatchingOn (clonePair G (.inr (pair (j,false))) (.inr (pair (j,true))))
        (cloneState (retained X))) :
    (Finset.univ.filter (fun j => row (col j) ≠ 0)).card ≤ (bypassRepairSet G pair X).card := by
  classical
  apply Finset.card_le_card
  intro j hj
  have hc := hs j (Finset.mem_filter.mp hj).2
  have hp := matchingOn_clone_to_bypass (hedge j).ne
    (show Sum.inr (pair (j,false)) ∈ retained X from trivial)
    (show Sum.inr (pair (j,true)) ∈ retained X from trivial) hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩

/-- Run column marking and perform the graph reduction on its actual choice. -/
def selectAndReduce {p : ℕ} {F A : Type*} [Field F] [DecidableEq F] [DecidableEq A]
    (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (is : List A) (col : Fin p → A → F) (R : ℕ) : Option (GraphWithSize k) :=
  (selectUnmarked is col R Finset.univ).map (fun j => reducePair G (pair (j,false)) (pair (j,true)))

theorem selectAndReduce_spec {p : ℕ} {F A : Type*} [Field F] [DecidableEq F]
    [Fintype A] [DecidableEq A]
    (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (is : List A) (hmem : ∀ i : A, i ∈ is) (hlen : is.length = Fintype.card A)
    (col : Fin p → A → F) (row : Finset (Fin k) → (A → F) →ₗ[F] F)
    (R : ℕ) (hlarge : R * Fintype.card A < p)
    (hrep : ∀ X j, ¬ Feasible G.toGraph X →
      (MatchingOn (clonePair G.toGraph (.inr (pair (j,false))) (.inr (pair (j,true))))
        (cloneState (retained X)) ↔ row X (col j) ≠ 0))
    (hbound : ∀ X, ¬ Feasible G.toGraph X → (bypassRepairSet G.toGraph pair X).card ≤ R) :
    ∃ H, selectAndReduce G pair is col R = some H ∧ Equivalent G.toGraph H.2.toGraph ∧
      (H.1 + 2 ≤ n ∨ (H.1 = n ∧ (orientedEdges G).card < (orientedEdges H.2).card)) := by
  classical
  have hsparse (X : Finset (Fin k)) (hx : ¬ Feasible G.toGraph X) :
      (Finset.univ.filter (fun j => row X (col j) ≠ 0)).card ≤ R :=
    (numericalRepairSupport_le G.toGraph pair hedge col (row X) X
      (fun j => (hrep X j hx).mpr)).trans (hbound X hx)
  obtain ⟨j,hj,_,hsafe⟩ := selectUnmarked_clone_safe G.toGraph
    (fun j => .inr (pair (j,false))) (fun j => .inr (pair (j,true)))
    col row is hmem hlen Finset.univ R (by simpa using hlarge)
    (fun X j _ hx => (hrep X j hx).mp) hsparse
  refine ⟨reducePair G (pair (j,false)) (pair (j,true)), ?_,
    reducePair_spec G _ _ (hedge j) hsafe⟩
  simp [selectAndReduce,hj]

/-- The determinant slice is invariant under the choices of finite
    enumeration and decidable equality instances on the index type. -/
private theorem slice_det_transport {I E : Type*}
    {d d' : DecidableEq I} {f f' : Fintype I}
    {w : E → ℕ} {M : Matrix I I (MvPolynomial E ℤ)}
    (h : weightSlice w 2 (@Matrix.det I d f (MvPolynomial E ℤ) _ M) ≠ 0) :
    weightSlice w 2 (@Matrix.det I d' f' (MvPolynomial E ℤ) _ M) ≠ 0 := by
  have hd : d = d' := by
    funext a b
    exact Subsingleton.elim _ _
  have hf : f = f' := Subsingleton.elim _ _
  cases hd
  cases hf
  exact h

set_option maxHeartbeats 1000000 in
set_option diagnostics true in
private theorem singleCrossing_of_stateSlices
    [LinearOrder (Vertex k n)]
    (G : SimpleGraph (Vertex k n)) (D : Finset (Vertex k n))
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (hodd : Odd D.card)
    (hs : ∀ (X : Finset (Fin k)) [Fintype (retained (n := n) X)],
      Feasible G X → weightSlice (cutIndicator (D : Set (Vertex k n))) 2
        ((integerTutteMatrix G).submatrix (Subtype.val : retained X → Vertex k n)
          Subtype.val).det ≠ 0) :
    ∀ X, Feasible G X → SingleCrossingMatching G (D : Set (Vertex k n)) (retained X) := by
  intro X hX
  classical
  letI fy : Fintype (retained (n := n) X) := Fintype.ofFinite _
  letI : Fintype (Sym2 (retained (n := n) X)) := Fintype.ofFinite _
  have hDX : (D : Set (Vertex k n)) ⊆ retained X := by
    intro v hv
    have hi := hD hv
    cases v with
    | inl t => simp [retained] at hi
    | inr i => trivial
  have ho : Odd (D : Set (Vertex k n)).ncard := by
    simpa only [Set.ncard_coe_finset] using hodd
  have hslice := @hs X fy hX
  refine singleCrossingMatching_of_cutPrincipalSlice
    (G := G) (D := (D : Set (Vertex k n))) (Y := retained X) hDX ho ?_
  exact slice_det_transport
    (I := retained (n := n) X) (E := Sym2 (Vertex k n))
    (w := cutIndicator (D : Set (Vertex k n)))
    (M := (integerTutteMatrix G).submatrix (Subtype.val : retained X → Vertex k n)
      Subtype.val) hslice

set_option maxHeartbeats 4000000 in
set_option diagnostics true in
/-- A safe contraction computed using principal determinant decisions. -/
theorem materializeRoot_of_principalSlices
    [LinearOrder (Vertex k n)] [Fintype (Sym2 (Vertex k n))]
    (G : EdgeListGraph k n) [DecidableRel G.toGraph.Adj]
    (x : Sym2 (Vertex k n) → ℤ) (hx : principalGood G.toGraph x)
    (D : Finset (Vertex k n)) (r : Vertex k n) (hr : r ∈ D)
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) (hodd : Odd D.card) (hlarge : D.card ≠ 1)
    (hs : ∀ (X : Finset (Fin k)) [Fintype (retained (n := n) X)],
      Feasible G.toGraph X → weightSlice (cutIndicator (D : Set (Vertex k n))) 2
        ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : retained X → Vertex k n)
          Subtype.val).det ≠ 0) :
    Equivalent G.toGraph (materializeRoot (fun _ => principalDecision G.toGraph x) G D r).toGraph ∧
      (rootKeep D r).card + 2 ≤ n := by
  have hcross : ∀ X, Feasible G.toGraph X →
      SingleCrossingMatching G.toGraph (D : Set (Vertex k n)) (retained X) :=
    singleCrossing_of_stateSlices G.toGraph D hD hodd hs
  have htest : ∀ S : Finset (Vertex k n),
      principalDecision G.toGraph x S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n)) :=
    principalDecision_complete G.toGraph x hx
  constructor
  · exact equivalent_materializeRoot_of_singleCrossing G (principalDecision G.toGraph x)
      htest D r hr hD hcross
  · exact rootKeep_card_add_two_le D r hr hD hodd hlarge

end MMN.RandomizedQuartic
