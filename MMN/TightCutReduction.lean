/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedInput
import MMN.TightCutRepair
import MMN.DeficiencyBarrier

/-! # The cut returned by the solver

A returned side consists of the root endpoint and a nonempty collection of
whole internal pairs. Its other matching endpoint lies outside. The same
geometry supplies the domain of the root contraction.
-/

namespace MMN.RandomizedQuartic.CutSearch

variable {k n p : ℕ}

/-- Retain the identity of the quotient query whose solution was returned. -/
theorem scanCuts_found (c : Vertex k p → Vertex k p → ℕ) (s : ℕ)
    (qs : List (Query p)) (q : Query p) (B : Vertex k p → Bool)
    (h : scanCuts c s qs = some (some (q,B))) :
    ∃ A, q ∈ qs ∧ solveQuery q c = some A ∧ IsSTSide A ∧ B = liftSide q A := by
  induction qs with
  | nil => simp [scanCuts] at h
  | cons a as ih =>
    cases ha : solveQuery a c with
    | none => simp [scanCuts,ha] at h
    | some A =>
      by_cases hl : cutWeight (quotientCapacity a c) A < s
      · simp [scanCuts,ha,hl] at h
      · by_cases he : cutWeight (quotientCapacity a c) A = s
        · have hh : (a,liftSide a A) = (q,B) := by simpa [scanCuts,ha,hl,he] using h
          obtain ⟨hq,hB⟩ := Prod.mk.inj hh
          subst q
          subst B
          exact ⟨A,by simp,ha,(solveQuery_minimum a c A ha).1,rfl⟩
        · have ht : scanCuts c s as = some (some (q,B)) := by
            simpa [scanCuts,ha,hl,he] using h
          obtain ⟨D,hq,hsol,hst,hB⟩ := ih ht
          exact ⟨D,by simp [hq],hsol,hst,hB⟩

@[simp] theorem mem_graphCutVertices (pair : Fin p × Bool ≃ Fin n)
    (B : Vertex k p → Bool) (v : Vertex k p) :
    pairedVertexEquiv pair v ∈ graphCutVertices pair B ↔ B v = true := by
  simp [graphCutVertices]

/-- An admissible side contains only internal vertices and has odd order at
least three. Count the complete pairs separately from its crossing root. -/
theorem candidate_graph_shape (pair : Fin p × Bool ≃ Fin n)
    (B : Vertex k p → Bool) (hB : Candidate B) :
    (graphCutVertices pair B : Set (MMN.Vertex k n)) ⊆ retained ∅ ∧
      Odd (graphCutVertices pair B).card ∧ 3 ≤ (graphCutVertices pair B).card := by
  classical
  obtain ⟨hT,i,b,j,hji,hin,hout,hpairs,hj⟩ := hB
  let e : (Fin p × Bool) ↪ MMN.Vertex k n :=
    ⟨fun z => .inr (pair z), fun _ _ h => pair.injective (Sum.inr.inj h)⟩
  let S : Finset (Fin p) := Finset.univ.filter (fun a => a ≠ i ∧ B (.inr (a,false)) = true)
  let W : Finset (MMN.Vertex k n) := (S ×ˢ (Finset.univ : Finset Bool)).map e
  have hW (a : Fin p) (d : Bool) : e (a,d) ∈ W ↔ a ≠ i ∧ B (.inr (a,false)) = true := by
    constructor
    · intro h
      obtain ⟨z,hz,hze⟩ := Finset.mem_map.mp h
      have he := e.injective hze
      subst z
      exact (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
    · intro h
      exact Finset.mem_map.mpr ⟨(a,d),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,rfl⟩
  have hroot : e (i,b) ∉ W := fun h => ((hW i b).mp h).1 rfl
  have heq : graphCutVertices pair B = insert (e (i,b)) W := by
    ext v
    obtain ⟨z,rfl⟩ := (pairedVertexEquiv pair).surjective v
    cases z with
    | inl t =>
      have hn : (pairedVertexEquiv pair (.inl t)) ∉ W := by
        intro h
        obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
        change Sum.inr (pair u) = Sum.inl t at hu
        cases hu
      rw [mem_graphCutVertices,hT t,Finset.mem_insert]
      change (Sum.inl t : MMN.Vertex k n) ∉ W at hn
      simp [hn,e,pairedVertexEquiv]
    | inr z =>
      obtain ⟨a,d⟩ := z
      have hm : e (a,d) ∈ graphCutVertices pair B ↔ B (.inr (a,d)) = true :=
        mem_graphCutVertices pair B (.inr (a,d))
      change e (a,d) ∈ graphCutVertices pair B ↔ e (a,d) ∈ insert (e (i,b)) W
      rw [hm,Finset.mem_insert,hW,e.injective.eq_iff,Prod.mk.injEq]
      by_cases hai : a = i
      · subst a
        by_cases hdb : d = b
        · simp [hdb,hin]
        · have hd : d = !b := by cases b <;> cases d <;> simp_all
          simp [hd,hout,hdb]
      · have hb : B (.inr (a,d)) = B (.inr (a,false)) := by
          cases d
          · rfl
          · exact (hpairs a hai).symm
        simp [hai,hb]
  have hc : (graphCutVertices pair B).card = S.card*2+1 := by
    rw [heq,Finset.card_insert_of_notMem hroot,Finset.card_map,Finset.card_product]
    simp
  have hS : 0 < S.card := Finset.card_pos.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji,hj⟩⟩
  refine ⟨?_,⟨S.card,by omega⟩,by omega⟩
  intro v hv
  obtain ⟨z,rfl⟩ := (pairedVertexEquiv pair).surjective v
  cases z with
  | inl t =>
    have he := (mem_graphCutVertices pair B (.inl t)).mp hv
    rw [hT t] at he
    contradiction
  | inr z => trivial

def returnedRoot (pair : Fin p × Bool ≃ Fin n) (q : Query p) : MMN.Vertex k n :=
  .inr (pair (q.crossing,q.orientation))

theorem returnedCut_shape (pair : Fin p × Bool ≃ Fin n)
    (c : Vertex k p → Vertex k p → ℕ) (s : ℕ) (q : Query p) (B : Vertex k p → Bool)
    (h : findTightCut c s = some (some (q,B))) :
    returnedRoot (k := k) pair q ∈ graphCutVertices pair B ∧
      (graphCutVertices pair B : Set (MMN.Vertex k n)) ⊆ retained ∅ ∧
      Odd (graphCutVertices pair B).card ∧ (graphCutVertices pair B).card ≠ 1 := by
  obtain ⟨A,hq,_,hA,rfl⟩ := scanCuts_found c s (queries p) q B h
  have hc := lift_candidate (k := k) q (queries_distinct hq) A hA
  obtain ⟨hD,ho,hl⟩ := candidate_graph_shape pair _ hc
  refine ⟨?_,hD,ho,by omega⟩
  change pairedVertexEquiv pair (.inr (q.crossing,q.orientation)) ∈ _
  apply (mem_graphCutVertices pair _ _).mpr
  cases hb : q.orientation <;> simpa [liftSide,label,hb,source] using hA.1

end MMN.RandomizedQuartic.CutSearch

namespace MMN.RandomizedQuartic
open EdgeListGraph
open scoped BigOperators

variable {k n p : ℕ}

/-- Apply the root operation to the side and query returned by the solver. -/
def contractReturnedCut (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (q : CutSearch.Query p) (B : CutSearch.Vertex k p → Bool)
    (x : Sym2 (Vertex k n) → ℤ) : GraphWithSize k :=
  ⟨_,materializeRoot (fun _ => edgeListPrincipalDecision G x) G
    (CutSearch.graphCutVertices pair B) (CutSearch.returnedRoot pair q)⟩

theorem contractReturnedCut_spec (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (c : CutSearch.Vertex k p → CutSearch.Vertex k p → ℕ) (s N : ℕ)
    (q : CutSearch.Query p) (B : CutSearch.Vertex k p → Bool)
    (h : CutSearch.findTightCut c s = some (some (q,B)))
    (x : Sym2 (Vertex k n) → ℤ) (hx : edgeListPrincipalGood G x) (hN : k+n ≤ N)
    (hs : letI := vertexOrder k n; ∀ (X : Finset (Fin k)) [Fintype (retained (n := n) X)],
      Feasible G.toGraph X → weightSlice (cutIndicator (CutSearch.graphCutVertices pair B : Set _)) 2
        ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : retained X → Vertex k n)
          Subtype.val).det ≠ 0) :
    RoundSuccess N ⟨n,G⟩ (some (contractReturnedCut G pair q B x)) := by
  letI := vertexOrder k n
  letI := edgeListAdjDecidable G
  obtain ⟨hr,hD,ho,hl⟩ := CutSearch.returnedCut_shape pair c s q B h
  obtain ⟨he,hsize⟩ := materializeRoot_of_principalSlices G x hx
    (CutSearch.graphCutVertices pair B) (CutSearch.returnedRoot pair q) hr hD ho hl hs
  have hp := graphProgress_step N ⟨n,G⟩ (contractReturnedCut G pair q B x) hN (Or.inl hsize)
  exact ⟨he,hp⟩

/-- Perfect matchings on finite active sets have even order. -/
private theorem matchingOn_even_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set V) (h : MatchingOn G S) : Even S.ncard := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨M,hM⟩ := (matchingOn_iff_exists_perfectMatching G S).mp h
  have he := hM.even_card
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at he
  exact he

/-- A bypass removes exactly two active vertices, so it cannot repair a state
of odd order. This handles the states for which no even-deficiency bound is
available. -/
theorem bypassRepairSet_empty_of_odd (G : SimpleGraph (Vertex k n))
    (pair : Fin p × Bool ≃ Fin n) (X : Finset (Fin k))
    (hodd : ¬ Even (retained (n := n) X).ncard) : bypassRepairSet G pair X = ∅ := by
  classical
  ext j
  simp only [Finset.notMem_empty,iff_false]
  intro hj
  let u : Vertex k n := .inr (pair (j,false))
  let v : Vertex k n := .inr (pair (j,true))
  let S := retainedVertices (n := n) X
  have hu : u ∈ S := (mem_retainedVertices X u).mpr trivial
  have hv : v ∈ S := (mem_retainedVertices X v).mpr trivial
  have hne : u ≠ v := by
    intro h
    have he := pair.injective (Sum.inr.inj h)
    have hh := congrArg Prod.snd he
    simp at hh
  have hm : MatchingOn (bypass G u v) (retained X ∩ away u v) := (Finset.mem_filter.mp hj).2
  have hset : (removePair S u v : Set (Vertex k n)) = retained X ∩ away u v := by
    ext a
    simp only [Finset.mem_coe,mem_removePair,S,mem_retainedVertices,Set.mem_inter_iff,away,Set.mem_setOf_eq]
  have he := matchingOn_even_order _ _ hm
  rw [← hset,Set.ncard_coe_finset] at he
  have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
  have hc : (removePair S u v).card+2 = S.card := by
    unfold removePair
    have h1 := Finset.card_erase_add_one hv'
    have h2 := Finset.card_erase_add_one hu
    omega
  apply hodd
  rw [← coe_retainedVertices X,Set.ncard_coe_finset]
  change Even S.card
  obtain ⟨a,ha⟩ := he
  exact ⟨a+1,by omega⟩

/-- After an unsuccessful tight-cut search, the repair bound applies to
every infeasible state, including states of odd order. -/
theorem bypass_repair_bound_all_states (G : SimpleGraph (Vertex k n))
    (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ i, G.Adj (.inr (pair (i,false))) (.inr (pair (i,true))))
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (hk : 2 ≤ k)
    (hsym : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, ¬ G.Adj x y → w x y = 0)
    (hdeg : ∀ x ∈ retained (k := k) (n := n) ∅, weightedDegree w x = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hlower : ∀ B, CutSearch.Candidate B → 2*(k-1)+1 ≤
      CutSearch.cutWeight (CutSearch.pairedCapacity pair w) B)
    (hsearch : CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) = some none)
    (X : Finset (Fin k)) (hX : ¬ Feasible G X) :
    (bypassRepairSet G pair X).card ≤ 2*k*(k-2)+r := by
  classical
  by_cases he : Even (retained (n := n) X).ncard
  · obtain ⟨C,hC⟩ := exists_even_deficiency_barrier G (retained X) he
      (fun h => hX ((feasible_iff_matchingOn G X).mpr h))
    exact CutSearch.bypass_repair_bound_of_search G pair hedge w r hk hsym hsupp hdeg hterm
      hlower hsearch X C hC
  · rw [bypassRepairSet_empty_of_odd G pair X he,Finset.card_empty]
    exact Nat.zero_le _

end MMN.RandomizedQuartic
