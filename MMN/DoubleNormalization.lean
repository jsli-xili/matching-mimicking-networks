/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.Normalization
import MMN.MatchingExtraction

/-! # Normalization by two copies

The only inter-copy edges join corresponding optional vertices. A perfect
matching of the doubled graph finds a feasible state of the original graph.
-/
namespace MMN.RandomizedQuartic

variable {V : Type*}

def doubleGraph (G : SimpleGraph V) (T : Set V) : SimpleGraph (Bool × V) where
  Adj x y := if x.1 = y.1 then G.Adj x.2 y.2 else x.2 = y.2 ∧ x.2 ∈ T
  symm := by
    constructor
    intro x y h
    by_cases he : x.1 = y.1
    · simp only [ite_eq_left he, ite_eq_left he.symm] at h ⊢
      exact h.symm
    · have hne : y.1 ≠ x.1 := Ne.symm he
      simp only [if_neg he,if_neg hne] at h ⊢
      exact ⟨h.1.symm,h.1 ▸ h.2⟩
  loopless.irrefl x h := by
    simpa using h

@[simp] theorem doubleGraph_same (G : SimpleGraph V) (T : Set V) (b : Bool) (u v : V) :
    (doubleGraph G T).Adj (b,u) (b,v) ↔ G.Adj u v := by simp [doubleGraph]

theorem doubleGraph_cross (G : SimpleGraph V) (T : Set V) (a b : Bool) (h : a ≠ b)
    (u v : V) : (doubleGraph G T).Adj (a,u) (b,v) ↔ u = v ∧ u ∈ T := by
  simp [doubleGraph,h]

/-- Extend the matching of a feasible state to both copies. -/
theorem matchingOn_double_of_state (G : SimpleGraph V) (T S : Set V)
    (hcover : ∀ v, v ∉ T → v ∈ S) (hS : MatchingOn G S) :
    MatchingOn (doubleGraph G T) Set.univ := by
  classical
  obtain ⟨f,hf,hm⟩ := hS
  let p : Bool × V → Bool × V := fun x => if x.2 ∈ S then (x.1,f x.2) else (!x.1,x.2)
  refine ⟨p,?_,?_⟩
  · rintro ⟨b,v⟩
    by_cases hv : v ∈ S
    · have hfv := (hm v hv).2
      simp [p,hv,hfv,hf v]
    · simp [p,hv]
  · rintro ⟨b,v⟩ _
    refine ⟨?_,Set.mem_univ _⟩
    by_cases hv : v ∈ S
    · simpa [p,hv] using (hm v hv).1
    · have ht : v ∈ T := by by_contra h; exact hv (hcover v h)
      cases b <;> simp [p,hv,doubleGraph,ht]

/-- The first-copy vertices matched inside that copy are the retained state. -/
def firstCopyState (p : Bool × V → Bool × V) : Set V :=
  {v | (p (false,v)).1 = false}

def firstCopyPartner (p : Bool × V → Bool × V) (v : V) : V :=
  if (p (false,v)).1 = false then (p (false,v)).2 else v

/-- This projection uses the actual returned partner involution. -/
theorem firstCopyState_spec (G : SimpleGraph V) (T : Set V)
    (p : Bool × V → Bool × V) (hp : Function.Involutive p)
    (hm : ∀ x, (doubleGraph G T).Adj x (p x)) :
    (∀ v, v ∉ T → v ∈ firstCopyState p) ∧ MatchingOn G (firstCopyState p) := by
  classical
  let S := firstCopyState p
  let f := firstCopyPartner p
  have hpair (v : V) (hv : v ∈ S) : p (false,v) = (false,f v) := by
    apply Prod.ext
    · exact hv
    · change (p (false,v)).2 = if (p (false,v)).1 = false then (p (false,v)).2 else v
      exact (if_pos (show (p (false,v)).1 = false from hv)).symm
  have hnext (v : V) (hv : v ∈ S) : p (false,f v) = (false,v) := by
    rw [← hpair v hv,hp]
  have hclosed (v : V) (hv : v ∈ S) : f v ∈ S := by
    change (p (false,f v)).1 = false
    rw [hnext v hv]
  refine ⟨?_,f,?_,?_⟩
  · intro v hv
    by_contra hn
    have ha := hm (false,v)
    change ¬ (p (false,v)).1 = false at hn
    have hne : false ≠ (p (false,v)).1 := Ne.symm hn
    have ht : v ∈ T := by
      have he := (doubleGraph_cross G T false (p (false,v)).1 hne v (p (false,v)).2)
      have ha' : (doubleGraph G T).Adj (false,v) ((p (false,v)).1,(p (false,v)).2) := by
        simpa using ha
      exact (he.mp ha').2
    exact hv ht
  · intro v
    by_cases hv : v ∈ S
    · have hc : (p (false,f v)).1 = false := hclosed v hv
      change (if (p (false,f v)).1 = false then (p (false,f v)).2 else f v) = v
      rw [if_pos hc,hnext v hv]
    · have hn : (p (false,v)).1 ≠ false := hv
      have he : f v = v := if_neg hn
      rw [he,he]
  · intro v hv
    have ha := hm (false,v)
    rw [hpair v hv] at ha
    exact ⟨(doubleGraph_same G T false v (f v)).mp ha,hclosed v hv⟩

theorem state_of_matchingOn_double (G : SimpleGraph V) (T : Set V)
    (h : MatchingOn (doubleGraph G T) Set.univ) :
    ∃ S : Set V, (∀ v, v ∉ T → v ∈ S) ∧ MatchingOn G S := by
  obtain ⟨p,hp,hm⟩ := h
  exact ⟨firstCopyState p,firstCopyState_spec G T p hp (fun x => (hm x (Set.mem_univ _)).1)⟩

theorem matchingOn_double_iff (G : SimpleGraph V) (T : Set V) :
    MatchingOn (doubleGraph G T) Set.univ ↔
      ∃ S : Set V, (∀ v, v ∉ T → v ∈ S) ∧ MatchingOn G S := by
  constructor
  · exact state_of_matchingOn_double G T
  · rintro ⟨S,hc,hS⟩; exact matchingOn_double_of_state G T S hc hS

/-- With the original labeled-terminal graph model this decides the existence
of a feasible state, without searching the terminal subsets. -/
theorem double_feasible_iff {k n : ℕ} (G : SimpleGraph (Vertex k n)) :
    MatchingOn (doubleGraph G (Set.range Sum.inl)) Set.univ ↔ ∃ X, Feasible G X := by
  classical
  rw [matchingOn_double_iff]
  constructor
  · rintro ⟨S,hcov,hS⟩
    let X : Finset (Fin k) := Finset.univ.filter (fun t => Sum.inl t ∈ S)
    have he : retained (n := n) X = S := by
      ext v
      cases v with
      | inl t => simp [retained,X]
      | inr i => have hi := hcov (Sum.inr i) (by simp); simpa [retained] using hi
    exact ⟨X,(feasible_iff_matchingOn _ _).mpr (he.symm ▸ hS)⟩
  · rintro ⟨X,hX⟩
    refine ⟨retained X,?_,(feasible_iff_matchingOn _ _).mp hX⟩
    rintro (t|i) h
    · exact False.elim (h ⟨t,rfl⟩)
    · trivial

section EdgeList

open EdgeListGraph

variable {k n : ℕ}

private def doubleIndex (k n : ℕ) : Vertex 0 (2*(k+n)) ≃ Bool × Vertex k n :=
  (Equiv.emptySum (Fin 0) _).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finSumFinEquiv.symm))

private def isTerminal (x : Vertex k n) : Bool :=
  x.elim (fun _ => true) (fun _ => false)

private theorem isTerminal_spec (v : Vertex k n) :
    isTerminal v = true ↔ v ∈ Set.range Sum.inl := by
  cases v <;> simp [isTerminal]

private def doubleAdj (G : EdgeListGraph k n) (x y : Bool × Vertex k n) : Bool :=
  if x.1 = y.1 then G.adjacent x.2 y.2 else decide (x.2 = y.2) && isTerminal x.2

private theorem doubleAdj_spec (G : EdgeListGraph k n) (x y : Bool × Vertex k n) :
    doubleAdj G x y = true ↔ (doubleGraph G.toGraph (Set.range Sum.inl)).Adj x y := by
  by_cases he : x.1 = y.1 <;> simp [doubleAdj, doubleGraph, he, isTerminal_spec]

/-- Materialize the doubled graph on a single list of internal vertices. -/
def doubleEdgeList (G : EdgeListGraph k n) : EdgeListGraph 0 (2*(k+n)) :=
  fromAdjacency fun a b => doubleAdj G (doubleIndex k n a) (doubleIndex k n b)

theorem doubleEdgeList_toGraph (G : EdgeListGraph k n) :
    (doubleEdgeList G).toGraph =
      (doubleGraph G.toGraph (Set.range Sum.inl)).comap (doubleIndex k n) := by
  ext a b
  rw [doubleEdgeList, fromAdjacency_adj, doubleAdj_spec, doubleAdj_spec]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, Or.inl h⟩

private def projectedPartner (p : Vertex 0 (2*(k+n)) → Vertex 0 (2*(k+n))) :
    Bool × Vertex k n → Bool × Vertex k n :=
  fun x => doubleIndex k n (p ((doubleIndex k n).symm x))

private def projectedState (p : Vertex 0 (2*(k+n)) → Vertex 0 (2*(k+n))) :
    Finset (Fin k) :=
  Finset.univ.filter (fun t => (projectedPartner p (false, Sum.inl t)).1 = false)

/-- Search for one feasible state using a fixed solver on the doubled graph.
The outer option reports a failure during extraction. -/
def findDoubledState (G : EdgeListGraph k n)
    (test : Finset (Vertex 0 (2*(k+n))) → Bool) : Option (Option (Finset (Fin k))) :=
  if test Finset.univ then
    ((extractMatching (fun _ => test) (doubleEdgeList G) (vertices 0 (2*(k+n)))
      Finset.univ).partner.map fun p => some (projectedState p))
  else some none

/-- The count includes the initial determinant test and every attempted
mate test in the actual doubled-graph extraction. -/
def findDoubledStateCount (G : EdgeListGraph k n)
    (test : Finset (Vertex 0 (2*(k+n))) → Bool) :
    Option (Option (Finset (Fin k))) × ℕ :=
  if test Finset.univ then
    let R := extractMatching (fun _ => test) (doubleEdgeList G)
      (vertices 0 (2*(k+n))) Finset.univ
    (R.partner.map (fun p => some (projectedState p)),1+R.tests)
  else (some none,1)

@[simp] theorem findDoubledStateCount_result (G : EdgeListGraph k n)
    (test : Finset (Vertex 0 (2*(k+n))) → Bool) :
    (findDoubledStateCount G test).1 = findDoubledState G test := by
  by_cases h : test Finset.univ = true <;> simp [findDoubledStateCount,findDoubledState,h]

private theorem projectedState_feasible (G : EdgeListGraph k n)
    (p : Vertex 0 (2*(k+n)) → Vertex 0 (2*(k+n)))
    (hp : PartnerOn (doubleEdgeList G) Finset.univ p) :
    Feasible G.toGraph (projectedState p) := by
  let f := projectedPartner p
  have hf : Function.Involutive f := by
    intro x
    simp [f, projectedPartner, (hp _ (Finset.mem_univ _)).1]
  have hadj (x : Bool × Vertex k n) :
      (doubleGraph G.toGraph (Set.range Sum.inl)).Adj x (f x) := by
    have h := (hp ((doubleIndex k n).symm x) (Finset.mem_univ _)).2.1
    rw [doubleEdgeList_toGraph] at h
    simpa [f, projectedPartner] using h
  obtain ⟨hcov,hm⟩ := firstCopyState_spec G.toGraph (Set.range Sum.inl) f hf hadj
  have he : retained (projectedState p) = firstCopyState f := by
    ext x
    cases x with
    | inl t => simp [retained, projectedState, firstCopyState, f]
    | inr i => simpa [retained] using hcov (Sum.inr i) (by simp)
  exact (feasible_iff_matchingOn _ _).mpr (he.symm ▸ hm)

/-- Correct decisions on the doubled graph suffice throughout the search. -/
theorem findDoubledState_spec (G : EdgeListGraph k n)
    (test : Finset (Vertex 0 (2*(k+n))) → Bool)
    (hok : ∀ S, test S = true ↔ MatchingOn (doubleEdgeList G).toGraph (S : Set _)) :
    (findDoubledState G test = some none ∧ (∀ X, ¬ Feasible G.toGraph X)) ∨
    (∃ X, findDoubledState G test = some (some X) ∧ Feasible G.toGraph X) := by
  have he : MatchingOn (doubleEdgeList G).toGraph Set.univ ↔ ∃ X, Feasible G.toGraph X := by
    rw [doubleEdgeList_toGraph, ← double_feasible_iff]
    simpa using matchingOn_comap_equiv (doubleIndex k n)
      (doubleGraph G.toGraph (Set.range Sum.inl)) Set.univ
  by_cases ht : test Finset.univ = true
  · have hm := (hok Finset.univ).mp ht
    obtain ⟨p,hp,hvalid⟩ := extractMatching_spec_on (fun _ => test) (doubleEdgeList G)
      hok (vertices 0 (2*(k+n))) Finset.univ (fun x _ => mem_vertices x) hm
    exact Or.inr ⟨projectedState p, by simp [findDoubledState,ht,hp],
      projectedState_feasible G p hvalid⟩
  · refine Or.inl ⟨by simp [findDoubledState,ht],fun X hx => ?_⟩
    exact ht ((hok Finset.univ).mpr (by simpa using he.mpr ⟨X,hx⟩))

end EdgeList
end MMN.RandomizedQuartic
