/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CandidateGraph
import MMN.Pairing

/-!
# Matching extraction by decision queries

For an active vertex, test adjacent partners by deleting the pair and querying
the remaining induced graph. Recursion constructs a partner involution;
the query count is recorded alongside the matching.
-/

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

def removePair (S : Finset (Vertex k n)) (u v : Vertex k n) : Finset (Vertex k n) :=
  (S.erase u).erase v

theorem mem_removePair (S : Finset (Vertex k n)) (u v x : Vertex k n) :
    x ∈ removePair S u v ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  simp only [removePair,Finset.mem_erase]
  tauto

def mateTest (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (S : Finset (Vertex k n)) (u v : Vertex k n) : Bool :=
  decide (v ∈ S) && G.adjacent u v && oracle G (removePair S u v)

private theorem mateTest_correct_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n)))
    (S : Finset (Vertex k n)) (u v : Vertex k n) :
    mateTest oracle G S u v = true ↔ v ∈ S ∧ G.toGraph.Adj u v ∧
      MatchingOn G.toGraph (removePair S u v : Set (Vertex k n)) := by
  simp only [mateTest,Bool.and_eq_true,decide_eq_true_eq,adjacent_eq_true]
  rw [hok (removePair S u v)]
  tauto

/-- Remove the edge incident to an active vertex of a perfect matching. -/
theorem matchingOn_remove_mate (G : EdgeListGraph k n)
    (S : Finset (Vertex k n)) (u : Vertex k n) (hu : u ∈ S)
    (hm : MatchingOn G.toGraph (S : Set (Vertex k n))) :
    ∃ v ∈ S, G.toGraph.Adj u v ∧
      MatchingOn G.toGraph (removePair S u v : Set (Vertex k n)) := by
  obtain ⟨f,hf,ha⟩ := hm
  let v := f u
  refine ⟨v,(ha u hu).2,(ha u hu).1,f,hf,?_⟩
  intro x hx
  obtain ⟨hxS,hxu,hxv⟩ := (mem_removePair S u v x).mp hx
  have h := ha x hxS
  refine ⟨h.1,(mem_removePair S u v (f x)).mpr ⟨h.2,?_,?_⟩⟩
  · intro he
    apply hxv
    calc
      x = f (f x) := (hf x).symm
      _ = f u := congrArg f he
  · intro he
    apply hxu
    calc
      x = f (f x) := (hf x).symm
      _ = f (f u) := congrArg f he
      _ = u := hf u

/-- A successful partner test leaves a matchable remainder. -/
theorem mateTest_correct (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (S : Finset (Vertex k n)) (u v : Vertex k n) :
    mateTest oracle G S u v = true ↔ v ∈ S ∧ G.toGraph.Adj u v ∧
      MatchingOn G.toGraph (removePair S u v : Set (Vertex k n)) :=
  mateTest_correct_on oracle G (hok G) S u v

/-- A vertex of a matchable active set has a successful partner test. -/
theorem exists_mateTest (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (S : Finset (Vertex k n)) (u : Vertex k n) (hu : u ∈ S)
    (hm : MatchingOn G.toGraph (S : Set (Vertex k n))) : ∃ v, mateTest oracle G S u v = true := by
  obtain ⟨v, hv, ha, hr⟩ := matchingOn_remove_mate G S u hu hm
  exact ⟨v, (mateTest_correct oracle hok G S u v).mpr ⟨hv, ha, hr⟩⟩

/-- A partner involution on the active vertices, along edges of the graph. -/
def PartnerOn (G : EdgeListGraph k n) (S : Finset (Vertex k n))
    (f : Vertex k n → Vertex k n) : Prop :=
  ∀ x ∈ S, f (f x) = x ∧ G.toGraph.Adj x (f x) ∧ f x ∈ S

def extendPartners (u v : Vertex k n) (f : Vertex k n → Vertex k n) : Vertex k n → Vertex k n :=
  fun x => if x = u then v else if x = v then u else f x

theorem extendPartners_spec (G : EdgeListGraph k n) (S : Finset (Vertex k n))
    (u v : Vertex k n) (hu : u ∈ S) (hv : v ∈ S) (hadj : G.toGraph.Adj u v)
    (f : Vertex k n → Vertex k n) (hf : PartnerOn G (removePair S u v) f) :
    PartnerOn G S (extendPartners u v f) := by
  intro x hx
  by_cases hxu : x = u
  · subst x
    simp [extendPartners,hadj.ne.symm,hadj,hv]
  · by_cases hxv : x = v
    · subst x
      simp [extendPartners,hadj.ne.symm,hadj.symm,hu]
    · have h := hf x ((mem_removePair S u v x).mpr ⟨hx,hxu,hxv⟩)
      obtain ⟨hS,hu',hv'⟩ := (mem_removePair S u v (f x)).mp h.2.2
      simp [extendPartners,hxu,hxv,hu',hv',h.1,h.2.1,hS]

structure MatchingExtraction (k n : ℕ) where
  partner : Option (Vertex k n → Vertex k n)
  tests : ℕ

/-- Matching extraction by self-reduction: for the first active vertex `u`,
choose an adjacent active vertex `v` for which removing both leaves a feasible
matching instance, then recurse on the remaining vertices. -/
def extractMatching (oracle : MatchingOracle k n) (G : EdgeListGraph k n) :
    List (Vertex k n) → Finset (Vertex k n) → MatchingExtraction k n
  | [], S => ⟨if S = ∅ then some id else none,0⟩
  | u :: us, S =>
    if u ∈ S then
      let M := firstSuccess (mateTest oracle G S u) (vertices k n)
      match M.value with
      | none => ⟨none,M.tests⟩
      | some v =>
        let R := extractMatching oracle G us (removePair S u v)
        ⟨R.partner.map (extendPartners u v),M.tests+R.tests⟩
    else extractMatching oracle G us S

/-- On a feasible active set, deterministic matching extraction returns a partner
    involution satisfying the matching conditions. -/
theorem extractMatching_spec_on (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (hok : ∀ S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n)))
    (vs : List (Vertex k n)) (S : Finset (Vertex k n))
    (hcover : ∀ x ∈ S, x ∈ vs) (hm : MatchingOn G.toGraph (S : Set (Vertex k n))) :
    ∃ f, (extractMatching oracle G vs S).partner = some f ∧ PartnerOn G S f := by
  induction vs generalizing S with
  | nil =>
    have he : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty]
      exact ⟨fun hx => by simpa using hcover x hx,False.elim⟩
    subst S
    exact ⟨id,by simp [extractMatching],by simp [PartnerOn]⟩
  | cons u us ih =>
    by_cases hu : u ∈ S
    · obtain ⟨v,hvS,hva,hvr⟩ := matchingOn_remove_mate G S u hu hm
      have hv := (mateTest_correct_on oracle G hok S u v).mpr ⟨hvS,hva,hvr⟩
      cases hM : (firstSuccess (mateTest oracle G S u) (vertices k n)).value with
      | none =>
        have h := (firstSuccess_none_iff ..).mp hM v (mem_vertices v)
        rw [hv] at h
        contradiction
      | some w =>
        have hw := (firstSuccess_sound _ _ _ hM).2
        obtain ⟨hwS,hadj,hrem⟩ := (mateTest_correct_on oracle G hok S u w).mp hw
        have hcov : ∀ x ∈ removePair S u w, x ∈ us := by
          intro x hx
          obtain ⟨hxS,hxu,_⟩ := (mem_removePair S u w x).mp hx
          exact (List.mem_cons.mp (hcover x hxS)).resolve_left hxu
        obtain ⟨f,hf,hpart⟩ := ih (removePair S u w) hcov hrem
        refine ⟨extendPartners u w f,?_,extendPartners_spec G S u w hu hwS hadj f hpart⟩
        simp [extractMatching,hu,hM,hf]
    · have hcov : ∀ x ∈ S, x ∈ us := by
        intro x hx
        rcases List.mem_cons.mp (hcover x hx) with he | he
        · exact False.elim (hu (he ▸ hx))
        · exact he
      obtain ⟨f,hf,hpart⟩ := ih S hcov hm
      exact ⟨f,by simpa [extractMatching,hu] using hf,hpart⟩

/-- Matching extraction with a solver correct on every input graph. -/
theorem extractMatching_spec (oracle : MatchingOracle k n) (hok : MatchingOracleCorrect oracle)
    (G : EdgeListGraph k n) (vs : List (Vertex k n)) (S : Finset (Vertex k n))
    (hcover : ∀ x ∈ S, x ∈ vs) (hm : MatchingOn G.toGraph (S : Set (Vertex k n))) :
    ∃ f, (extractMatching oracle G vs S).partner = some f ∧ PartnerOn G S f :=
  extractMatching_spec_on oracle G (hok G) vs S hcover hm

/-- The number of mate tests bounds the number of matching decisions. -/
theorem extractMatching_tests_le (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (vs : List (Vertex k n)) (S : Finset (Vertex k n)) :
    (extractMatching oracle G vs S).tests ≤ vs.length*(k+n) := by
  induction vs generalizing S with
  | nil => simp [extractMatching]
  | cons u us ih =>
    by_cases hu : u ∈ S
    · have ht := firstSuccess_tests_le (mateTest oracle G S u) (vertices k n)
      rw [vertices_length] at ht
      cases hM : (firstSuccess (mateTest oracle G S u) (vertices k n)).value with
      | none =>
        simp only [extractMatching,if_pos hu,hM,List.length_cons,Nat.succ_mul]
        exact ht.trans (Nat.le_add_left _ _)
      | some v =>
        simp only [extractMatching,if_pos hu,hM,List.length_cons,Nat.succ_mul]
        rw [Nat.add_comm (firstSuccess (mateTest oracle G S u) (vertices k n)).tests]
        exact Nat.add_le_add (ih (removePair S u v)) ht
    · simp only [extractMatching,if_neg hu,List.length_cons,Nat.succ_mul]
      exact (ih S).trans (Nat.le_add_right _ _)

/-- Restrict an extracted partner function to the internal vertices. -/
def internalPartnerOf (f : Vertex k n → Vertex k n) (i : Fin n) : Fin n :=
  match f (.inr i) with
  | .inl _ => i
  | .inr j => j

theorem internalPartnerOf_spec (G : EdgeListGraph k n) (f : Vertex k n → Vertex k n)
    (hf : PartnerOn G (retainedVertices ∅) f) :
    Function.Involutive (internalPartnerOf f) ∧
      ∀ i, G.toGraph.Adj (.inr i) (.inr (internalPartnerOf f i)) := by
  have h (i : Fin n) : f (.inr i) = .inr (internalPartnerOf f i) := by
    have hm := (hf (.inr i) ((mem_retainedVertices ∅ _).mpr trivial)).2.2
    cases hfi : f (.inr i) with
    | inl t =>
      rw [hfi] at hm
      have ht := (mem_retainedVertices ∅ (.inl t)).mp hm
      exact False.elim (by simpa [retained] using ht)
    | inr j => simp [internalPartnerOf,hfi]
  constructor
  · intro i
    have hh := (hf (.inr i) ((mem_retainedVertices ∅ _).mpr trivial)).1
    rw [h i,h (internalPartnerOf f i)] at hh
    exact Sum.inr.inj hh
  · intro i
    rw [← h i]
    exact (hf (.inr i) ((mem_retainedVertices ∅ _).mpr trivial)).2.1

/-- Canonical increasing representatives for an explicitly computed pairing. -/
def pairRepresentatives (f : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i < f i)

def representativeEquiv (f : Fin n → Fin n) :
    Fin (pairRepresentatives f).card ≃ {i : Fin n // i < f i} :=
  ((pairRepresentatives f).orderIsoOfFin rfl).toEquiv.trans {
    toFun i := ⟨i.val,(Finset.mem_filter.mp i.prop).2⟩
    invFun i := ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.prop⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The inverse is explicit: the smaller endpoint is the representative.
This is the computational counterpart of the existential pairing lemma. -/
def computablePairRepEquiv (f : Fin n → Fin n) (hf : Function.Involutive f)
    (hn : ∀ i, i ≠ f i) : ({i : Fin n // i < f i} × Bool) ≃ Fin n where
  toFun x := if x.2 then f x.1.val else x.1.val
  invFun i := if h : i < f i then (⟨i,h⟩,false) else
    (⟨f i,by rw [hf i]; exact lt_of_le_of_ne (le_of_not_gt h) (hn i).symm⟩,true)
  left_inv := by
    rintro ⟨i,b⟩
    cases b
    · simp [i.property]
    · have h : ¬ f i.val < f (f i.val) := by
        rw [hf]
        exact not_lt_of_ge i.property.le
      simp [h] <;> (apply Subtype.ext; exact hf i.val)
  right_inv := by
    intro i
    by_cases h : i < f i <;> simp [h] <;> exact hf i

def pairingOfPartner (f : Fin n → Fin n) (hf : Function.Involutive f) (hn : ∀ i, i ≠ f i) :
    Fin (pairRepresentatives f).card × Bool ≃ Fin n :=
  (Equiv.prodCongr (representativeEquiv f) (Equiv.refl Bool)).trans (computablePairRepEquiv f hf hn)

theorem pairingOfPartner_edge (G : EdgeListGraph k n) (f : Fin n → Fin n)
    (hf : Function.Involutive f) (hn : ∀ i, i ≠ f i)
    (ha : ∀ i, G.toGraph.Adj (.inr i) (.inr (f i))) (j : Fin (pairRepresentatives f).card) :
    G.toGraph.Adj (.inr (pairingOfPartner f hf hn (j,false)))
      (.inr (pairingOfPartner f hf hn (j,true))) := by
  change G.toGraph.Adj (.inr (representativeEquiv f j).val)
    (.inr (f (representativeEquiv f j).val))
  exact ha _

end MMN
