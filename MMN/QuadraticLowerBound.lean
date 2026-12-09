/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.GridInput
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Quadratic lower bound

Apply the grid exchange argument to arbitrary mimicking graphs of the bipartite
instance, then pad the terminal set.
-/

namespace MMN

private noncomputable def firstEmbedding (m n : ℕ) : GridLabel m ↪ Vertex (4*m) n where
  toFun a := .inl (gridLabels m (.inl a))
  inj' := fun _ _ h => Sum.inl.inj ((gridLabels m).injective (Sum.inl.inj h))

private noncomputable def secondEmbedding (m n : ℕ) : GridLabel m ↪ Vertex (4*m) n where
  toFun a := .inl (gridLabels m (.inr a))
  inj' := fun _ _ h => Sum.inr.inj ((gridLabels m).injective (Sum.inl.inj h))

private theorem firstEmbedding_apply {m n : ℕ} (a : GridLabel m) :
    firstEmbedding m n a = Sum.inl (gridLabels m (Sum.inl a)) := rfl

private theorem secondEmbedding_apply {m n : ℕ} (a : GridLabel m) :
    secondEmbedding m n a = Sum.inl (gridLabels m (Sum.inr a)) := rfl

private theorem sumInlEmbedding_apply {k n : ℕ} (x : Fin k) :
    (⟨Sum.inl, Sum.inl_injective⟩ : Fin k ↪ Vertex k n) x = Sum.inl x := rfl

private theorem first_ne_second {m n : ℕ} (a b : GridLabel m) :
    firstEmbedding m n a ≠ secondEmbedding m n b := by
  intro h
  have he : (Sum.inl a : GridTerminal m) = Sum.inr b :=
    (gridLabels m).injective (Sum.inl.inj h)
  cases he

private noncomputable def secondLabels (m n : ℕ) : Finset (Vertex (4*m) n) :=
  Finset.univ.map (secondEmbedding m n)

private noncomputable def stateLabels {m : ℕ} (A D : Finset (GridLabel m)) : Finset (Fin (4*m)) :=
  (gridState A D).map (gridLabels m).toEmbedding

private theorem omitted_stateLabels {m n : ℕ} (A D : Finset (GridLabel m)) :
    omittedVertices (stateLabels A D) n =
      (secondLabels m n \ D.map (secondEmbedding m n)) ∪ A.map (firstEmbedding m n) := by
  classical
  ext v
  cases v with
  | inr u => simp [omittedVertices,secondLabels,firstEmbedding,secondEmbedding,Finset.mem_map]
  | inl t =>
    have he : ∃ z : GridTerminal m, gridLabels m z = t := (gridLabels m).surjective t
    obtain ⟨z,rfl⟩ := he
    cases z with
    | inl a =>
      simp only [omittedVertices,stateLabels,secondLabels,
        firstEmbedding_apply, secondEmbedding_apply, sumInlEmbedding_apply,
        Finset.mem_map, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Equiv.toEmbedding_apply,
        Equiv.apply_eq_iff_eq, mem_gridState_source, Finset.mem_univ, true_and,
        exists_false, exists_eq_right, exists_prop, false_and, false_or, not_exists,
        not_false_eq_true, and_true]
      push Not
      simp
    | inr b =>
      simp only [omittedVertices,stateLabels,secondLabels,
        firstEmbedding_apply, secondEmbedding_apply, sumInlEmbedding_apply,
        Finset.mem_map, Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Equiv.toEmbedding_apply,
        Equiv.apply_eq_iff_eq, mem_gridState_sink, Finset.mem_univ, true_and,
        exists_false, exists_eq_right, exists_prop, false_and, false_or, not_exists,
        not_false_eq_true, and_true]
      push Not
      simp

private theorem stateLabels_card {m : ℕ} (A D : Finset (GridLabel m)) (h : A.card = D.card) :
    (stateLabels A D).card = 2*m := by
  rw [stateLabels,Finset.card_map,gridState_card_of_eq A D h]

private theorem feasible_grid_labels {m : ℕ} (A D : Finset (GridLabel m)) :
    Feasible (gridInput m) (stateLabels A D) ↔
      MatchingOn (relationGraph (@gridRelation m)) (relationActive (gridRightState (gridState A D))) :=
  feasible_gridInput_iff _

private theorem gridInput_feasible_card {m : ℕ} (X : Finset (Fin (4*m)))
    (hX : Feasible (gridInput m) X) : X.card = 2*m := by
  let T := X.map (gridLabels m).symm.toEmbedding
  have hT : T.map (gridLabels m).toEmbedding = X := by
    ext x
    simp only [T,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨t,⟨u,hu,hut⟩,ht⟩
      rwa [← ht,← hut,Equiv.apply_symm_apply]
    · intro hx
      exact ⟨(gridLabels m).symm x,⟨x,hx,rfl⟩,(gridLabels m).apply_symm_apply x⟩
  have h := grid_state_card T ((feasible_gridInput_iff T).mp (hT.symm ▸ hX))
  simpa [T] using h

private theorem slot_exchange_target {m n : ℕ} (B : Finset (Vertex (4*m) n))
    (hB : ∀ t : Fin (4*m), Sum.inl t ∉ B) (A D : Finset (GridLabel m)) :
    B ∪ omittedVertices (stateLabels A D) n =
      ((B ∪ secondLabels m n) \ D.map (secondEmbedding m n)) ∪ A.map (firstEmbedding m n) := by
  rw [omitted_stateLabels]
  ext v
  have hb : v ∈ D.map (secondEmbedding m n) → v ∉ B := by
    intro hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    exact hB _
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

private theorem second_mem {m n : ℕ} (a : GridLabel m) : secondEmbedding m n a ∈ secondLabels m n :=
  Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩

private theorem first_notMem_second {m n : ℕ} (a : GridLabel m) :
    firstEmbedding m n a ∉ secondLabels m n := by
  intro h
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp h
  exact first_ne_second a b hb.symm

/-- Every finite simple graph mimicking `gridInput m` has at least `m*m` total vertices,
    regardless of whether the mimicker is bipartite. -/
theorem gridInput_mimicker_card {m n : ℕ} (hm : 0 < m)
    (H : SimpleGraph (Vertex (4*m) n)) (hH : Equivalent (gridInput m) H) :
    m*m ≤ 4*m+n := by
  classical
  let Y := stateLabels (m := m) ∅ ∅
  have hY : Feasible H Y := (hH Y).mp ((feasible_grid_labels ∅ ∅).mpr (grid_state_empty m))
  have hYcard : Y.card = 2*m := stateLabels_card _ _ rfl
  have hmax (X : Finset (Fin (4*m))) (hX : Feasible H X) : X.card = Y.card := by
    rw [hYcard]
    exact gridInput_feasible_card X ((hH X).mpr hX)
  obtain ⟨B,R,hdiag,hspec,hdis⟩ := exists_base_slot_relation H Y hY
    (fun X hX => (hmax X hX).le) (by rw [hYcard]; omega)
  have hYomit : omittedVertices Y n = secondLabels m n := by
    dsimp only [Y]
    rw [omitted_stateLabels]
    simp
  let Q := B ∪ secondLabels m n
  let s (i : Fin m) (b : Bool) : Vertex (4*m) n := secondEmbedding m n (i,b)
  let t (j : Fin m) (b : Bool) : Vertex (4*m) n := firstEmbedding m n (j,b)
  have hB (u : Fin (4*m)) : Sum.inl u ∉ B := by
    obtain ⟨z,rfl⟩ := (gridLabels m).surjective u
    cases z with
    | inl a =>
      let b : GridLabel m := (⟨0,hm⟩,false)
      let X := stateLabels {a} {b}
      have hX : Feasible H X := (hH X).mp ((feasible_grid_labels _ _).mpr (grid_state_single a b))
      have hd := hdis X hX (hmax X hX)
      have hx : firstEmbedding m n a ∈ omittedVertices X n := by
        dsimp only [X]
        rw [omitted_stateLabels]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a,by simp,rfl⟩)
      exact fun hb => Finset.disjoint_left.mp hd hb hx
    | inr b =>
      have hd := hdis Y hY rfl
      rw [hYomit] at hd
      exact fun hb => Finset.disjoint_left.mp hd hb (second_mem b)
  have hspec' (A D : Finset (GridLabel m)) (hc : A.card = D.card) :
      (MatchingOn (relationGraph (@gridRelation m)) (relationActive (gridRightState (gridState A D)))) ↔
      SlotAssignment R Q ((Q \ D.map (secondEmbedding m n)) ∪ A.map (firstEmbedding m n)) := by
    have h := hspec (stateLabels A D) ((stateLabels_card A D hc).trans hYcard.symm)
    rw [hYomit,slot_exchange_target B hB] at h
    exact (feasible_grid_labels A D).symm.trans ((hH _).trans h)
  have hsB (i : Fin m) (b : Bool) : s i b ∈ Q := Finset.mem_union_right _ (second_mem _)
  have htB (j : Fin m) (b : Bool) : t j b ∉ Q := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hB _ h
    · exact first_notMem_second _ h
  have hsne (i : Fin m) : s i false ≠ s i true := by
    intro h
    have he := congrArg Prod.snd ((secondEmbedding m n).injective h)
    cases he
  have htne (j : Fin m) : t j false ≠ t j true := by
    intro h
    have he := congrArg Prod.snd ((firstEmbedding m n).injective h)
    cases he
  have hsource (i : Fin m) (v : Vertex (4*m) n) (hv : v ∈ cellPair s i) :
      ∃ a : GridLabel m, a.1 = i ∧ v = secondEmbedding m n a := by
    simp only [cellPair,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨(i,false),rfl,rfl⟩
    · exact ⟨(i,true),rfl,rfl⟩
  have htarget (j : Fin m) (v : Vertex (4*m) n) (hv : v ∈ cellPair t j) :
      ∃ a : GridLabel m, a.1 = j ∧ v = firstEmbedding m n a := by
    simp only [cellPair,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨(j,false),rfl,rfl⟩
    · exact ⟨(j,true),rfl,rfl⟩
  have hsingle (i j : Fin m) (a x : Vertex (4*m) n) (ha : a ∈ cellPair s i)
      (hx : x ∈ cellPair t j) : SlotAssignment R Q (insert x (Q.erase a)) := by
    obtain ⟨b,_,rfl⟩ := hsource i a ha
    obtain ⟨c,_,rfl⟩ := htarget j x hx
    have hh := (hspec' {c} {b} (by simp)).mp (grid_state_single c b)
    have he : (Q \ ({b} : Finset (GridLabel m)).map (secondEmbedding m n)) ∪
        ({c} : Finset (GridLabel m)).map (firstEmbedding m n) =
        insert (firstEmbedding m n c) (Q.erase (secondEmbedding m n b)) := by
      ext v
      simp only [Finset.map_singleton,Finset.mem_union,Finset.mem_sdiff,
        Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
      tauto
    rwa [he] at hh
  have hbad (i j : Fin m) (a b x y : Vertex (4*m) n)
      (ha : a ∈ cellPair s i) (hb : b ∈ cellPair s i) (hab : a ≠ b)
      (hx : x ∈ cellPair t j) (hy : y ∈ cellPair t j) (hxy : x ≠ y) :
      ¬ SlotAssignment R Q (insert x (insert y ((Q.erase a).erase b))) := by
    obtain ⟨c,hc,rfl⟩ := hsource i a ha
    obtain ⟨d,hd,rfl⟩ := hsource i b hb
    obtain ⟨e,he,rfl⟩ := htarget j x hx
    obtain ⟨f,hf,rfl⟩ := htarget j y hy
    have hcd : c ≠ d := fun h => hab (congrArg (secondEmbedding m n) h)
    have hef : e ≠ f := fun h => hxy (congrArg (firstEmbedding m n) h)
    have hh := (hspec' {e,f} {c,d} (by simp [hcd,hef])).not.mp
      (grid_state_forbidden e f c d hef (he.trans hf.symm) (hc.trans hd.symm))
    have heq : (Q \ ({c,d} : Finset (GridLabel m)).map (secondEmbedding m n)) ∪
        ({e,f} : Finset (GridLabel m)).map (firstEmbedding m n) =
        insert (firstEmbedding m n e) (insert (firstEmbedding m n f)
          ((Q.erase (secondEmbedding m n c)).erase (secondEmbedding m n d))) := by
      ext v
      simp only [Finset.map_insert,Finset.map_singleton,Finset.mem_union,Finset.mem_sdiff,
        Finset.mem_singleton,Finset.mem_insert,Finset.mem_erase]
      tauto
    rwa [heq] at hh
  have hrect (i i' j j' : Fin m) : RectangleDemand R Q s t {i,i'} {j,j'} := by
    obtain ⟨A,D,hA,hD,ha,hd,hmatch⟩ := grid_state_rectangle i i' j j'
    refine ⟨D.map (secondEmbedding m n),A.map (firstEmbedding m n),?_,?_,?_,?_,?_,?_⟩
    · intro v hv
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_union_right _ (second_mem a)
    · apply Finset.disjoint_left.mpr
      intro v hv hvQ
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
      cases a with
      | mk j b => exact htB j b hvQ
    · rw [Finset.card_map,hD,hA]
    · intro v hv
      obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hv
      refine ⟨a.1,hd a ha',?_⟩
      rcases a with ⟨i,b⟩
      cases b <;> simp [cellPair,s]
    · intro v hv
      obtain ⟨a,ha',rfl⟩ := Finset.mem_map.mp hv
      refine ⟨a.1,ha a ha',?_⟩
      rcases a with ⟨j,b⟩
      cases b <;> simp [cellPair,t]
    · exact (hspec' A D hD.symm).mp hmatch
  have h := grid_exchange_card_le R Q s t (by rw [hYomit] at hdiag; exact hdiag)
    hsB htB hsne htne hsingle hbad hrect
  simpa only [Fintype.card_sum,Fintype.card_fin] using h

/-- The quadratic lower bound in the paper, quantified over every
finite simple mimicking graph with the prescribed terminal labels. -/
theorem quadraticLowerBound : QuadraticLowerBound := by
  intro m hm
  refine ⟨Fintype.card (GridInternal m),gridInput m,fun n H hH => ?_⟩
  have h := gridInput_mimicker_card hm H hH
  omega

private def terminalInclusion {k l : ℕ} (h : k ≤ l) : Fin k ↪ Fin l where
  toFun t := ⟨t.val,lt_of_lt_of_le t.isLt h⟩
  inj' := fun _ _ he => Fin.ext (congrArg (fun t : Fin l => t.val) he)

private def vertexInclusion {k l : ℕ} (h : k ≤ l) (n : ℕ) : Vertex k n ↪ Vertex l n where
  toFun
    | .inl t => .inl (terminalInclusion h t)
    | .inr i => .inr i
  inj' := by
    intro a b hab
    rcases a with t|i <;> rcases b with u|j
    · exact congrArg Sum.inl ((terminalInclusion h).injective (Sum.inl.inj hab))
    · cases hab
    · cases hab
    · exact congrArg Sum.inr (Sum.inr.inj hab)

/-- Restrict a graph to its first k terminals and all its internal vertices. -/
private theorem feasible_restrict_terminals {k l n : ℕ} (h : k ≤ l)
    (G : SimpleGraph (Vertex l n)) (X : Finset (Fin k)) :
    Feasible (G.comap (vertexInclusion h n)) X ↔
      Feasible G (X.map (terminalInclusion h)) := by
  rw [feasible_iff_matchingOn,feasible_iff_matchingOn]
  let e := vertexInclusion h n
  let S := retained (n := n) (X.map (terminalInclusion h))
  have hS : S ⊆ Set.range e := by
    rintro (t|i) ht
    · change t ∈ X.map (terminalInclusion h) at ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ht
      exact ⟨.inl a,rfl⟩
    · exact ⟨.inr i,rfl⟩
  have hpre : e ⁻¹' S = retained (n := n) X := by
    ext v
    rcases v with t|i
    · change (terminalInclusion h t ∈ X.map (terminalInclusion h)) ↔ t ∈ X
      simp
    · exact Iff.rfl
  rw [← hpre]
  exact matchingOn_comap_embedding e G S hS

/-- Extend a graph along an injection, leaving every new vertex isolated. -/
private def isolatedExtension {V W : Type*} (G : SimpleGraph V) (e : V ↪ W) : SimpleGraph W where
  Adj x y := ∃ a b, e a = x ∧ e b = y ∧ G.Adj a b
  symm := ⟨by rintro x y ⟨a,b,ha,hb,hab⟩; exact ⟨b,a,hb,ha,G.adj_symm hab⟩⟩
  loopless := ⟨by rintro x ⟨a,b,ha,hb,hab⟩; exact hab.ne (e.injective (ha.trans hb.symm))⟩

private theorem isolatedExtension_comap {V W : Type*} (G : SimpleGraph V) (e : V ↪ W) :
    (isolatedExtension G e).comap e = G := by
  ext a b
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    have he : x = a := e.injective hx
    have hf : y = b := e.injective hy
    rwa [he,hf] at hxy
  · intro hab
    exact ⟨a,b,rfl,rfl,hab⟩

private theorem gridInput_isBipartite (m : ℕ) : (gridInput m).IsBipartite := by
  let color : GridLeft m ⊕ GridRight m → Fin 2 := fun v =>
    match v with
    | .inl _ => 0
    | .inr _ => 1
  have hcolor (x y : GridLeft m ⊕ GridRight m)
      (h : (relationGraph (@gridRelation m)).Adj x y) : color x ≠ color y := by
    rcases x with x | x <;> rcases y with y | y
    · exact False.elim h
    · exact (by decide : (0 : Fin 2) ≠ 1)
    · exact (by decide : (1 : Fin 2) ≠ 0)
    · exact False.elim h
  refine ⟨SimpleGraph.Coloring.mk (fun x => color (gridVertices m x)) ?_⟩
  intro x y hxy
  exact hcolor _ _ hxy

private theorem isolatedExtension_isBipartite {V W : Type*}
    (G : SimpleGraph V) (e : V ↪ W) (hG : G.IsBipartite) :
    (isolatedExtension G e).IsBipartite := by
  classical
  obtain ⟨C⟩ := hG
  let color (w : W) : Fin 2 :=
    if h : ∃ v, e v = w then C (Classical.choose h) else 0
  have hcolor (v : V) : color (e v) = C v := by
    let h : ∃ a, e a = e v := ⟨v,rfl⟩
    have he : Classical.choose h = v := e.injective (Classical.choose_spec h)
    simp only [color, dif_pos h, he]
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  obtain ⟨a,b,ha,hb,hab⟩ := hxy
  rw [← ha,← hb,hcolor,hcolor]
  exact C.valid hab

/-- Padding by isolated terminals and restricting any mimicker transfers
the lower bound to every terminal count. -/
theorem quadraticLowerBound_bipartite_padded (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)),
      G.IsBipartite ∧ ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4)*(k/4) + (k - 4*(k/4)) ≤ k+q := by
  let m := k/4
  have hm : 0 < m := by dsimp [m]; omega
  have h : 4*m ≤ k := by dsimp [m]; omega
  let n := Fintype.card (GridInternal m)
  let G := isolatedExtension (gridInput m) (vertexInclusion h n)
  refine ⟨n,G,isolatedExtension_isBipartite _ _ (gridInput_isBipartite m),fun q H hH => ?_⟩
  let H' := H.comap (vertexInclusion h q)
  have hEq : Equivalent (gridInput m) H' := by
    intro X
    have hp := feasible_restrict_terminals h G X
    dsimp only [G] at hp
    rw [isolatedExtension_comap] at hp
    exact hp.trans ((hH _).trans (feasible_restrict_terminals h H X).symm)
  have hlow := gridInput_mimicker_card hm H' hEq
  change m*m + (k - 4*m) ≤ k+q
  omega

/-- The padded lower bound without the restriction on the input graph. -/
theorem quadraticLowerBound_all (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)),
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4)*(k/4) ≤ k+q := by
  obtain ⟨n,G,_,hG⟩ := quadraticLowerBound_bipartite_padded k hk
  exact ⟨n,G,fun q H hH => (Nat.le_add_right _ _).trans (hG q H hH)⟩

/-- A weaker total-order bound in natural-number arithmetic. -/
theorem quadraticLowerBound_paper (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4 * (k/4) - 2*(k/4)) + (k - 4*(k/4)) ≤ k+q := by
  obtain ⟨n,G,hb,hG⟩ := quadraticLowerBound_bipartite_padded k hk
  exact ⟨n,G,hb,fun q H hH =>
    (Nat.add_le_add_right (Nat.sub_le _ _) _).trans (hG q H hH)⟩

/-- An explicit asymptotic constant for the total number of vertices. -/
theorem quadraticLowerBound_asymptotic (k : ℕ) (hk : 8 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)),
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        k*k ≤ 64*(k+q) := by
  obtain ⟨n,G,hG⟩ := quadraticLowerBound_all k (by omega)
  refine ⟨n,G,fun q H hH => ?_⟩
  have h : k ≤ 8*(k/4) := by omega
  have h' := Nat.mul_le_mul h h
  calc
    k*k ≤ (8*(k/4))*(8*(k/4)) := h'
    _ = 64*((k/4)*(k/4)) := by ring
    _ ≤ 64*(k+q) := Nat.mul_le_mul_left 64 (hG q H hH)

/-- The padded bipartite grid forces at least `m*m - 4*m` internal vertices,
where `m = k/4`. The replacement graph is unrestricted. -/
theorem quadraticLowerBound_internal (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4)*(k/4) - 4*(k/4) ≤ q := by
  obtain ⟨n, G, hb, hG⟩ := quadraticLowerBound_bipartite_padded k hk
  refine ⟨n, G, hb, fun q H hH => ?_⟩
  have h := hG q H hH
  omega

end MMN
