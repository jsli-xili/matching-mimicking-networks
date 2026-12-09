/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ExecutableNormalization

/-!
# Terminal padding

Adds auxiliary vertices adjacent to terminals and proves the adjacency and
feasible-state properties of the padded graph.
-/

namespace MMN
open EdgeListGraph

variable {k n q : ℕ}

/-- Auxiliary vertices can be matched only to original terminals. A perfect
    matching with `q` auxiliary vertices therefore omits exactly `q` terminals. -/
abbrev PaddingVertex (k n q : ℕ) := Vertex k n ⊕ Fin q

def terminalPadding (G : SimpleGraph (Vertex k n)) (q : ℕ) :
    SimpleGraph (PaddingVertex k n q) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl (.inl _), .inr _ => True
    | .inr _, .inl (.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (x | a) (y | b) h
    · exact G.adj_symm h
    · cases x <;> exact h
    · cases y <;> exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | a) h
    · exact G.irrefl h
    · exact h⟩

private def paddingRelabel : Vertex k (n + q) ≃ PaddingVertex k n q :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) finSumFinEquiv.symm).trans
    (Equiv.sumAssoc (Fin k) (Fin n) (Fin q)).symm

private def paddingAdjacency (G : EdgeListGraph k n) :
    PaddingVertex k n q → PaddingVertex k n q → Bool
  | .inl x, .inl y => G.adjacent x y
  | .inl (.inl _), .inr _ => true
  | .inr _, .inl (.inl _) => true
  | _, _ => false

private theorem paddingAdjacency_true (G : EdgeListGraph k n) (x y : PaddingVertex k n q) :
    paddingAdjacency G x y = true ↔ (terminalPadding G.toGraph q).Adj x y := by
  rcases x with x | a <;> rcases y with y | b
  · simp [paddingAdjacency, terminalPadding]
  · cases x <;> simp [paddingAdjacency, terminalPadding]
  · cases y <;> simp [paddingAdjacency, terminalPadding]
  · simp [paddingAdjacency, terminalPadding]

/-- A padded graph is materialized with compact internal indices. -/
def padTerminals (G : EdgeListGraph k n) (q : ℕ) : EdgeListGraph k (n + q) :=
  fromAdjacency (fun x y => paddingAdjacency G (paddingRelabel x) (paddingRelabel y))

theorem padTerminals_toGraph (G : EdgeListGraph k n) (q : ℕ) :
    (padTerminals G q).toGraph = (terminalPadding G.toGraph q).comap paddingRelabel := by
  ext x y
  rw [padTerminals, fromAdjacency_adj, paddingAdjacency_true, paddingAdjacency_true]
  change (x ≠ y ∧ ((terminalPadding G.toGraph q).Adj (paddingRelabel x) (paddingRelabel y) ∨
    (terminalPadding G.toGraph q).Adj (paddingRelabel y) (paddingRelabel x))) ↔ _
  constructor
  · rintro ⟨_,h | h⟩
    · exact h
    · exact h.symm
  · intro h
    change (terminalPadding G.toGraph q).Adj (paddingRelabel x) (paddingRelabel y) at h
    exact ⟨fun he => h.ne (congrArg paddingRelabel he),Or.inl h⟩

/-- Boolean test: is the partner of a terminal again an original vertex? -/
private def paddingStateBool (f : PaddingVertex k n q → PaddingVertex k n q) (t : Fin k) : Bool :=
  match f (.inl (.inl t)) with
  | .inl _ => true
  | .inr _ => false

/-- Extract the terminals whose partners are original vertices. -/
def paddingState (f : PaddingVertex k n q → PaddingVertex k n q) : Finset (Fin k) :=
  Finset.univ.filter (fun t => paddingStateBool f t = true)

@[simp] theorem mem_paddingState (f : PaddingVertex k n q → PaddingVertex k n q) (t : Fin k) :
    t ∈ paddingState f ↔ ∃ y : Vertex k n, f (.inl (.inl t)) = .inl y := by
  rw [paddingState, Finset.mem_filter]
  cases h : f (.inl (.inl t)) <;> simp [paddingStateBool, h]

private theorem padding_old_mem (G : SimpleGraph (Vertex k n))
    (f : PaddingVertex k n q → PaddingVertex k n q)
    (ha : ∀ v, (terminalPadding G q).Adj v (f v)) (v : Vertex k n) :
    v ∈ retained (paddingState f) ↔ ∃ w : Vertex k n, f (.inl v) = .inl w := by
  cases v with
  | inl t => exact mem_paddingState f t
  | inr i =>
    constructor
    · intro _
      cases h : f (.inl (.inr i)) with
      | inl w => exact ⟨w,rfl⟩
      | inr a =>
        have hh := ha (.inl (.inr i))
        rw [h] at hh
        exact False.elim hh
    · intro _
      trivial

/-- Restrict a perfect matching of the padded graph to the original vertices. -/
theorem paddingState_feasible (G : SimpleGraph (Vertex k n))
    (f : PaddingVertex k n q → PaddingVertex k n q)
    (hf : Function.Involutive f) (ha : ∀ v, (terminalPadding G q).Adj v (f v)) :
    Feasible G (paddingState f) := by
  let g (v : Vertex k n) : Vertex k n := match f (.inl v) with
    | .inl w => w
    | .inr _ => v
  have hg (v : Vertex k n) (hv : v ∈ retained (paddingState f)) :
      f (.inl v) = .inl (g v) := by
    obtain ⟨w,hw⟩ := (padding_old_mem G f ha v).mp hv
    simp [g,hw]
  have hmate (v : Vertex k n) (hv : v ∈ retained (paddingState f)) :
      g v ∈ retained (paddingState f) := by
    apply (padding_old_mem G f ha (g v)).mpr
    refine ⟨v,?_⟩
    have h := hf (.inl v)
    rwa [hg v hv] at h
  apply (feasible_iff_matchingOn _ _).mpr
  apply matchingOn_of_localInvolution g
  · intro v hv
    have h := hf (.inl v)
    rw [hg v hv,hg (g v) (hmate v hv)] at h
    exact Sum.inl.inj h
  · intro v hv
    have h := ha (.inl v)
    rw [hg v hv] at h
    exact ⟨h,hmate v hv⟩

private theorem padding_aux_mate (G : SimpleGraph (Vertex k n))
    (f : PaddingVertex k n q → PaddingVertex k n q)
    (ha : ∀ v, (terminalPadding G q).Adj v (f v)) (a : Fin q) :
    ∃ t : Fin k, f (.inr a) = .inl (.inl t) := by
  have h := ha (.inr a)
  rcases hfa : f (.inr a) with (t | i) | b
  · exact ⟨t,rfl⟩
  · rw [hfa] at h
    exact False.elim h
  · rw [hfa] at h
    exact False.elim h

/-- The omitted terminals are in bijection with the auxiliary vertices. -/
theorem paddingState_card (G : SimpleGraph (Vertex k n))
    (f : PaddingVertex k n q → PaddingVertex k n q)
    (hf : Function.Involutive f) (ha : ∀ v, (terminalPadding G q).Adj v (f v)) :
    (paddingState f).card + q = k := by
  classical
  let a (d : Fin q) := Classical.choose (padding_aux_mate G f ha d)
  have h_a (d : Fin q) : f (.inr d) = .inl (.inl (a d)) :=
    Classical.choose_spec (padding_aux_mate G f ha d)
  have h_back (d : Fin q) : f (.inl (.inl (a d))) = .inr d := by
    have h := hf (.inr d)
    rwa [h_a d] at h
  let e : Fin q → ↥((paddingState f)ᶜ : Finset (Fin k)) := fun d => ⟨a d,by
    simp [mem_paddingState,h_back d]⟩
  have hinj : Function.Injective e := by
    intro d b h
    have he : a d = a b := congrArg Subtype.val h
    have hh := h_back d
    rw [he,h_back b] at hh
    exact Sum.inr.inj hh.symm
  have hsurj : Function.Surjective e := by
    intro t
    have ht : t.val ∉ paddingState f := Finset.mem_compl.mp t.prop
    rcases h : f (.inl (.inl t.val)) with w | d
    · exact False.elim (ht ((mem_paddingState f t.val).mpr ⟨w,h⟩))
    · refine ⟨d,Subtype.ext ?_⟩
      have hh := hf (.inl (.inl t.val))
      rw [h,h_a d] at hh
      exact Sum.inl.inj (Sum.inl.inj hh)
  have hc := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsurj⟩)
  have hc' : q = ((paddingState f)ᶜ : Finset (Fin k)).card := by
    rw [← Fintype.card_coe]
    simpa using hc
  rw [Finset.card_compl, Fintype.card_fin] at hc'
  have hle : (paddingState f).card ≤ k := by simpa using Finset.card_le_univ (paddingState f)
  omega

/-- Extend a matching of a state by assigning each omitted terminal to one
    distinct auxiliary vertex. The chosen bijection occurs only in this proof. -/
theorem terminalPadding_matching_of_feasible (G : SimpleGraph (Vertex k n))
    (X : Finset (Fin k)) (hX : Feasible G X) (hc : X.card + q = k) :
    MatchingOn (terminalPadding G q) Set.univ := by
  classical
  have hcard : Fintype.card ↥(Xᶜ : Finset (Fin k)) = q := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  let e : Fin q ≃ ↥(Xᶜ : Finset (Fin k)) :=
    Fintype.equivOfCardEq (by simpa using hcard.symm)
  obtain ⟨f,hf,ha⟩ := (feasible_iff_matchingOn G X).mp hX
  let g : PaddingVertex k n q → PaddingVertex k n q
    | .inr d => .inl (.inl (e d).val)
    | .inl (.inl t) => if ht : t ∈ X then .inl (f (.inl t))
        else .inr (e.symm ⟨t,Finset.mem_compl.mpr ht⟩)
    | .inl (.inr i) => .inl (f (.inr i))
  have hg (v : Vertex k n) (hv : v ∈ retained X) : g (.inl v) = .inl (f v) := by
    cases v with
    | inl t =>
      change t ∈ X at hv
      simp [g,hv]
    | inr i => rfl
  have hnot (d : Fin q) : (e d).val ∉ X := Finset.mem_compl.mp (e d).prop
  refine ⟨g,?_,?_⟩
  · rintro (v | d)
    · by_cases hv : v ∈ retained X
      · rw [hg v hv,hg (f v) (ha v hv).2,hf v]
      · cases v with
        | inl t =>
          change t ∉ X at hv
          simp [g,hv]
        | inr i => exact False.elim (hv trivial)
    · change g (.inl (.inl (e d).val)) = .inr d
      simp [g,hnot d]
  · rintro (v | d) _
    · by_cases hv : v ∈ retained X
      · rw [hg v hv]
        exact ⟨(ha v hv).1,trivial⟩
      · cases v with
        | inl t =>
          change t ∉ X at hv
          simp [g,hv,terminalPadding]
        | inr i => exact False.elim (hv trivial)
    · exact ⟨trivial,trivial⟩

/-- Exact-size state feasibility is one ordinary perfect matching query. -/
theorem terminalPadding_matching_iff (G : SimpleGraph (Vertex k n)) (q : ℕ) :
    MatchingOn (terminalPadding G q) Set.univ ↔
      ∃ X : Finset (Fin k), Feasible G X ∧ X.card + q = k := by
  constructor
  · rintro ⟨f,hf,ha⟩
    have h (v : PaddingVertex k n q) := (ha v trivial).1
    exact ⟨paddingState f,paddingState_feasible G f hf h,paddingState_card G f hf h⟩
  · rintro ⟨X,hX,hc⟩
    exact terminalPadding_matching_of_feasible G X hX hc

theorem padTerminals_matching_iff (G : EdgeListGraph k n) (q : ℕ) :
    MatchingOn (padTerminals G q).toGraph Set.univ ↔
      ∃ X : Finset (Fin k), Feasible G.toGraph X ∧ X.card + q = k := by
  rw [padTerminals_toGraph]
  have h := matchingOn_comap_equiv (paddingRelabel (k := k) (n := n) (q := q))
    (terminalPadding G.toGraph q) Set.univ
  simpa only [Set.preimage_univ] using h.trans (terminalPadding_matching_iff G.toGraph q)

/-- Decode a partner function in the compact numbering of the padded graph. -/
def decodePadding (f : Vertex k (n + q) → Vertex k (n + q)) : Finset (Fin k) :=
  paddingState (k := k) (n := n) (q := q)
    (fun v => paddingRelabel (n := n) (q := q) (f (paddingRelabel.symm v)))

theorem decodePadding_spec (G : EdgeListGraph k n) (q : ℕ)
    (f : Vertex k (n + q) → Vertex k (n + q))
    (hf : PartnerOn (padTerminals G q) Finset.univ f) :
    Feasible G.toGraph (decodePadding (n := n) (q := q) f) ∧
      (decodePadding (n := n) (q := q) f).card + q = k := by
  let e := paddingRelabel (k := k) (n := n) (q := q)
  let g (v : PaddingVertex k n q) := e (f (e.symm v))
  have hff : Function.Involutive g := by
    intro v
    change e (f (e.symm (e (f (e.symm v))))) = v
    rw [e.symm_apply_apply,(hf (e.symm v) (Finset.mem_univ _)).1,e.apply_symm_apply]
  have ha (v : PaddingVertex k n q) : (terminalPadding G.toGraph q).Adj v (g v) := by
    have h := (hf (e.symm v) (Finset.mem_univ _)).2.1
    rw [padTerminals_toGraph] at h
    change (terminalPadding G.toGraph q).Adj (e (e.symm v)) (e (f (e.symm v))) at h
    simpa only [e.apply_symm_apply] using h
  exact ⟨paddingState_feasible G.toGraph g hff ha,paddingState_card G.toGraph g hff ha⟩

end MMN
