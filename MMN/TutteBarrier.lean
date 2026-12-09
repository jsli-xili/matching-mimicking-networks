/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.BarrierRepair

/-!
# Tutte barriers for local reductions

Constructs odd barriers for nonmatching completions and proves the intersection
properties of bypass repairs.
-/

namespace MMN

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An odd-block obstruction on the ambient vertex type. The blocks are disjoint, odd, and
    closed outside the barrier within the active set. -/
structure OddBarrier (G : SimpleGraph V) (S : Set V) where
  B : Finset V
  m : ℕ
  D : Fin m → Finset V
  Bsub : (B : Set V) ⊆ S
  Dsub : ∀ c, (D c : Set V) ⊆ S
  Dout : ∀ c, ∀ x ∈ D c, x ∉ B
  Ddis : ∀ c d, c ≠ d → Disjoint (D c) (D d)
  Dodd : ∀ c, Odd (D c).card
  Dclosed : ∀ c, ∀ x ∈ D c, ∀ y ∈ S, G.Adj x y → y ∉ B → y ∈ D c
  defect : B.card < m

/-- Map the odd components and separator of a Tutte violator on `G[S]` into the ambient
    vertex type. On an even active set the defect is at least two. -/
theorem exists_oddBarrier_with_even_deficiency (G : SimpleGraph V) (S : Set V)
    (hn : ¬ MatchingOn G S) :
    ∃ C : OddBarrier G S, Even S.ncard → C.B.card + 2 ≤ C.m := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  have hex : ∃ B : Set S, (G.induce S).IsTutteViolator B := by
    by_contra! h
    exact hn ((matchingOn_iff_exists_perfectMatching G S).mpr
      (SimpleGraph.tutte.mpr h))
  obtain ⟨B₀,hB₀⟩ := hex
  let H := (⊤ : (G.induce S).Subgraph).deleteVerts B₀
  let O := H.coe.oddComponents
  letI : Fintype B₀ := Fintype.ofFinite B₀
  letI : Fintype H.verts := Fintype.ofFinite H.verts
  letI : Fintype O := Fintype.ofFinite O
  letI (c : O) : Fintype c.val.supp := Fintype.ofFinite _
  let m := Fintype.card O
  let q : Fin m ≃ O := (Fintype.equivFin O).symm
  let subS : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let emb : H.verts ↪ V := (Function.Embedding.subtype (· ∈ H.verts)).trans subS
  let B := B₀.toFinset.map subS
  let D (c : Fin m) := (q c).val.supp.toFinset.map emb
  have hBmem (x : S) : x.val ∈ B ↔ x ∈ B₀ := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
      have hxy : y = x := Subtype.ext he
      exact hxy ▸ (Set.mem_toFinset.mp hy)
    · intro hx
      exact Finset.mem_map.mpr ⟨x,Set.mem_toFinset.mpr hx,rfl⟩
  have hDmem (c : Fin m) (x : H.verts) : emb x ∈ D c ↔ x ∈ (q c).val.supp := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
      have hxy : y = x := emb.injective he
      exact hxy ▸ (Set.mem_toFinset.mp hy)
    · intro hx
      exact Finset.mem_map.mpr ⟨x,Set.mem_toFinset.mpr hx,rfl⟩
  have hcardB : B.card = B₀.ncard := by
    change (B₀.toFinset.map subS).card = _
    rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']
  have hcardO : m = O.ncard := by
    dsimp [m]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hH : H.verts = B₀ᶜ := by
    ext x
    simp [H]
  have hlt : B.card < m := by
    rw [hcardB,hcardO]
    exact hB₀
  have hgap : Even S.ncard → B.card + 2 ≤ m := by
    intro heven
    have hevenS : Even (Nat.card S) := by simpa only [Nat.card_coe_set_eq] using heven
    have hpar : Odd m ↔ Odd B.card := by
      rw [hcardO,hcardB,SimpleGraph.odd_ncard_oddComponents,Nat.card_coe_set_eq,hH]
      exact Set.odd_ncard_compl_iff hevenS B₀
    by_cases hb : Odd B.card
    · obtain ⟨a,ha⟩ := hb
      obtain ⟨b,hb'⟩ := hpar.mpr ⟨a,ha⟩
      omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hb
      obtain ⟨b,hb'⟩ := Nat.not_odd_iff_even.mp (fun hm => hb (hpar.mp hm))
      omega
  refine ⟨⟨B,m,D,?_,?_,?_,?_,?_,?_,hlt⟩,hgap⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.prop
  · intro c x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.val.prop
  · intro c x hx hb
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.prop.2 ((hBmem y.val).mp hb)
  · intro c d hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := Finset.mem_map.mp hx
    have hyc := Set.mem_toFinset.mp hy'
    have hyd := (hDmem d y).mp hy
    have hcd : (q c).val = (q d).val :=
      SimpleGraph.ConnectedComponent.eq_of_common_vertex hyc hyd
    exact hne (q.injective (Subtype.ext hcd))
  · intro c
    change Odd (((q c).val.supp.toFinset.map emb).card)
    rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']
    exact (q c).prop
  · intro c x hx y hy hxy hyB
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    let y₀ : S := ⟨y,hy⟩
    have hy₀ : y₀ ∉ B₀ := fun h => hyB ((hBmem y₀).mpr h)
    let y₁ : H.verts := ⟨y₀,Set.mem_univ _,hy₀⟩
    have hAdj : H.coe.Adj w y₁ := SimpleGraph.Subgraph.deleteVerts_adj.mpr
      ⟨Set.mem_univ _,w.prop.2,Set.mem_univ _,hy₀,hxy⟩
    have hw' : w ∈ (q c).val.supp := Set.mem_toFinset.mp hw
    have hy' : y₁ ∈ (q c).val.supp :=
      ((q c).val.mem_supp_congr_adj hAdj).mp hw'
    exact (hDmem c y₁).mpr hy'

/-- Every nonmatching vertex set admits an ambient odd-block obstruction. -/
theorem exists_oddBarrier_of_no_matching (G : SimpleGraph V) (S : Set V)
    (hn : ¬ MatchingOn G S) : Nonempty (OddBarrier G S) := by
  obtain ⟨C, _⟩ := exists_oddBarrier_with_even_deficiency G S hn
  exact ⟨C⟩

/-- The two excluded cases in the bypass classification for an odd barrier. -/
theorem bypass_repair_meets_barrier {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) {u v : V} (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S)
    (hm : MatchingOn (bypass G u v) (S ∩ away u v)) : u ∈ C.B ∨ v ∈ C.B := by
  classical
  by_contra! hn
  exact (no_bypass_repair_outside_barrier G S C.B (Finset.univ : Finset (Fin C.m)) C.D
    (fun c _ => C.Dsub c) (fun c _ d _ => C.Ddis c d) (fun c _ => C.Dodd c)
    (fun c _ => C.Dclosed c) (by simpa using C.defect) huv hu hv hn.1 hn.2) hm

theorem bypass_repair_not_singleton {G : SimpleGraph V} {S : Set V}
    (C : OddBarrier G S) {u v : V} (hu : u ∈ C.B) (c : Fin C.m)
    (hm : MatchingOn (bypass G u v) (S ∩ away u v)) : C.D c ≠ {v} := by
  classical
  intro h
  exact (no_bypass_repair_singleton G S C.B (Finset.univ : Finset (Fin C.m)) C.D
    (fun i _ => C.Dsub i) (fun i _ => C.Dout i)
    (fun i _ j _ => C.Ddis i j) (fun i _ => C.Dodd i) (fun i _ => C.Dclosed i)
    (by simpa using C.defect) hu (Finset.mem_univ c) h) hm

end MMN
