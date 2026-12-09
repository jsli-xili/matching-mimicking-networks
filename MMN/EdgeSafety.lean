/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Bypass

/-!
# Edge safety

Characterizes safe edge additions and matched-pair deletions, and proves persistence of
witnesses for rejected edges.
-/

namespace MMN

variable {V : Type*}

/-- If every cross edge already exists, deleting a matched pair preserves
all matching states containing that pair. -/
theorem matchingOn_delete_safe_pair (G : SimpleGraph V) (S : Set V) {u v : V}
    (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S)
    (hcross : ∀ x y, CrossAdj G u v x y → G.Adj x y) :
    MatchingOn G S ↔ MatchingOn G (S ∩ away u v) := by
  constructor
  · intro h
    obtain ⟨p,hp,ha⟩ := matchingOn_bypass huv.ne hu hv h
    exact ⟨p,hp,fun x hx => ⟨(ha x hx).1.elim id (hcross x (p x)),(ha x hx).2⟩⟩
  · exact matchingOn_insert_pair huv hu hv

/-- A state newly made feasible by one edge must contain both endpoints. -/
theorem rejected_edge_endpoints (G : SimpleGraph V) (S : Set V) {a b : V}
    (hbad : ¬ MatchingOn G S) (hgood : MatchingOn (G ⊔ SimpleGraph.edge a b) S) :
    a ∈ S ∧ b ∈ S := by
  classical
  obtain ⟨p,hp,ha⟩ := hgood
  have hex : ∃ x ∈ S, ¬ G.Adj x (p x) := by
    by_contra! hn
    exact hbad ⟨p,hp,fun x hx => ⟨hn x hx,(ha x hx).2⟩⟩
  obtain ⟨x,hx,hn⟩ := hex
  have he := ((SimpleGraph.sup_adj ..).mp (ha x hx).1).resolve_left hn
  rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁ ▸ hx,h₂ ▸ (ha x hx).2⟩
  · exact ⟨h₂ ▸ (ha x hx).2,h₁ ▸ hx⟩

/-- An oriented rejected cross edge supplies exactly the clone witness
required by the finite repair-rank argument. -/
theorem matchingOn_clone_of_rejected_cross_edge (G : SimpleGraph V) (S : Set V)
    {u v a b : V} (ha : a ∈ away u v) (hb : b ∈ away u v)
    (hab : a ≠ b) (hau : G.Adj a u) (hbv : G.Adj b v)
    (hbad : ¬ MatchingOn G S) (hgood : MatchingOn (G ⊔ SimpleGraph.edge a b) S) :
    MatchingOn (clonePair G u v) (cloneState S) := by
  obtain ⟨haS,hbS⟩ := rejected_edge_endpoints G S hbad hgood
  exact matchingOn_clone_of_added_edge haS hbS ha hb hab hau hbv hbad hgood

/-- Rejecting an edge once is sufficient: later safe additions preserve
both the rejection and its saved witness. -/
theorem rejected_edge_witness_persists {k n : ℕ} {G H : SimpleGraph (Vertex k n)}
    (hle : G ≤ H) (heq : Equivalent G H) (a b : Vertex k n)
    (X : Finset (Fin k)) (hbad : ¬ Feasible G X)
    (hgood : Feasible (G ⊔ SimpleGraph.edge a b) X) :
    ¬ Feasible H X ∧ Feasible (H ⊔ SimpleGraph.edge a b) X := by
  refine ⟨fun h => hbad ((heq X).mpr h),?_⟩
  apply feasible_mono (G := G ⊔ SimpleGraph.edge a b) _ hgood
  intro x y h
  rcases (SimpleGraph.sup_adj ..).mp h with hG | hE
  · exact (SimpleGraph.sup_adj ..).mpr (Or.inl (hle hG))
  · exact (SimpleGraph.sup_adj ..).mpr (Or.inr hE)

end MMN
