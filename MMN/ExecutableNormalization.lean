/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.MatchingExtraction
import Mathlib.Data.Finset.Sort

/-!
# Executable terminal normalization

Implements terminal twisting on the edge-list representation and proves the adjacency
and relabeling specifications.
-/

open scoped symmDiff

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

private def flipRelabel (t : Fin k) : Vertex k (n + 1) ≃ Option (Vertex k n) :=
  leafRelabel t

private def leafAdjacency (G : EdgeListGraph k n) (t : Fin k) :
    Option (Vertex k n) → Option (Vertex k n) → Bool
  | some x, some y => G.adjacent x y
  | none, some y => decide (y = .inl t)
  | some x, none => decide (x = .inl t)
  | none, none => false

private theorem leafAdjacency_symm (G : EdgeListGraph k n) (t : Fin k)
    (x y : Option (Vertex k n)) :
    leafAdjacency G t x y = true ↔ leafAdjacency G t y x = true := by
  cases x <;> cases y <;> simp [leafAdjacency, G.toGraph.adj_comm]

private theorem leafAdjacency_irrefl (G : EdgeListGraph k n) (t : Fin k)
    (x : Option (Vertex k n)) : leafAdjacency G t x x ≠ true := by
  cases x <;> simp [leafAdjacency]

/-- Materialize the same leaf flip as `flipTerminal`, using Boolean adjacency. -/
def flipEdgeList (G : EdgeListGraph k n) (t : Fin k) : EdgeListGraph k (n + 1) :=
  fromAdjacency (fun x y => leafAdjacency G t (flipRelabel t x) (flipRelabel t y))

theorem flipEdgeList_toGraph (G : EdgeListGraph k n) (t : Fin k) :
    (flipEdgeList G t).toGraph = flipTerminal G.toGraph t := by
  ext x y
  rw [flipEdgeList, fromAdjacency_adj]
  have he : leafAdjacency G t (flipRelabel t x) (flipRelabel t y) = true ↔
      (flipTerminal G.toGraph t).Adj x y := by
    rw [flipTerminal_adj_cases]
    unfold flipRelabel
    cases leafRelabel t x <;> cases leafRelabel t y <;> simp [leafAdjacency]
  rw [← (leafAdjacency_symm G t (flipRelabel t x) (flipRelabel t y)), he]
  exact ⟨fun h => h.2.elim id id, fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem flipEdgeList_adj (G : EdgeListGraph k n) (t : Fin k)
    (x y : Vertex k (n+1)) : (flipEdgeList G t).toGraph.Adj x y ↔
      leafAdjacency G t (flipRelabel t x) (flipRelabel t y) = true := by
  rw [flipEdgeList,fromAdjacency_adj,← leafAdjacency_symm G t (flipRelabel t x) (flipRelabel t y)]
  constructor
  · exact fun h => h.2.elim id id
  · intro h
    refine ⟨?_,Or.inl h⟩
    intro hxy
    subst y
    exact leafAdjacency_irrefl G t _ h

/-- The leaf flip transports an added edge to the relabelled original endpoints;
    it creates the same new leaf and leaf edge in both graphs. -/
theorem flipEdgeList_le_sup_edge (G H : EdgeListGraph k n) (a b : Vertex k n)
    (hle : H.toGraph ≤ G.toGraph ⊔ SimpleGraph.edge a b) (t : Fin k) :
    ∃ a' b', (flipEdgeList H t).toGraph ≤
      (flipEdgeList G t).toGraph ⊔ SimpleGraph.edge a' b' := by
  let e := flipRelabel (n := n) t
  refine ⟨e.symm (some a),e.symm (some b),?_⟩
  intro x y hxy
  rw [flipEdgeList_adj] at hxy
  apply (SimpleGraph.sup_adj ..).mpr
  cases hx : e x with
  | none =>
    left
    rw [flipEdgeList_adj]
    change leafAdjacency G t (e x) (e y) = true
    change leafAdjacency H t (e x) (e y) = true at hxy
    rw [hx] at hxy ⊢
    cases hy : e y <;> simp only [hy, leafAdjacency] at hxy ⊢ <;> exact hxy
  | some u =>
    cases hy : e y with
    | none =>
      left
      rw [flipEdgeList_adj]
      change leafAdjacency G t (e x) (e y) = true
      change leafAdjacency H t (e x) (e y) = true at hxy
      rw [hx,hy] at hxy ⊢
      exact hxy
    | some v =>
      change leafAdjacency H t (e x) (e y) = true at hxy
      rw [hx,hy] at hxy
      have hh : H.toGraph.Adj u v := (adjacent_eq_true H u v).mp hxy
      rcases (SimpleGraph.sup_adj ..).mp (hle hh) with hg | he
      · left
        rw [flipEdgeList_adj]
        change leafAdjacency G t (e x) (e y) = true
        rw [hx,hy]
        exact (adjacent_eq_true G u v).mpr hg
      · right
        rw [SimpleGraph.edge_adj] at he ⊢
        have hxe : x = e.symm (some u) := e.injective (by rw [hx,e.apply_symm_apply])
        have hye : y = e.symm (some v) := e.injective (by rw [hy,e.apply_symm_apply])
        refine ⟨?_,fun h => hh.ne (Option.some.inj (hx.symm.trans ((congrArg e h).trans hy)))⟩
        rcases he.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨hxe,hye⟩
        · exact Or.inr ⟨hxe,hye⟩

/-- Flip the listed terminals, adding one internal vertex per list entry.
    For a list of distinct labels this translates the feasible states by symmetric difference. -/
def flipEdgeListLabels (G : EdgeListGraph k n) : (xs : List (Fin k)) →
    EdgeListGraph k (n + xs.length)
  | [] => G
  | t :: ts => flipEdgeList (flipEdgeListLabels G ts) t

theorem feasible_flipEdgeListLabels (G : EdgeListGraph k n) (xs : List (Fin k))
    (hn : xs.Nodup) (X : Finset (Fin k)) :
    Feasible (flipEdgeListLabels G xs).toGraph X ↔ Feasible G.toGraph (X ∆ xs.toFinset) := by
  induction xs generalizing X with
  | nil =>
    have hzero : X ∆ (∅ : Finset (Fin k)) = X := symmDiff_bot X
    change Feasible G.toGraph X ↔ Feasible G.toGraph (X ∆ (∅ : Finset (Fin k)))
    rw [hzero]
  | cons t ts ih =>
    have h := List.nodup_cons.mp hn
    have ht : t ∉ ts.toFinset := by simpa using h.1
    rw [flipEdgeListLabels, flipEdgeList_toGraph, feasible_flipTerminal, ih h.2]
    rw [symmDiff_assoc, Finset.symmDiff_eq_union (Finset.disjoint_singleton_left.mpr ht)]
    have he : ({t} ∪ ts.toFinset : Finset (Fin k)) = (t :: ts).toFinset := by
      ext a
      simp
    rw [he]

/-- The sorted label list gives a canonical order for the set flip. -/
def flipEdgeListSet (G : EdgeListGraph k n) (Y : Finset (Fin k)) :
    EdgeListGraph k (n + Y.sort.length) := flipEdgeListLabels G Y.sort

theorem feasible_flipEdgeListSet (G : EdgeListGraph k n) (Y X : Finset (Fin k)) :
    Feasible (flipEdgeListSet G Y).toGraph X ↔ Feasible G.toGraph (X ∆ Y) := by
  have h := feasible_flipEdgeListLabels G Y.sort (Y.sort_nodup _) X
  rw [Finset.sort_toFinset] at h
  exact h

theorem flipEdgeListSet_normalized (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (hY : Feasible G.toGraph Y) : Feasible (flipEdgeListSet G Y).toGraph ∅ := by
  apply (feasible_flipEdgeListSet G Y ∅).mpr
  have he : (∅ : Finset (Fin k)) ∆ Y = Y := bot_symmDiff Y
  rw [he]
  exact hY

/-- Repeated terminal flips still transport one extra edge to one extra edge. -/
theorem flipEdgeListLabels_le_sup_edge (G H : EdgeListGraph k n)
    (a b : Vertex k n) (hle : H.toGraph ≤ G.toGraph ⊔ SimpleGraph.edge a b)
    (xs : List (Fin k)) : ∃ a' b', (flipEdgeListLabels H xs).toGraph ≤
      (flipEdgeListLabels G xs).toGraph ⊔ SimpleGraph.edge a' b' := by
  induction xs with
  | nil => exact ⟨a,b,hle⟩
  | cons t ts ih =>
    obtain ⟨a',b',hab⟩ := ih
    exact flipEdgeList_le_sup_edge (flipEdgeListLabels G ts) (flipEdgeListLabels H ts) a' b' hab t

theorem flipEdgeListSet_le_sup_edge (G H : EdgeListGraph k n)
    (a b : Vertex k n) (hle : H.toGraph ≤ G.toGraph ⊔ SimpleGraph.edge a b)
    (Y : Finset (Fin k)) : ∃ a' b', (flipEdgeListSet H Y).toGraph ≤
      (flipEdgeListSet G Y).toGraph ⊔ SimpleGraph.edge a' b' :=
  flipEdgeListLabels_le_sup_edge G H a b hle Y.sort

end MMN
