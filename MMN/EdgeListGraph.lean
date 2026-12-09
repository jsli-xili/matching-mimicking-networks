/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.EdgeSafety
import MMN.BEqCompat
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Tauto

/-!
# Explicit edge-list graphs

Defines the finite graph representation, adjacency relation, and edge-addition
operations used by the machine-level constructions.
-/

namespace MMN

/-- A finite undirected graph represented by a list of vertex pairs.
Loops are ignored, and repeated or oppositely oriented pairs have the same semantics. -/
structure EdgeListGraph (k n : ℕ) where
  edges : List (Vertex k n × Vertex k n)

namespace EdgeListGraph

variable {k n : ℕ}

abbrev Edge (k n : ℕ) := Vertex k n × Vertex k n

def toGraph (G : EdgeListGraph k n) : SimpleGraph (Vertex k n) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def adjacent (G : EdgeListGraph k n) (x y : Vertex k n) : Bool :=
  decide (x ≠ y ∧ ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges))

@[simp] theorem adjacent_eq_true (G : EdgeListGraph k n) (x y : Vertex k n) :
    G.adjacent x y = true ↔ G.toGraph.Adj x y := by
  simp [adjacent, toGraph]

def addEdge (G : EdgeListGraph k n) (e : Edge k n) : EdgeListGraph k n :=
  ⟨e :: G.edges⟩

@[simp] theorem toGraph_addEdge (G : EdgeListGraph k n) (e : Edge k n) :
    (G.addEdge e).toGraph = G.toGraph ⊔ SimpleGraph.edge e.1 e.2 := by
  rcases e with ⟨a, b⟩
  ext x y
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  change (x ≠ y ∧ ((x, y) ∈ (a, b) :: G.edges ∨ (y, x) ∈ (a, b) :: G.edges)) ↔
    (x ≠ y ∧ ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges)) ∨
      ((x = a ∧ y = b ∨ x = b ∧ y = a) ∧ x ≠ y)
  simp only [List.mem_cons, Prod.mk.injEq]
  tauto

theorem le_addEdge (G : EdgeListGraph k n) (e : Edge k n) :
    G.toGraph ≤ (G.addEdge e).toGraph := by
  rw [toGraph_addEdge]
  exact le_sup_left

theorem addEdge_adj (G : EdgeListGraph k n) (e : Edge k n) (hne : e.1 ≠ e.2) :
    (G.addEdge e).toGraph.Adj e.1 e.2 := by
  rw [toGraph_addEdge, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩

/-- The list order is fixed independently of matching witnesses. -/
def vertices (k n : ℕ) : List (Vertex k n) :=
  List.ofFn (fun t : Fin k => (Sum.inl t : Vertex k n)) ++
    List.ofFn (fun i : Fin n => (Sum.inr i : Vertex k n))

@[simp] theorem vertices_length (k n : ℕ) : (vertices k n).length = k + n := by
  simp [vertices]

theorem mem_vertices (v : Vertex k n) : v ∈ vertices k n := by
  cases v <;> simp [vertices, List.mem_ofFn]

/-- Enumerate ordered pairs, including diagonals. The saturation pass skips loops
and existing edges; symmetry identifies the two orientations of each edge. -/
def edgeCandidates (k n : ℕ) : List (Edge k n) :=
  (vertices k n).flatMap (fun x => (vertices k n).map (fun y => (x, y)))

theorem mem_edgeCandidates (e : Edge k n) : e ∈ edgeCandidates k n := by
  rcases e with ⟨x, y⟩
  apply List.mem_flatMap.mpr
  exact ⟨x, mem_vertices x, List.mem_map.mpr ⟨y, mem_vertices y, rfl⟩⟩

private theorem flatMap_pair_length (xs ys : List (Vertex k n)) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem edgeCandidates_length (k n : ℕ) :
    (edgeCandidates k n).length = (k + n) * (k + n) := by
  rw [edgeCandidates, flatMap_pair_length, vertices_length]

end EdgeListGraph
end MMN
