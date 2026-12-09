/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.EdgeListGraph
import MMN.Saturation

/-!
# Matching queries

Defines the retained vertex set and matching-oracle interface used by the deterministic
construction.
-/

namespace MMN
open EdgeListGraph

variable {k n : ℕ}

/-- The retained vertex set in the ambient edge-list graph. -/
def retainedBool (X : Finset (Fin k)) : Vertex k n → Bool
  | .inl t => decide (t ∈ X)
  | .inr _ => true

def retainedVertices (X : Finset (Fin k)) : Finset (Vertex k n) :=
  Finset.univ.filter (fun v => retainedBool X v = true)

@[simp] theorem mem_retainedVertices (X : Finset (Fin k)) (v : Vertex k n) :
    v ∈ retainedVertices X ↔ v ∈ retained X := by
  rw [retainedVertices, Finset.mem_filter]
  cases v with
  | inl t => simp [retainedBool, retained]
  | inr i => simp [retainedBool, retained]

theorem coe_retainedVertices (X : Finset (Fin k)) :
    ((retainedVertices X : Finset (Vertex k n)) : Set (Vertex k n)) = retained X := by
  ext v
  exact mem_retainedVertices X v

/-- A perfect matching decision on a finite graph and a set of active vertices.
This interface is shared by ordinary states and bypass repair queries. -/
abbrev MatchingOracle (k n : ℕ) := EdgeListGraph k n → Finset (Vertex k n) → Bool

def MatchingOracleCorrect (oracle : MatchingOracle k n) : Prop :=
  ∀ G S, oracle G S = true ↔ MatchingOn G.toGraph (S : Set (Vertex k n))

def stateOracleOf (oracle : MatchingOracle k n) : StateOracle k n :=
  fun G X => oracle G (retainedVertices X)

theorem stateOracleOf_correct (oracle : MatchingOracle k n) (h : MatchingOracleCorrect oracle) :
    StateOracleCorrect (stateOracleOf oracle) := by
  intro G X
  rw [stateOracleOf, h G (retainedVertices X), coe_retainedVertices, feasible_iff_matchingOn]

/-- Test whether the two distinct outside vertices can be joined by bypassing
one internal matched pair. -/
def crossBool (G : EdgeListGraph k n) (u v x y : Vertex k n) : Bool :=
  decide (x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧
    ((G.adjacent x u = true ∧ G.adjacent v y = true) ∨
      (G.adjacent x v = true ∧ G.adjacent u y = true)))

@[simp] theorem crossBool_eq_true (G : EdgeListGraph k n) (u v x y : Vertex k n) :
    crossBool G u v x y = true ↔ CrossAdj G.toGraph u v x y := by
  simp [crossBool, CrossAdj, away, and_assoc]

/-- Materialize the graph with a given Boolean adjacency predicate. -/
def fromAdjacency (f : Vertex k n → Vertex k n → Bool) : EdgeListGraph k n :=
  ⟨(edgeCandidates k n).filter (fun e => f e.1 e.2)⟩

theorem fromAdjacency_adj (f : Vertex k n → Vertex k n → Bool) (x y : Vertex k n) :
    (fromAdjacency f).toGraph.Adj x y ↔
      x ≠ y ∧ (f x y = true ∨ f y x = true) := by
  change (x ≠ y ∧ ((x,y) ∈ (edgeCandidates k n).filter (fun e => f e.1 e.2) ∨
    (y,x) ∈ (edgeCandidates k n).filter (fun e => f e.1 e.2))) ↔ _
  simp [List.mem_filter, mem_edgeCandidates]

def bypassGraph (G : EdgeListGraph k n) (u v : Vertex k n) : EdgeListGraph k n :=
  fromAdjacency (fun x y => G.adjacent x y || crossBool G u v x y)

theorem toGraph_bypassGraph (G : EdgeListGraph k n) (u v : Vertex k n) :
    (bypassGraph G u v).toGraph = bypass G.toGraph u v := by
  ext x y
  rw [bypassGraph, fromAdjacency_adj]
  simp only [Bool.or_eq_true, adjacent_eq_true, crossBool_eq_true, ← bypass_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, Or.inl h⟩

def bypassVertices (X : Finset (Fin k)) (u v : Vertex k n) : Finset (Vertex k n) :=
  (retainedVertices X).filter (fun x => x ≠ u ∧ x ≠ v)

theorem coe_bypassVertices (X : Finset (Fin k)) (u v : Vertex k n) :
    (bypassVertices X u v : Set (Vertex k n)) = retained X ∩ away u v := by
  ext x
  simp [bypassVertices, away, and_assoc]
  tauto

end MMN
