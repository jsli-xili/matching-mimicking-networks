/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! # Enumerating one-crossing odd sets

Index the fixed internal matching by `Fin m`, and its two endpoints by `Bool`.
Every query forces one oriented crossing and one whole pair on the source side.
-/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

abbrev Vertex (k m : ℕ) := Sum (Fin k) (Fin m × Bool)
abbrev Node (m : ℕ) := Sum Bool (Fin m)

def source {m : ℕ} : Node m := .inl true
def sink {m : ℕ} : Node m := .inl false

structure Query (m : ℕ) where
  crossing : Fin m
  orientation : Bool
  inside : Fin m
  deriving DecidableEq

def queries (m : ℕ) : List (Query m) :=
  (List.finRange m).flatMap fun i =>
    [false, true].flatMap fun b =>
      ((List.finRange m).filter (· != i)).map fun j => ⟨i,b,j⟩

theorem query_mem {m : ℕ} (q : Query m) (h : q.inside ≠ q.crossing) :
    q ∈ queries m := by
  rcases q with ⟨i,b,j⟩
  cases b <;> simp [queries, h]

def label {k m : ℕ} (q : Query m) : Vertex k m → Node m
  | .inl _ => sink
  | .inr (i,b) =>
    if i = q.crossing then .inl (b == q.orientation)
    else if i = q.inside then source else .inr i

def liftSide {k m : ℕ} (q : Query m) (A : Node m → Bool) : Vertex k m → Bool :=
  A ∘ label q

def IsSTSide {m : ℕ} (A : Node m → Bool) : Prop :=
  A source = true ∧ A sink = false

-- Express the admissibility conditions directly.
def Candidate {k m : ℕ} (B : Vertex k m → Bool) : Prop :=
  (∀ t, B (.inl t) = false) ∧
  ∃ (i : Fin m) (b : Bool) (j : Fin m),
    j ≠ i ∧ B (.inr (i,b)) = true ∧ B (.inr (i,!b)) = false ∧
    (∀ a, a ≠ i → B (.inr (a,false)) = B (.inr (a,true))) ∧
    B (.inr (j,false)) = true

theorem lift_candidate {k m : ℕ} (q : Query m) (hq : q.inside ≠ q.crossing)
    (A : Node m → Bool) (hA : IsSTSide A) : Candidate (liftSide (k := k) q A) := by
  rcases hA with ⟨hs,ht⟩
  refine ⟨?_, q.crossing, q.orientation, q.inside, hq, ?_, ?_, ?_, ?_⟩
  · intro t; simpa [liftSide,label] using ht
  · cases h : q.orientation <;> simpa [liftSide,label,h,source] using hs
  · cases h : q.orientation <;> simpa [liftSide,label,h,sink] using ht
  · intro a ha; simp [liftSide,label,ha]
  · simpa [liftSide,label,hq] using hs

/-- The quotient representation loses no admissible set. -/
theorem candidate_lift {k m : ℕ} (B : Vertex k m → Bool) (hB : Candidate B) :
    ∃ q ∈ queries m, q.inside ≠ q.crossing ∧
      ∃ A : Node m → Bool, IsSTSide A ∧ liftSide q A = B := by
  rcases hB with ⟨hT,i,b,j,hji,hi,hi',hp,hj⟩
  let q : Query m := ⟨i,b,j⟩
  let A : Node m → Bool := fun x => match x with
    | .inl c => c
    | .inr a => B (.inr (a,false))
  refine ⟨q, query_mem q hji, hji, A, ⟨rfl,rfl⟩, ?_⟩
  funext x
  cases x with
  | inl t => exact (hT t).symm
  | inr p =>
    rcases p with ⟨a,c⟩
    by_cases hai : a = i
    · subst a
      cases b <;> cases c <;> simp [liftSide,label,q,A] at hi hi' ⊢ <;> assumption
    · by_cases haj : a = j
      · subst a
        cases c <;> simp [liftSide,label,q,A,hai,source,hj,← hp j hji]
      · cases c <;> simp [liftSide,label,q,A,hai,haj,hp a hai]

/-- Capacities are stored as directed arcs. For an undirected edge, store both
orientations with the same weight. Exactly one contributes across a cut. -/
def cutWeight {V : Type*} [Fintype V] (c : V → V → ℕ) (B : V → Bool) : ℕ :=
  ∑ u, ∑ v, if B u && !B v then c u v else 0

/-- Aggregate parallel arcs, including zero-capacity unused quotient nodes. -/
def quotientCapacity {k m : ℕ} (q : Query m) (c : Vertex k m → Vertex k m → ℕ)
    (x y : Node m) : ℕ :=
  ∑ u, ∑ v, if label q u = x ∧ label q v = y then c u v else 0

theorem quotient_cutWeight {k m : ℕ} (q : Query m)
    (c : Vertex k m → Vertex k m → ℕ) (A : Node m → Bool) :
    cutWeight (quotientCapacity q c) A = cutWeight c (liftSide q A) := by
  classical
  unfold cutWeight quotientCapacity liftSide
  simp only [Function.comp_apply]
  have move (x y : Node m) :
      (if A x && !A y then
        ∑ u : Vertex k m, ∑ v : Vertex k m,
          if label q u = x ∧ label q v = y then c u v else 0
       else 0) =
      ∑ u : Vertex k m, ∑ v : Vertex k m,
        if A x && !A y then
          if label q u = x ∧ label q v = y then c u v else 0
        else 0 := by
    by_cases h : (A x && !A y) = true <;> simp [h]
  simp_rw [move]
  let F (x y : Node m) (u v : Vertex k m) : ℕ :=
    if A x && !A y then
      if label q u = x ∧ label q v = y then c u v else 0
    else 0
  change (∑ x, ∑ y, ∑ u, ∑ v, F x y u v) = _
  calc
    _ = ∑ x, ∑ u, ∑ y, ∑ v, F x y u v := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ y, ∑ v, F x y u v := Finset.sum_comm
    _ = ∑ u, ∑ x, ∑ v, ∑ y, F x y u v := by
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ x, ∑ y, F x y u v := by
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single (label q u)]
      · rw [Finset.sum_eq_single (label q v)]
        · simp [F]
        · intro y _ hy; simp [F,Ne.symm hy]
        · simp
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _; simp [F,Ne.symm hx]
      · simp

/-- A minimum-cut certificate consists of a feasible side whose capacity
is no larger than that of any other feasible side. -/
def IsMinimum {m : ℕ} (c : Node m → Node m → ℕ) (A : Node m → Bool) : Prop :=
  IsSTSide A ∧ ∀ B, IsSTSide B → cutWeight c A ≤ cutWeight c B

end MMN.RandomizedQuartic.CutSearch
