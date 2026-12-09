/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutCertificate
import MMN.TabulatedDeterminant

/-! # A bounded integral cut solver

The search keeps one materialized path per vertex. The returned pair of a
flow and a cut is checked against the certificate theorem.
-/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

abbrev Paths (n : ℕ) := List.Vector (Option (List (Fin n))) n

def initialPaths {n : ℕ} (s : Fin n) : Paths n :=
  List.Vector.ofFn fun v => if v = s then some [s] else none

def residualPathsStep {n : ℕ} (c : Fin n → Fin n → ℕ)
    (f : Fin n → Fin n → ℤ) (P : Paths n) : Paths n :=
  List.Vector.ofFn fun v =>
    match P.get v with
    | some p => some p
    | none =>
      match (List.finRange n).find? (fun u => (P.get u).isSome && decide (f u v < (c u v : ℤ))) with
      | none => none
      | some u => (P.get u).map (v :: ·)

def residualPaths {n : ℕ} (c : Fin n → Fin n → ℕ)
    (f : Fin n → Fin n → ℤ) (s : Fin n) : ℕ → Paths n
  | 0 => initialPaths s
  | j+1 => residualPathsStep c f (residualPaths c f s j)

theorem paths_step_retains {n : ℕ} (c : Fin n → Fin n → ℕ)
    (f : Fin n → Fin n → ℤ) (P : Paths n) (v : Fin n) (p : List (Fin n))
    (hp : P.get v = some p) : (residualPathsStep c f P).get v = some p := by
  simp [residualPathsStep, List.Vector.get_ofFn,hp]

theorem source_path_retained {n : ℕ} (c : Fin n → Fin n → ℕ)
    (f : Fin n → Fin n → ℤ) (s : Fin n) (j : ℕ) :
    (residualPaths c f s j).get s = some [s] := by
  induction j with
  | zero => simp [residualPaths,initialPaths,List.Vector.get_ofFn]
  | succ j ih => exact paths_step_retains c f _ _ _ ih

/-- A reversed path stores the sink first. `zip` gives reverse arcs. -/
def pathArcs {n : ℕ} : List (Fin n) → List (Fin n × Fin n)
  | v :: u :: rest => (v,u) :: pathArcs (u :: rest)
  | _ => []

def pathIncrement {n : ℕ} (p : List (Fin n)) (u v : Fin n) : ℤ :=
  (if (v,u) ∈ pathArcs p then 1 else 0) -
    (if (u,v) ∈ pathArcs p then 1 else 0)

theorem pathIncrement_skew {n : ℕ} (p : List (Fin n)) (u v : Fin n) :
    pathIncrement p u v = -pathIncrement p v u := by
  unfold pathIncrement
  ring

/-- Each new flow matrix is tabulated, avoiding chains of function closures. -/
def augmentTable {n : ℕ} (F : MatrixTable ℤ n) (p : List (Fin n)) : MatrixTable ℤ n :=
  tabulateMatrix fun u v => readMatrix F u v + pathIncrement p u v

@[simp] theorem read_augmentTable {n : ℕ} (F : MatrixTable ℤ n) (p : List (Fin n))
    (u v : Fin n) : readMatrix (augmentTable F p) u v =
      readMatrix F u v + pathIncrement p u v := by
  simp only [augmentTable, readMatrix, tabulateMatrix, List.Vector.get_ofFn]

structure CutAnswer (n : ℕ) where
  flow : MatrixTable ℤ n
  side : List.Vector Bool n

/-- The checker reads a finite flow-and-cut certificate. -/
def checkAnswer {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n)
    (a : CutAnswer n) : Bool :=
  let f := readMatrix a.flow
  let A := a.side.get
  letI : DecidablePred (fun u : Fin n => ∀ v, f u v = -f v u) := fun _ => inferInstance
  letI : DecidablePred (fun u : Fin n => ∀ v, f u v ≤ (c u v : ℤ)) := fun _ => inferInstance
  letI : DecidablePred (fun u : Fin n => ∀ v, A u = true → A v = false → f u v = (c u v : ℤ)) :=
    fun _ => inferInstance
  decide ((∀ u v, f u v = -f v u) ∧ (∀ u v, f u v ≤ (c u v : ℤ)) ∧
    (∀ u, u ≠ s → u ≠ t → ∑ v, f u v = 0) ∧
    A s = true ∧ A t = false ∧
    (∀ u v, A u = true → A v = false → f u v = (c u v : ℤ)))

theorem checkAnswer_spec {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n) (a : CutAnswer n) :
    checkAnswer c s t a = true ↔ FeasibleFlow c s t (readMatrix a.flow) ∧
      a.side.get s = true ∧ a.side.get t = false ∧
      (∀ u v, a.side.get u = true → a.side.get v = false →
        readMatrix a.flow u v = (c u v : ℤ)) := by
  simp only [checkAnswer, decide_eq_true_eq, FeasibleFlow, divergence, and_assoc]

theorem checkAnswer_sound {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n)
    (a : CutAnswer n) (h : checkAnswer c s t a = true) :
    a.side.get s = true ∧ a.side.get t = false ∧
    ∀ B : Fin n → Bool, B s = true → B t = false →
      cutWeight c a.side.get ≤ cutWeight c B := by
  obtain ⟨hf,hs,ht,hsat⟩ := (checkAnswer_spec c s t a).mp h
  exact ⟨hs,ht, minimum_of_certificate hf _ hs ht hsat⟩

/-- Unit augmentations suffice for the bounded capacities used here.
A cut is returned only after its flow and cut certificate pass `checkAnswer`. -/
def cutLoop {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n) :
    ℕ → MatrixTable ℤ n → Option (CutAnswer n)
  | 0, _ => none
  | fuel+1, F =>
    let P := residualPaths c (readMatrix F) s n
    match P.get t with
    | none =>
      let a : CutAnswer n := ⟨F,List.Vector.ofFn fun v => (P.get v).isSome⟩
      if checkAnswer c s t a then some a else none
    | some p => cutLoop c s t fuel (augmentTable F p)

def solveCut {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n) : Option (CutAnswer n) :=
  cutLoop c s t (1 + ∑ v, c s v) (tabulateMatrix fun _ _ => 0)

theorem cutLoop_checked {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n)
    (fuel : ℕ) (F : MatrixTable ℤ n) (a : CutAnswer n)
    (h : cutLoop c s t fuel F = some a) : checkAnswer c s t a = true := by
  induction fuel generalizing F with
  | zero => simp [cutLoop] at h
  | succ fuel ih =>
    rw [cutLoop] at h
    split at h
    · dsimp only at h
      split at h <;> simp_all
    · exact ih _ h

theorem solveCut_sound {n : ℕ} (c : Fin n → Fin n → ℕ) (s t : Fin n)
    (a : CutAnswer n) (h : solveCut c s t = some a) :
    a.side.get s = true ∧ a.side.get t = false ∧
    ∀ B : Fin n → Bool, B s = true → B t = false →
      cutWeight c a.side.get ≤ cutWeight c B := by
  apply checkAnswer_sound
  exact cutLoop_checked c s t _ _ a h

end MMN.RandomizedQuartic.CutSearch
