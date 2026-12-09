/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.IntegralCutCompleteness
import MMN.QuotientCapacityBound

/-! # Solving the quotient instances and finding a tight set -/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

def nodeIndex {m : ℕ} : Node m → Fin (m+2)
  | .inl true => ⟨0,by omega⟩
  | .inl false => ⟨1,by omega⟩
  | .inr i => ⟨i.val+2,by omega⟩

def indexNode {m : ℕ} (i : Fin (m+2)) : Node m :=
  if h₀ : i.val = 0 then source else if h₁ : i.val = 1 then sink
  else .inr ⟨i.val-2,by omega⟩

def nodeEquiv (m : ℕ) : Node m ≃ Fin (m+2) where
  toFun := nodeIndex
  invFun := indexNode
  left_inv := by
    intro x
    cases x with
    | inl b => cases b <;> rfl
    | inr i => simp [nodeIndex,indexNode]
  right_inv := by
    intro i
    apply Fin.ext
    unfold indexNode
    split <;> rename_i h
    · simpa [source,nodeIndex] using h.symm
    · split <;> rename_i h'
      · simpa [sink,nodeIndex] using h'.symm
      · simp [nodeIndex]; omega

theorem cutWeight_reindex {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (c : X → X → ℕ) (A : Y → Bool) :
    cutWeight (fun x y => c (e.symm x) (e.symm y)) A = cutWeight c (A ∘ e) := by
  classical
  unfold cutWeight
  apply Fintype.sum_equiv e.symm
  intro x
  apply Fintype.sum_equiv e.symm
  intro y
  simp [Function.comp_apply]

def solveQuery {k m : ℕ} (q : Query m) (c : Vertex k m → Vertex k m → ℕ) :
    Option (Node m → Bool) :=
  let e := nodeEquiv m
  let C := quotientCapacity q c
  (solveCut (fun x y => C (e.symm x) (e.symm y)) (e source) (e sink)).map
    fun a => a.side.get ∘ e

theorem solveQuery_complete {k m : ℕ} (q : Query m) (c : Vertex k m → Vertex k m → ℕ) :
    ∃ A, solveQuery q c = some A := by
  let e := nodeEquiv m
  have hne : e source ≠ e sink := by simp [e,source,sink]
  obtain ⟨a,ha⟩ := solveCut_complete
    (fun x y => quotientCapacity q c (e.symm x) (e.symm y)) (e source) (e sink) hne
  exact ⟨a.side.get ∘ e, by simpa [solveQuery,e] using congrArg (Option.map (fun a : CutAnswer (m+2) => a.side.get ∘ e)) ha⟩

theorem solveQuery_minimum {k m : ℕ} (q : Query m) (c : Vertex k m → Vertex k m → ℕ)
    (A : Node m → Bool) (h : solveQuery q c = some A) : IsMinimum (quotientCapacity q c) A := by
  let e := nodeEquiv m
  let C := quotientCapacity q c
  let c' : Fin (m+2) → Fin (m+2) → ℕ := fun x y => C (e.symm x) (e.symm y)
  change (solveCut c' (e source) (e sink)).map (fun a => a.side.get ∘ e) = some A at h
  cases ha : solveCut c' (e source) (e sink) with
  | none => simp [ha] at h
  | some a =>
    simp [ha] at h
    subst A
    obtain ⟨hs,ht,hmin⟩ := solveCut_sound c' (e source) (e sink) a ha
    refine ⟨⟨hs,ht⟩,?_⟩
    intro B hB
    have hle := hmin (B ∘ e.symm) (by simpa [Function.comp_apply] using hB.1)
      (by simpa [Function.comp_apply] using hB.2)
    rw [cutWeight_reindex e C,cutWeight_reindex e C] at hle
    simpa [Function.comp_def] using hle

theorem queries_distinct {m : ℕ} {q : Query m} (h : q ∈ queries m) : q.inside ≠ q.crossing := by
  rcases q with ⟨i,b,j⟩
  simp [queries] at h
  grind

/-- `none` is failure, `some none` is a certified absence of a tight set,
and `some (some B)` returns an expanded tight set and its root query. -/
def scanCuts {k m : ℕ} (c : Vertex k m → Vertex k m → ℕ) (s : ℕ) :
    List (Query m) → Option (Option (Query m × (Vertex k m → Bool)))
  | [] => some none
  | q :: qs =>
    match solveQuery q c with
    | none => none
    | some A =>
      let w := cutWeight (quotientCapacity q c) A
      if w < s then none
      else if w = s then some (some (q,liftSide q A))
      else scanCuts c s qs

def findTightCut {k m : ℕ} (c : Vertex k m → Vertex k m → ℕ) (s : ℕ) :=
  scanCuts c s (queries m)

/-- For admissible capacities, the executable scan returns exactly the
first tight quotient instance, or certifies that none exists. -/
theorem scanCuts_spec {k m : ℕ} (c : Vertex k m → Vertex k m → ℕ) (s : ℕ)
    (lower : ∀ B, Candidate B → s ≤ cutWeight c B)
    (qs : List (Query m)) (hqs : ∀ q ∈ qs, q.inside ≠ q.crossing) :
    (scanCuts c s qs = some none ∧
      ∀ q ∈ qs, ∀ A, IsSTSide A → s < cutWeight (quotientCapacity q c) A) ∨
    ∃ q B, q ∈ qs ∧ scanCuts c s qs = some (some (q,B)) ∧
      Candidate B ∧ cutWeight c B = s := by
  induction qs with
  | nil => left; simp [scanCuts]
  | cons q qs ih =>
    have hne := hqs q (by simp)
    obtain ⟨A,hA⟩ := solveQuery_complete q c
    have hmin := solveQuery_minimum q c A hA
    have hcan := lift_candidate (k := k) q hne A hmin.1
    have hlow := lower _ hcan
    rw [← quotient_cutWeight] at hlow
    by_cases he : cutWeight (quotientCapacity q c) A = s
    · right
      exact ⟨q,_,by simp,by simp [scanCuts,hA,he],hcan,
        (quotient_cutWeight q c A).symm.trans he⟩
    · have hlt : s < cutWeight (quotientCapacity q c) A := lt_of_le_of_ne hlow (Ne.symm he)
      have hnot := not_lt_of_ge hlow
      rcases ih (fun a ha => hqs a (by simp [ha])) with ⟨hscan,hall⟩ | ⟨a,B,ha,hs,hb,hw⟩
      · left
        refine ⟨by simp [scanCuts,hA,hnot,he,hscan],?_⟩
        intro a ha D hD
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hlt.trans_le (hmin.2 D hD)
        · exact hall a ha D hD
      · right
        exact ⟨a,B,by simp [ha],by simp [scanCuts,hA,hnot,he,hs],hb,hw⟩

theorem findTightCut_spec {k m : ℕ} (c : Vertex k m → Vertex k m → ℕ) (s : ℕ)
    (lower : ∀ B, Candidate B → s ≤ cutWeight c B) :
    (findTightCut c s = some none ∧ ¬ ∃ B, Candidate B ∧ cutWeight c B = s) ∨
    ∃ q B, findTightCut c s = some (some (q,B)) ∧ Candidate B ∧ cutWeight c B = s := by
  rcases scanCuts_spec c s lower (queries m) (fun _ h => queries_distinct h) with
    ⟨hs,hall⟩ | ⟨q,B,hq,hs,hB,hw⟩
  · left
    refine ⟨hs,?_⟩
    rintro ⟨B,hB,hw⟩
    obtain ⟨q,hq,_,A,hA,hl⟩ := candidate_lift B hB
    have h := hall q hq A hA
    rw [quotient_cutWeight,hl,hw] at h
    omega
  · exact Or.inr ⟨q,B,hs,hB,hw⟩

end MMN.RandomizedQuartic.CutSearch
