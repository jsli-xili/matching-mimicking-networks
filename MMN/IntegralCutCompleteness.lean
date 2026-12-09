/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.ResidualPathProof

/-! # Termination and completeness of integral cut search -/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators
variable {n : ℕ}

def reached (P : Paths n) : Finset (Fin n) := Finset.univ.filter fun v => (P.get v).isSome

@[simp] theorem mem_reached (P : Paths n) (v : Fin n) :
    v ∈ reached P ↔ (P.get v).isSome = true := by simp [reached]

theorem reached_step_mono (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (P : Paths n) : reached P ⊆ reached (residualPathsStep c f P) := by
  intro u hu
  rw [mem_reached] at hu ⊢
  cases h : P.get u with
  | none => simp [h] at hu
  | some p => simp [paths_step_retains c f P u p h]

theorem reached_step_edge (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (P : Paths n) (u v : Fin n) (hu : u ∈ reached P)
    (hr : f u v < (c u v : ℤ)) : v ∈ reached (residualPathsStep c f P) := by
  rw [mem_reached] at hu ⊢
  cases hv : P.get v with
  | some p => simp [paths_step_retains c f P v p hv]
  | none =>
    simp only [residualPathsStep,List.Vector.get_ofFn,hv]
    cases hfind : (List.finRange n).find? (fun w => (P.get w).isSome && decide (f w v < (c w v : ℤ))) with
    | none =>
      have hbad := (List.find?_eq_none.mp hfind) u (by simp)
      simp [hu,hr] at hbad
    | some w =>
      have hw := List.find?_some hfind
      cases h : P.get w <;> simp_all

def Closed (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ) (P : Paths n) : Prop :=
  ∀ u v, u ∈ reached P → f u v < (c u v : ℤ) → v ∈ reached P

theorem closed_step_eq (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (P : Paths n) (hP : Closed c f P) : residualPathsStep c f P = P := by
  apply List.Vector.ext
  intro v
  cases hv : P.get v with
  | some p => exact paths_step_retains c f P v p hv
  | none =>
    simp only [residualPathsStep,List.Vector.get_ofFn,hv]
    have hfind : (List.finRange n).find? (fun w => (P.get w).isSome && decide (f w v < (c w v : ℤ))) = none := by
      apply List.find?_eq_none.mpr
      intro u _ hu
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
      have hm := hP u v ((mem_reached P u).mpr hu.1) hu.2
      simp [mem_reached,hv] at hm
    simp [hfind]

theorem not_closed_card_grows (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (P : Paths n) (hP : ¬ Closed c f P) :
    (reached P).card < (reached (residualPathsStep c f P)).card := by
  classical
  have hs := reached_step_mono c f P
  apply Finset.card_lt_card
  refine lt_of_le_of_ne hs ?_
  intro he
  apply hP
  intro u v hu hr
  exact he.symm ▸ reached_step_edge c f P u v hu hr

theorem reached_or_closed (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) (j : ℕ) : Closed c f (residualPaths c f s j) ∨
      j + 1 ≤ (reached (residualPaths c f s j)).card := by
  classical
  induction j with
  | zero =>
    right
    apply Finset.card_pos.mpr
    exact ⟨s,by simp [mem_reached,source_path_retained]⟩
  | succ j ih =>
    rcases ih with h | h
    · left
      rw [residualPaths,closed_step_eq c f _ h]
      exact h
    · by_cases hc : Closed c f (residualPaths c f s j)
      · left; rw [residualPaths,closed_step_eq c f _ hc]; exact hc
      · right
        have hg := not_closed_card_grows c f _ hc
        change _ ≤ (reached (residualPathsStep c f (residualPaths c f s j))).card
        omega

theorem residual_closed (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ) (s : Fin n) :
    Closed c f (residualPaths c f s n) := by
  rcases reached_or_closed c f s n with h | h
  · exact h
  · have hle : (reached (residualPaths c f s n)).card ≤ n := by
      simpa using Finset.card_le_card (Finset.subset_univ (reached (residualPaths c f s n)))
    omega

theorem checkAnswer_of_certificate {c : Fin n → Fin n → ℕ} {s t : Fin n}
    (a : CutAnswer n) (hf : FeasibleFlow c s t (readMatrix a.flow))
    (hs : a.side.get s = true) (ht : a.side.get t = false)
    (h : ∀ u v, a.side.get u = true → a.side.get v = false →
        readMatrix a.flow u v = (c u v : ℤ)) : checkAnswer c s t a = true := by
  exact (checkAnswer_spec c s t a).mpr ⟨hf,hs,ht,h⟩

/-- The remaining fuel strictly exceeds the remaining possible flow value.
The last iteration is reserved for returning the saturated cut. -/
theorem cutLoop_complete (c : Fin n → Fin n → ℕ) (s t : Fin n) (hne : s ≠ t)
    (fuel : ℕ) (F : MatrixTable ℤ n)
    (hf : FeasibleFlow c s t (readMatrix F))
    (hbudget : ((∑ v, c s v : ℕ) : ℤ) < divergence (readMatrix F) s + (fuel : ℤ)) :
    ∃ a, cutLoop c s t fuel F = some a := by
  induction fuel generalizing F with
  | zero =>
    have hb := flow_value_bound hf
    simp only [Nat.cast_zero, add_zero] at hbudget
    exact False.elim ((not_lt_of_ge hb) hbudget)
  | succ fuel ih =>
    let P := residualPaths c (readMatrix F) s n
    have hvalid := residualPaths_valid c (readMatrix F) s n
    change PathTableValid c (readMatrix F) s P at hvalid
    cases hp : P.get t with
    | none =>
      let a : CutAnswer n := ⟨F,List.Vector.ofFn fun v => (P.get v).isSome⟩
      have hsource : P.get s = some [s] := source_path_retained c (readMatrix F) s n
      have hs : a.side.get s = true := by simp [a,List.Vector.get_ofFn,hsource]
      have ht : a.side.get t = false := by simp [a,List.Vector.get_ofFn,hp]
      have hclosed : Closed c (readMatrix F) P := residual_closed c (readMatrix F) s
      have hcl : ∀ u v, a.side.get u = true → readMatrix F u v < (c u v : ℤ) → a.side.get v = true := by
        intro u v hu hr
        simpa [a,List.Vector.get_ofFn] using (mem_reached P v).mp
          (hclosed u v ((mem_reached P u).mpr (by simpa [a,List.Vector.get_ofFn] using hu)) hr)
      have hsat := saturated_of_residual_closed hf a.side.get hcl
      have hcheck := checkAnswer_of_certificate a hf hs ht hsat
      refine ⟨a,?_⟩
      rw [cutLoop]
      change (match P.get t with
        | none => if checkAnswer c s t a then some a else none
        | some p => cutLoop c s t fuel (augmentTable F p)) = some a
      simp [hp,hcheck]
    | some p =>
      have hpath := (hvalid t p hp).1
      obtain ⟨hnew,hvalue⟩ := augment_residual_path hf hpath hne
      have hread : (readMatrix (augmentTable F p) : Fin n → Fin n → ℤ) =
          fun u v => readMatrix F u v + pathIncrement p u v := by
        funext u v
        exact read_augmentTable F p u v
      have hnew' : FeasibleFlow c s t (readMatrix (augmentTable F p)) := hread.symm ▸ hnew
      have hvalue' : divergence (readMatrix (augmentTable F p)) s = divergence (readMatrix F) s + 1 :=
        hread.symm ▸ hvalue
      have hbudget' : ((∑ v, c s v : ℕ) : ℤ) < divergence (readMatrix (augmentTable F p)) s + (fuel : ℤ) := by
        rw [hvalue']
        simp only [Nat.cast_add, Nat.cast_one] at hbudget
        omega
      obtain ⟨a,ha⟩ := ih _ hnew' hbudget'
      have hp' : (residualPaths c (readMatrix F) s n).get t = some p := hp
      exact ⟨a,by simpa only [cutLoop,hp'] using ha⟩

theorem solveCut_complete (c : Fin n → Fin n → ℕ) (s t : Fin n) (hne : s ≠ t) :
    ∃ a, solveCut c s t = some a := by
  have hzero : (readMatrix (tabulateMatrix fun _ _ : Fin n => (0 : ℤ)) : Fin n → Fin n → ℤ) =
      fun _ _ => 0 := readMatrix_tabulate _
  unfold solveCut
  apply cutLoop_complete c s t hne
  · have hf : FeasibleFlow c s t (fun _ _ => 0) := by simp [FeasibleFlow,divergence]
    exact hzero.symm ▸ hf
  · rw [hzero]
    simp only [divergence, Finset.sum_const_zero, zero_add, Nat.cast_add, Nat.cast_one]
    omega

end MMN.RandomizedQuartic.CutSearch
