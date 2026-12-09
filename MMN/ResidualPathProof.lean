/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.IntegralCutSolver

/-! # Residual paths and unit flow increments -/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

variable {n : ℕ}

inductive ResidualPath (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) : Fin n → List (Fin n) → Prop
  | start : ResidualPath c f s s [s]
  | extend {u v : Fin n} {p : List (Fin n)} :
      ResidualPath c f s u (u :: p) → v ∉ u :: p → f u v < (c u v : ℤ) →
      ResidualPath c f s v (v :: u :: p)

theorem path_head {c : Fin n → Fin n → ℕ} {f : Fin n → Fin n → ℤ}
    {s v : Fin n} {p : List (Fin n)} (h : ResidualPath c f s v p) :
    ∃ rest, p = v :: rest := by
  cases h with
  | start => exact ⟨[],rfl⟩
  | extend => exact ⟨_,rfl⟩

theorem path_nodup {c : Fin n → Fin n → ℕ} {f : Fin n → Fin n → ℤ}
    {s v : Fin n} {p : List (Fin n)} (h : ResidualPath c f s v p) : p.Nodup := by
  induction h with
  | start => simp
  | extend _ hf _ ih => exact List.nodup_cons.mpr ⟨hf,ih⟩

theorem pathArc_mem_vertices (p : List (Fin n)) (u v : Fin n)
    (h : (u,v) ∈ pathArcs p) : u ∈ p ∧ v ∈ p := by
  induction p with
  | nil => simp [pathArcs] at h
  | cons a p ih =>
    cases p with
    | nil => simp [pathArcs] at h
    | cons b p =>
      rw [pathArcs,List.mem_cons] at h
      rcases h with h | h
      · cases h; simp
      · obtain ⟨hu,hv⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hu,List.mem_cons_of_mem _ hv⟩

def arcIncrement (a b u v : Fin n) : ℤ :=
  (if u = a ∧ v = b then 1 else 0) - (if u = b ∧ v = a then 1 else 0)

theorem increment_extend (a b : Fin n) (p : List (Fin n)) (h : b ∉ a :: p)
    (u v : Fin n) : pathIncrement (b :: a :: p) u v =
      arcIncrement a b u v + pathIncrement (a :: p) u v := by
  have hdis (x y : Fin n) (he : (x,y) = (b,a)) : (x,y) ∉ pathArcs (a::p) := by
    intro hm
    have hb := (pathArc_mem_vertices (a::p) x y hm).1
    have he1 : x = b := congrArg Prod.fst he
    exact h (he1 ▸ hb)
  have hnew (x y : Fin n) :
      (if (x,y) ∈ pathArcs (b :: a :: p) then (1 : ℤ) else 0) =
        (if (x,y) = (b,a) then 1 else 0) + (if (x,y) ∈ pathArcs (a :: p) then 1 else 0) := by
    simp only [pathArcs, List.mem_cons]
    by_cases he : (x,y) = (b,a)
    · simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      simp
      exact hdis _ _ rfl
    · simp [he]
  have hforward : (v,u) = (b,a) ↔ u = a ∧ v = b := by simp [and_comm]
  unfold pathIncrement arcIncrement
  rw [hnew, hnew]
  simp only [hforward, Prod.mk.injEq]
  ring

theorem arc_divergence (a b u : Fin n) :
    divergence (arcIncrement a b) u = (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  unfold divergence arcIncrement
  have hsum (x y : Fin n) :
      (∑ v : Fin n, if u = x ∧ v = y then (1 : ℤ) else 0) = if u = x then 1 else 0 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  rw [Finset.sum_sub_distrib, hsum, hsum]

theorem path_divergence {c : Fin n → Fin n → ℕ} {f : Fin n → Fin n → ℤ}
    {s v : Fin n} {p : List (Fin n)} (h : ResidualPath c f s v p) (u : Fin n) :
    divergence (pathIncrement p) u = (if u = s then 1 else 0) - (if u = v then 1 else 0) := by
  induction h with
  | start => simp [divergence,pathIncrement,pathArcs]
  | @extend a b p h hf hr ih =>
    calc
      _ = divergence (arcIncrement a b) u + divergence (pathIncrement (a::p)) u := by
        simp only [divergence,increment_extend a b p hf,Finset.sum_add_distrib]
      _ = _ := by rw [arc_divergence,ih]; ring

theorem positive_increment_residual {c : Fin n → Fin n → ℕ} {f : Fin n → Fin n → ℤ}
    {s t : Fin n} {p : List (Fin n)} (h : ResidualPath c f s t p) (u v : Fin n)
    (hp : 0 < pathIncrement p u v) : f u v < (c u v : ℤ) := by
  induction h with
  | start => simp [pathIncrement,pathArcs] at hp
  | @extend a b p h hf hr ih =>
    by_cases he : u = a ∧ v = b
    · rcases he with ⟨rfl,rfl⟩; exact hr
    · have hnon : arcIncrement a b u v ≤ 0 := by unfold arcIncrement; rw [if_neg he]; split <;> omega
      rw [increment_extend a b p hf] at hp
      exact ih (by omega)

theorem increment_le_one (p : List (Fin n)) (u v : Fin n) : pathIncrement p u v ≤ 1 := by
  unfold pathIncrement
  split <;> split <;> omega

theorem augment_residual_path {c : Fin n → Fin n → ℕ} {f : Fin n → Fin n → ℤ}
    {s t : Fin n} {p : List (Fin n)} (hf : FeasibleFlow c s t f)
    (hp : ResidualPath c f s t p) (hne : s ≠ t) :
    FeasibleFlow c s t (fun u v => f u v + pathIncrement p u v) ∧
    divergence (fun u v => f u v + pathIncrement p u v) s = divergence f s + 1 := by
  refine ⟨augment_flow hf (pathIncrement_skew p) ?_ ?_, augment_value _ _ _ ?_⟩
  · intro u v
    have hcap := hf.2.1 u v
    have hone := increment_le_one p u v
    by_cases h : 0 < pathIncrement p u v
    · have hr := positive_increment_residual hp u v h; omega
    · omega
  · intro u hs ht; simp [path_divergence hp u,hs,ht]
  · simp [path_divergence hp s,hne]

/-- All vertices of a stored path have already been discovered. -/
def PathTableValid (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) (P : Paths n) : Prop :=
  ∀ v p, P.get v = some p → ResidualPath c f s v p ∧
    ∀ u ∈ p, (P.get u).isSome = true

theorem initialPaths_valid (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) : PathTableValid c f s (initialPaths s) := by
  intro v p hp
  simp only [initialPaths,List.Vector.get_ofFn] at hp
  split at hp
  · rename_i h; subst v; simp at hp; subst p
    refine ⟨ResidualPath.start,?_⟩
    intro u hu; simp at hu; subst u; simp [initialPaths,List.Vector.get_ofFn]
  · simp at hp

theorem step_valid (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) (P : Paths n) (hP : PathTableValid c f s P) :
    PathTableValid c f s (residualPathsStep c f P) := by
  intro v p hp
  have keep (u : Fin n) (hu : (P.get u).isSome = true) :
      ((residualPathsStep c f P).get u).isSome = true := by
    cases h : P.get u with
    | none => simp [h] at hu
    | some q => simp [paths_step_retains c f P u q h]
  simp only [residualPathsStep,List.Vector.get_ofFn] at hp
  cases hv : P.get v with
  | some q =>
    simp [hv] at hp; subst p
    exact ⟨(hP v q hv).1,fun u hu => keep u ((hP v q hv).2 u hu)⟩
  | none =>
    rw [hv] at hp
    cases hfind : (List.finRange n).find? (fun u => (P.get u).isSome && decide (f u v < (c u v : ℤ))) with
    | none => simp [hfind] at hp
    | some u =>
      have hu := List.find?_some hfind
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
      cases hq : P.get u with
      | none => simp [hq] at hu
      | some q =>
        simp [hfind,hq] at hp; subst p
        obtain ⟨hpath,hvisited⟩ := hP u q hq
        obtain ⟨rest,rfl⟩ := path_head hpath
        have hfresh : v ∉ u :: rest := by
          intro hm; have hh := hvisited v hm; simp [hv] at hh
        refine ⟨ResidualPath.extend hpath hfresh hu.2,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [residualPathsStep,List.Vector.get_ofFn,hv,hfind,hq]
        · exact keep w (hvisited w hw)

theorem residualPaths_valid (c : Fin n → Fin n → ℕ) (f : Fin n → Fin n → ℤ)
    (s : Fin n) (j : ℕ) : PathTableValid c f s (residualPaths c f s j) := by
  induction j with
  | zero => exact initialPaths_valid c f s
  | succ j ih => exact step_valid c f s _ ih

end MMN.RandomizedQuartic.CutSearch
