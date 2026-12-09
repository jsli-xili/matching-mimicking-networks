/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.TightCutEnumeration

/-! # Integer flow certificates

Antisymmetric net flow avoids separate forward and reverse flow variables.
A saturated cut certifies its own optimality, independently of how it was found.
-/
namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

section
variable {V : Type*} [Fintype V] [DecidableEq V]

def divergence (f : V → V → ℤ) (u : V) : ℤ := ∑ v, f u v

def flux (f : V → V → ℤ) (A : V → Bool) : ℤ :=
  ∑ u, ∑ v, if A u && !A v then f u v else 0

def FeasibleFlow (c : V → V → ℕ) (s t : V) (f : V → V → ℤ) : Prop :=
  (∀ u v, f u v = -f v u) ∧ (∀ u v, f u v ≤ (c u v : ℤ)) ∧
  (∀ u, u ≠ s → u ≠ t → divergence f u = 0)

theorem internal_flux_zero (f : V → V → ℤ) (A : V → Bool)
    (hs : ∀ u v, f u v = -f v u) :
    (∑ u, ∑ v, if A u && A v then f u v else 0) = 0 := by
  let x : V → V → ℤ := fun u v => if A u && A v then f u v else 0
  have hxy (u v : V) : x u v = -x v u := by
    cases hu : A u <;> cases hv : A v <;> simp [x,hu,hv,hs u v]
  have h := calc
    (∑ u, ∑ v, x u v) = ∑ u, ∑ v, -x v u := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_congr rfl fun v _ => hxy u v
    _ = -(∑ u, ∑ v, x u v) := by
      simp only [Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
  change (∑ u, ∑ v, x u v) = 0
  omega

theorem flux_eq_divergence (f : V → V → ℤ) (A : V → Bool)
    (hs : ∀ u v, f u v = -f v u) :
    flux f A = ∑ u, if A u then divergence f u else 0 := by
  have hsplit (u : V) : (if A u then divergence f u else 0) =
      (∑ v, if A u && A v then f u v else 0) +
      (∑ v, if A u && !A v then f u v else 0) := by
    unfold divergence
    rw [← Finset.sum_add_distrib]
    cases hu : A u
    · simp [hu]
    · simp only [hu, Bool.true_and, if_true]
      apply Finset.sum_congr rfl
      intro v _
      cases hv : A v <;> simp [hv]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [internal_flux_zero f A hs,zero_add]
  rfl

theorem flow_value_eq_flux {c : V → V → ℕ} {s t : V}
    {f : V → V → ℤ} (hf : FeasibleFlow c s t f)
    (A : V → Bool) (hs : A s = true) (ht : A t = false) :
    flux f A = divergence f s := by
  rw [flux_eq_divergence f A hf.1, Finset.sum_eq_single s]
  · simp [hs]
  · intro u _ hu
    by_cases hut : u = t
    · subst u; simp [ht]
    · simp [hf.2.2 u hu hut]
  · simp

theorem flux_le_capacity {c : V → V → ℕ} {s t : V}
    {f : V → V → ℤ} (hf : FeasibleFlow c s t f) (A : V → Bool) :
    flux f A ≤ (cutWeight c A : ℤ) := by
  unfold flux cutWeight
  push_cast
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases h : (A u && !A v) = true <;> simp [h,hf.2.1 u v]

theorem flux_eq_capacity_of_saturated {c : V → V → ℕ}
    {f : V → V → ℤ} (A : V → Bool)
    (h : ∀ u v, A u = true → A v = false → f u v = (c u v : ℤ)) :
    flux f A = (cutWeight c A : ℤ) := by
  unfold flux cutWeight
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  cases hu : A u <;> cases hv : A v <;> simp [hu,hv,h u v]

/-- A feasible flow saturating the cut certifies optimality by weak duality. -/
theorem minimum_of_certificate {c : V → V → ℕ} {s t : V}
    {f : V → V → ℤ} (hf : FeasibleFlow c s t f) (A : V → Bool)
    (hs : A s = true) (ht : A t = false)
    (h : ∀ u v, A u = true → A v = false → f u v = (c u v : ℤ)) :
    ∀ B : V → Bool, B s = true → B t = false → cutWeight c A ≤ cutWeight c B := by
  intro B hBs hBt
  have he := flux_eq_capacity_of_saturated A h
  have hA := flow_value_eq_flux hf A hs ht
  have hB := flow_value_eq_flux hf B hBs hBt
  have hle := flux_le_capacity hf B
  exact_mod_cast (show (cutWeight c A : ℤ) ≤ (cutWeight c B : ℤ) by omega)

/-- The residual closure condition is sufficient to certify the cut. -/
theorem saturated_of_residual_closed {c : V → V → ℕ} {s t : V}
    {f : V → V → ℤ} (hf : FeasibleFlow c s t f) (A : V → Bool)
    (closed : ∀ u v, A u = true → f u v < (c u v : ℤ) → A v = true) :
    ∀ u v, A u = true → A v = false → f u v = (c u v : ℤ) := by
  intro u v hu hv
  have hle := hf.2.1 u v
  by_contra hn
  have hc := closed u v hu (lt_of_le_of_ne hle hn)
  simp [hv] at hc

/-- A signed path augmentation preserves flow feasibility under the
residual-capacity and internal-divergence conditions. -/
theorem augment_flow {c : V → V → ℕ} {s t : V}
    {f p : V → V → ℤ} (hf : FeasibleFlow c s t f)
    (hp : ∀ u v, p u v = -p v u)
    (hres : ∀ u v, f u v + p u v ≤ (c u v : ℤ))
    (hdiv : ∀ u, u ≠ s → u ≠ t → divergence p u = 0) :
    FeasibleFlow c s t (fun u v => f u v + p u v) := by
  refine ⟨?_,hres,?_⟩
  · intro u v
    change f u v + p u v = -(f v u + p v u)
    rw [hf.1 u v,hp u v]
    ring
  · intro u hu ht
    simp [divergence,Finset.sum_add_distrib,
      show (∑ v, f u v) = 0 from hf.2.2 u hu ht,
      show (∑ v, p u v) = 0 from hdiv u hu ht]

theorem augment_value (f p : V → V → ℤ) (s : V)
    (h : divergence p s = 1) :
    divergence (fun u v => f u v + p u v) s = divergence f s + 1 := by
  simpa [divergence,Finset.sum_add_distrib] using congrArg (fun x => divergence f s + x) h

theorem flow_value_bound {c : V → V → ℕ} {s t : V}
    {f : V → V → ℤ} (hf : FeasibleFlow c s t f) :
    divergence f s ≤ ((∑ v, c s v : ℕ) : ℤ) := by
  unfold divergence
  push_cast
  exact Finset.sum_le_sum fun v _ => hf.2.1 s v

end
end MMN.RandomizedQuartic.CutSearch
