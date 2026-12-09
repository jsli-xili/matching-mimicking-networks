/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RepairWitness

/-!
# Internal pairings

Extracts an internal perfect matching and defines the partner map used to organize
matched pairs.
-/

namespace MMN

/-- Extract the fixed internal matching directly on the internal vertex type. -/
theorem internal_partner {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (hG : Feasible G ∅) :
    ∃ f : Fin n → Fin n, Function.Involutive f ∧ ∀ i, G.Adj (.inr i) (.inr (f i)) := by
  let e : Fin n ↪ Vertex k n := ⟨Sum.inr, Sum.inr_injective⟩
  have hr : retained (k := k) (n := n) ∅ = Set.range e := by
    ext x
    cases x with
    | inl t => simp [retained,e]
    | inr i => simp [retained,e]
  have hp : e ⁻¹' retained (k := k) (n := n) ∅ = Set.univ := by
    ext x
    simp [e,retained]
  have h := (matchingOn_comap_embedding e G (retained ∅) (by rw [hr])).mpr
    ((feasible_iff_matchingOn G ∅).mp hG)
  rw [hp] at h
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f,hf,fun i => (ha i (Set.mem_univ i)).1⟩

/-- A fixed-point-free involution partitions a finite linearly ordered type
    into canonical representatives, each with exactly two endpoints. -/
noncomputable def pairRepEquiv {V : Type*} [LinearOrder V] (f : V → V)
    (hf : Function.Involutive f) (hn : ∀ i, i ≠ f i) :
    ({i : V // i < f i} × Bool) ≃ V where
  toFun x := if x.2 then f x.1.val else x.1.val
  invFun i := if h : i < f i then (⟨i,h⟩,false) else
    (⟨f i, by rw [hf i]; exact lt_of_le_of_ne (le_of_not_gt h) (hn i).symm⟩,true)
  left_inv := by
    rintro ⟨i,b⟩
    cases b
    · simp [i.property]
    · have h : ¬ f i.val < f (f i.val) := by
        rw [hf]
        exact not_lt_of_ge i.property.le
      simp [h] <;> (apply Subtype.ext; exact hf i.val)
  right_inv := by
    intro i
    by_cases h : i < f i <;> simp [h] <;> exact hf i

/-- A perfect matching of the internal vertices gives a bijection `Fin p × Bool ≃ Fin n`
    with `n = 2*p`, whose two vertices in each pair are adjacent. -/
theorem exists_internal_pairing {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (hG : Feasible G ∅) :
    ∃ (p : ℕ) (e : Fin p × Bool ≃ Fin n),
      n = 2*p ∧ ∀ i, G.Adj (.inr (e (i,false))) (.inr (e (i,true))) := by
  classical
  obtain ⟨f,hf,ha⟩ := internal_partner G hG
  have hn (i : Fin n) : i ≠ f i := fun h => (ha i).ne (congrArg Sum.inr h)
  let R := {i : Fin n // i < f i}
  letI : Fintype R := Fintype.ofFinite R
  let p := Fintype.card R
  let q : Fin p ≃ R := (Fintype.equivFin R).symm
  let e := (Equiv.prodCongr q (Equiv.refl Bool)).trans (pairRepEquiv f hf hn)
  refine ⟨p,e,?_,fun i => ?_⟩
  · have h := Fintype.card_congr e
    simpa [Nat.mul_comm] using h.symm
  · change G.Adj (.inr (q i).val) (.inr (f (q i).val))
    exact ha (q i).val

end MMN
