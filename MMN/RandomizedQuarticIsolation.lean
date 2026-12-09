/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticEnvelope
import Mathlib.Data.Fintype.Pi

/-! Generalized weighted isolation on finite exponent supports and
deterministic verification by perturbations. -/

namespace MMN.RandomizedQuartic
open scoped BigOperators

section Counting
variable {I A : Type*} [Fintype I] [DecidableEq I]

/-- The coordinate drawn as `t : Fin q` gives the positive weight `t + 1`. -/
def weightedExponentScore {q : ℕ} (exponent : A → I → ℕ) (w : I → Fin q) (x : A) : ℤ :=
  ∑ i, ((w i).val + 1 : ℤ) * exponent x i

/-- A support element minimizes the score over the whole support. -/
def IsWeightMinimum (S : Finset A) {q : ℕ} (exponent : A → I → ℕ)
    (w : I → Fin q) (x : A) : Prop :=
  x ∈ S ∧ ∀ z ∈ S, weightedExponentScore exponent w x ≤ weightedExponentScore exponent w z

/-- Weight assignments that fail to give the support a unique minimizer. -/
noncomputable def uniqueMinimumFailures (S : Finset A) (exponent : A → I → ℕ)
    (q : ℕ) : Finset (I → Fin q) := by
  classical
  exact Finset.univ.filter fun w => ¬ ∃! x, IsWeightMinimum S exponent w x

private def TiedAt (S : Finset A) {q : ℕ} (exponent : A → I → ℕ)
    (i : I) (w : I → Fin q) : Prop :=
  ∃ x y, exponent x i < exponent y i ∧
    IsWeightMinimum S exponent w x ∧ IsWeightMinimum S exponent w y

private noncomputable def tiedWeights (S : Finset A) {q : ℕ}
    (exponent : A → I → ℕ) (i : I) : Finset (I → Fin q) := by
  classical
  exact Finset.univ.filter (TiedAt S exponent i)

private theorem coordinate_tie_count (S : Finset A) (exponent : A → I → ℕ)
    (q s : ℕ) (hbound : ∀ x ∈ S, ∀ i, exponent x i ≤ s) (i : I) :
    (tiedWeights S (q := q) exponent i).card * q ≤ Fintype.card (I → Fin q) * s := by
  classical
  let e := Equiv.funSplitAt i (Fin q)
  let omitCoord (w : I → Fin q) := (e w).2
  let bad := tiedWeights S (q := q) exponent i
  have hFiber (u : {j : I // j ≠ i} → Fin q) :
      (bad.filter (fun w => omitCoord w = u)).card ≤ s := by
    let offset (x : A) : ℤ := ∑ j ∈ Finset.univ.erase i,
      if h : j ≠ i then ((u ⟨j, h⟩).val + 1 : ℤ) * exponent x j else 0
    have hscore (t : Fin q) (x : A) :
        weightedExponentScore exponent (e.symm (t, u)) x =
          offset x + (exponent x i : ℤ) * ((t.val : ℤ) + 1) := by
      unfold weightedExponentScore offset
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hji := (Finset.mem_erase.mp hj).1
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hji]
      · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, mul_comm]
    let T := Finset.univ.filter fun t : Fin q => TiedAt S exponent i (e.symm (t, u))
    let parameter : Fin q ↪ ℤ :=
      ⟨fun t => (t.val : ℤ) + 1, by
        intro t v h
        apply Fin.ext
        change (t.val : ℤ) + 1 = (v.val : ℤ) + 1 at h
        omega⟩
    have hparameter (t : Fin q) : parameter t = (t.val : ℤ) + 1 := rfl
    have hT : T.card ≤ s := by
      rw [← Finset.card_map parameter]
      apply envelope_tie_count S offset (fun x => exponent x i) s
      · exact fun x hx => hbound x hx i
      · intro v hv
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨x, y, hxy, ⟨hx, hminx⟩, ⟨hy, hminy⟩⟩ := (Finset.mem_filter.mp ht).2
        refine ⟨x, hx, y, hy, hxy, ?_, ?_⟩
        · intro z hz
          simpa only [hscore, hparameter] using hminx z hz
        · intro z hz
          simpa only [hscore, hparameter] using hminy z hz
    let fill : Fin q ↪ (I → Fin q) :=
      ⟨fun t => e.symm (t, u), fun _ _ h => congrArg Prod.fst (e.symm.injective h)⟩
    have hmap : T.map fill = bad.filter (fun w => omitCoord w = u) := by
      ext w
      constructor
      · intro hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact (Finset.mem_filter.mp ht).2
        · change (e (e.symm (t, u))).2 = u
          rw [e.apply_symm_apply]
      · intro hw
        obtain ⟨hbad, hu⟩ := Finset.mem_filter.mp hw
        have hfill : e.symm ((e w).1, u) = w := by
          change (e w).2 = u at hu
          rw [← hu, Prod.mk.eta, e.symm_apply_apply]
        exact Finset.mem_map.mpr ⟨(e w).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfill.symm ▸ (Finset.mem_filter.mp hbad).2⟩,
          hfill⟩
    rw [← hmap, Finset.card_map]
    exact hT
  have hcount : bad.card ≤ Fintype.card ({j : I // j ≠ i} → Fin q) * s := by
    rw [Finset.card_eq_sum_card_fiberwise (f := omitCoord) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc
      _ ≤ ∑ _u : {j : I // j ≠ i} → Fin q, s :=
        Finset.sum_le_sum fun u _ => hFiber u
      _ = _ := by simp
  calc
    _ ≤ (Fintype.card ({j : I // j ≠ i} → Fin q) * s) * q :=
      Nat.mul_le_mul_right q hcount
    _ = Fintype.card (I → Fin q) * s := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
      ac_rfl

/-- The probability of a tie at the minimum is at most `|I| * s / q`
for positive `q`. The count is independent of the size of the support. -/
theorem generalized_isolation_bad_count (S : Finset A) (exponent : A → I → ℕ)
    (q s : ℕ) (hne : S.Nonempty) (hinj : Set.InjOn exponent S)
    (hbound : ∀ x ∈ S, ∀ i, exponent x i ≤ s) :
    (uniqueMinimumFailures S exponent q).card * q ≤
      Fintype.card (I → Fin q) * (Fintype.card I * s) := by
  classical
  let bad := tiedWeights S (q := q) exponent
  have hcover : uniqueMinimumFailures S exponent q ⊆ Finset.univ.biUnion bad := by
    intro w hw
    have hnot := (Finset.mem_filter.mp hw).2
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image (weightedExponentScore exponent w) hne
    have hother : ∃ y, IsWeightMinimum S exponent w y ∧ y ≠ x := by
      by_contra! h
      exact hnot ⟨x, ⟨hx, hmin⟩, h⟩
    obtain ⟨y, hy, hyx⟩ := hother
    obtain ⟨i, hi⟩ : ∃ i, exponent y i ≠ exponent x i := by
      by_contra! h
      exact hyx (hinj hy.1 hx (funext h))
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact ⟨y, x, hlt, hy, hx, hmin⟩
    · exact ⟨x, y, hgt, ⟨hx, hmin⟩, hy⟩
  calc
    _ ≤ (∑ i, (bad i).card) * q :=
      Nat.mul_le_mul_right q ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ i, (bad i).card * q := Finset.sum_mul ..
    _ ≤ ∑ _i : I, Fintype.card (I → Fin q) * s :=
      Finset.sum_le_sum fun i _ => coordinate_tie_count S exponent q s hbound i
    _ = _ := by simp [mul_left_comm]

end Counting

/-- Scores are integers, so any strict score gap is at least one. -/
theorem perturbation_separates (s : ℤ) (f g a b : ℤ)
    (hs : 0 ≤ s) (hfg : f < g) (ha : 0 ≤ a ∧ a ≤ s) (hb : 0 ≤ b ∧ b ≤ s) :
    (s+1)*f+a < (s+1)*g+b ∧ (s+1)*f-a < (s+1)*g-b := by
  have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ g-f by omega) (show 0 ≤ s+1 by omega)
  have hgap : s+1 ≤ (s+1)*g-(s+1)*f := by nlinarith only [hmul]
  omega

end MMN.RandomizedQuartic
