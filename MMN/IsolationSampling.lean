/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ProfileWeightRecovery

/-! # Binary sampling for isolation

Unused coordinates in the square of vertex labels carry zero exponents.
Thus the isolation estimate applies directly to the independent blocks of
an actual bit tape, without enumerating the support in the algorithm.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {k n : ℕ}

/-- The bijection between independent bit blocks and a dyadic weight box. -/
def weightIndices (m width : ℕ) : Seed (m*width) ≃ (Fin m → Fin (2^width)) :=
  (roundSeeds m width).trans (Equiv.arrowCongr (Equiv.refl _) (seedIndex width))

def drawIsolationWeights (k n width : ℕ) (tape : Seed ((k+n)*(k+n)*width)) :
    EdgeLabel k n → ℕ := fun e => (weightIndices _ width tape (edgeLabelIndex k n e)).val+1

theorem drawIsolationWeights_pos (k n width : ℕ) (tape : Seed ((k+n)*(k+n)*width))
    (e : EdgeLabel k n) : 0 < drawIsolationWeights k n width tape e := by
  unfold drawIsolationWeights
  omega

theorem drawIsolationWeights_le (k n width : ℕ) (tape : Seed ((k+n)*(k+n)*width))
    (e : EdgeLabel k n) : drawIsolationWeights k n width tape e ≤ 2^width := by
  unfold drawIsolationWeights
  exact Nat.succ_le_of_lt (Fin.isLt _)

def IsolatedSupport (Q : MvPolynomial (EdgeLabel k n) ℤ) (w : EdgeLabel k n → ℕ) : Prop :=
  ∃ a ∈ Q.support, ∀ b ∈ Q.support, b ≠ a → monomialWeight w a < monomialWeight w b

noncomputable def isolationFailureDraws (Q : MvPolynomial (EdgeLabel k n) ℤ) (width : ℕ) :
    Finset (Seed ((k+n)*(k+n)*width)) := by
  classical
  exact Finset.univ.filter fun tape => ¬ IsolatedSupport Q (drawIsolationWeights k n width tape)

private noncomputable def paddedExponent {E A : Type*} [Fintype E] {m : ℕ}
    (e : E ↪ Fin m) (a : A → E → ℕ) (x : A) (i : Fin m) : ℕ := by
  classical
  exact ∑ j : E, if e j = i then a x j else 0

private theorem paddedExponent_at {E A : Type*} [Fintype E] {m : ℕ}
    (e : E ↪ Fin m) (a : A → E → ℕ) (x : A) (j : E) :
    paddedExponent e a x (e j) = a x j := by
  classical
  simp [paddedExponent,e.injective.eq_iff]

private theorem paddedExponent_le {E A : Type*} [Fintype E] {m : ℕ}
    (e : E ↪ Fin m) (a : A → E → ℕ) (x : A) (i : Fin m) (s : ℕ)
    (h : ∀ j, a x j ≤ s) : paddedExponent e a x i ≤ s := by
  classical
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [paddedExponent_at]
    exact h j
  · have hn : ∀ j, e j ≠ i := fun j hj => hi ⟨j,hj⟩
    simp [paddedExponent,hn]

private theorem paddedExponent_score {E A : Type*} [Fintype E] {m q : ℕ}
    (e : E ↪ Fin m) (a : A → E → ℕ) (w : Fin m → Fin q) (x : A) :
    weightedExponentScore (paddedExponent e a) w x = weightedExponentScore a (w ∘ e) x := by
  classical
  unfold weightedExponentScore paddedExponent
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (e j)]
  · simp [Function.comp_def]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The square-coordinate bound is sufficient even when only a subset of
its coordinates occurs in the certificate. -/
theorem isolationFailureDraws_bound (Q : MvPolynomial (EdgeLabel k n) ℤ) (width s : ℕ)
    (hQ : Q ≠ 0) (hs : ∀ a ∈ Q.support, ∀ e, a e ≤ s) :
    (isolationFailureDraws Q width).card * 2^width ≤
      Fintype.card (Seed ((k+n)*(k+n)*width)) * (((k+n)*(k+n))*s) := by
  classical
  let E := edgeLabelIndex k n
  let a := fun (x : EdgeLabel k n →₀ ℕ) e => x e
  let A := paddedExponent E a
  let u := weightIndices ((k+n)*(k+n)) width
  let bad := uniqueMinimumFailures Q.support A (2^width)
  have hinj : Set.InjOn A Q.support := by
    intro x _ y _ h
    apply Finsupp.ext
    intro j
    have he := congrFun h (E j)
    simpa [A,a,paddedExponent_at] using he
  have hb : ∀ x ∈ Q.support, ∀ i, A x i ≤ s :=
    fun x hx i => paddedExponent_le E a x i s (hs x hx)
  have hcount := generalized_isolation_bad_count Q.support A (2^width) s
    (MvPolynomial.support_nonempty.mpr hQ) hinj hb
  have hsub : isolationFailureDraws Q width ⊆ bad.map u.symm.toEmbedding := by
    intro tape ht
    apply Finset.mem_map.mpr
    refine ⟨u tape,?_,u.symm_apply_apply tape⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    obtain ⟨x,hx,hunique⟩ := h
    have hscore (z : EdgeLabel k n →₀ ℕ) :
        weightedExponentScore A (u tape) z =
          (monomialWeight (drawIsolationWeights k n width tape) z : ℤ) := by
      rw [paddedExponent_score]
      exact weightedExponentScore_monomial _ _
    apply (Finset.mem_filter.mp ht).2
    refine ⟨x,hx.1,fun y hy hne => ?_⟩
    have hle := hx.2 y hy
    rw [hscore,hscore] at hle
    have hle' : monomialWeight (drawIsolationWeights k n width tape) x ≤
        monomialWeight (drawIsolationWeights k n width tape) y := by exact_mod_cast hle
    apply lt_of_le_of_ne hle'
    intro he
    apply hne
    apply hunique
    refine ⟨hy,fun z hz => ?_⟩
    rw [hscore,hscore,← he]
    exact_mod_cast (show monomialWeight (drawIsolationWeights k n width tape) x ≤
      monomialWeight (drawIsolationWeights k n width tape) z from by
        have hh := hx.2 z hz
        rw [hscore,hscore] at hh
        exact_mod_cast hh)
  have hc : (isolationFailureDraws Q width).card ≤ bad.card := by
    simpa using Finset.card_le_card hsub
  have hcard := Fintype.card_congr u
  exact (Nat.mul_le_mul_right _ hc).trans (by
    simpa [bad,← hcard] using hcount)

/-- The positive multiplier values lie in the same integer box. -/
theorem drawEdges_abs_le (k n width : ℕ) (tape : Seed ((k+n)*(k+n)*width))
    (e : EdgeLabel k n) : (drawEdges k n width tape e).natAbs ≤ 2^width := by
  let i := seedIndex width (roundSeeds ((k+n)*(k+n)) width tape (edgeLabelIndex k n e))
  change (((i.val : ℤ)+1).natAbs) ≤ 2^width
  have hle : i.val+1 ≤ 2^width := Nat.succ_le_of_lt i.isLt
  calc
    ((i.val : ℤ)+1).natAbs ≤ (i.val : ℤ).natAbs + (1 : ℤ).natAbs :=
      Int.natAbs_add_le _ _
    _ = i.val + 1 := by simp
    _ ≤ 2^width := hle

end MMN.RandomizedQuartic
