/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticProbability
import MMN.RandomizedQuarticPolynomial
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sampling integer boxes from bits

An independent block of bits gives each positive integer in a dyadic box
once. This transfer makes the polynomial zero bound a bound on complete
bit tapes.
-/

namespace MMN.RandomizedQuartic

open Finset Fintype
open scoped BigOperators

/-- Interpret the bits of a block in binary. -/
def seedIndex (width : ℕ) : Seed width ≃ Fin (2^width) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

private def positiveInt (width : ℕ) : Fin (2^width) ↪ ℤ where
  toFun i := (i.val : ℤ) + 1
  inj' i j h := Fin.ext (by exact_mod_cast add_right_cancel h)

/-- The positive integers from one to the cardinality of a block. -/
def dyadicBox (width : ℕ) : Finset ℤ := Finset.univ.map (positiveInt width)

@[simp] theorem dyadicBox_card (width : ℕ) : (dyadicBox width).card = 2^width := by
  simp [dyadicBox]

/-- Draw one coordinate from each disjoint block of the tape. -/
def drawDyadic (n width : ℕ) (tape : Seed (n*width)) (i : Fin n) : ℤ :=
  positiveInt width (seedIndex width (roundSeeds n width tape i))

private theorem drawDyadic_injective (n width : ℕ) : Function.Injective (drawDyadic n width) := by
  intro a b h
  apply (roundSeeds n width).injective
  funext i
  exact (seedIndex width).injective ((positiveInt width).injective (congrFun h i))

theorem drawDyadic_mem (n width : ℕ) (tape : Seed (n*width)) (i : Fin n) :
    drawDyadic n width tape i ∈ dyadicBox width :=
  Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩

/-- The probability of a zero evaluation in a dyadic box, expressed as an
integer inequality on the underlying tapes. -/
theorem dyadic_polynomial_bad_count {n width : ℕ} (p : MvPolynomial (Fin n) ℤ) (hp : p ≠ 0) :
    (Finset.univ.filter (fun tape : Seed (n*width) =>
      MvPolynomial.eval (drawDyadic n width tape) p = 0)).card * 2^width ≤
      p.totalDegree * Fintype.card (Seed (n*width)) := by
  classical
  let S := dyadicBox width
  let Z := (piFinset (fun _ : Fin n => S)).filter (fun x => MvPolynomial.eval x p = 0)
  let bad := Finset.univ.filter (fun tape : Seed (n*width) =>
    MvPolynomial.eval (drawDyadic n width tape) p = 0)
  have hcard : bad.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (drawDyadic n width) _ (drawDyadic_injective n width).injOn
    intro tape ht
    exact Finset.mem_filter.mpr ⟨mem_piFinset.mpr (drawDyadic_mem n width tape),
      (Finset.mem_filter.mp ht).2⟩
  have hp0 : 0 < (S.card : ℚ≥0) := by simp [S]
  have hn : 0 < (S.card : ℚ≥0)^n := pow_pos hp0 _
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hp S
  have hcount : Z.card * S.card ≤ p.totalDegree * S.card^n := by
    exact_mod_cast (div_le_div_iff₀ hn hp0).mp hSZ
  have htape : S.card^n = Fintype.card (Seed (n*width)) := by
    simp [S, Seed, pow_mul, Nat.mul_comm n width]
  rw [← dyadicBox_card width, ← htape]
  exact (Nat.mul_le_mul_right _ hcard).trans hcount

end MMN.RandomizedQuartic
