/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! # Integer block valuations

A power-of-two evaluation recovers a weighted degree from the
2-adic valuation, including for signed coefficients.
-/

namespace MMN.RandomizedQuartic

/-- Read the weight block from an exact integer evaluation. Zero
evaluation and a zero-width block are detected failures. -/
def decodeWeight (j : ℕ) (value : ℤ) : Option ℕ :=
  if j = 0 ∨ value = 0 then none else some (padicValInt 2 value / j)

@[simp] theorem decodeWeight_zero (j : ℕ) : decodeWeight j 0 = none := by
  simp [decodeWeight]

/-- A nondivisible leading coefficient remains nondivisible after adding a
multiple of the block base. This also detects impossible zero evaluations. -/
theorem block_nondivisible (j : ℕ) (a b : ℤ) (ha : ¬ (2:ℤ)^j ∣ a) :
    ¬ (2:ℤ)^j ∣ a+(2:ℤ)^j*b := by
  intro h
  have hb : (2:ℤ)^j ∣ (2:ℤ)^j*b := ⟨b,rfl⟩
  have hd := dvd_sub h hb
  apply ha
  convert hd using 1 <;> ring

/-- The valuation lies in precisely the block indexed by the lowest weight. -/
theorem block_valuation_bounds (j m : ℕ) (a b : ℤ) (ha : ¬ (2:ℤ)^j ∣ a) :
    j*m ≤ padicValInt 2 ((2:ℤ)^(j*m)*(a+(2:ℤ)^j*b)) ∧
      padicValInt 2 ((2:ℤ)^(j*m)*(a+(2:ℤ)^j*b)) < j*(m+1) := by
  let c := a+(2:ℤ)^j*b
  have hn : ¬ (2:ℤ)^j ∣ c := block_nondivisible j a b ha
  have hc : c ≠ 0 := by
    intro hz
    apply hn
    rw [hz]
    exact dvd_zero _
  have hv : padicValInt 2 c < j := by
    by_contra! h
    exact hn ((padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) j c).mpr (Or.inr h))
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : (2:ℤ)^(j*m) ≠ 0 := pow_ne_zero _ (by decide)
  have hpow : padicValInt 2 ((2:ℤ)^(j*m)) = j*m := by
    have hcast : ((2 ^ (j*m) : ℕ) : ℤ) = (2:ℤ)^(j*m) := by simp
    rw [← hcast, padicValInt.of_nat, padicValNat.prime_pow]
  change j*m ≤ padicValInt 2 ((2:ℤ)^(j*m)*c) ∧
      padicValInt 2 ((2:ℤ)^(j*m)*c) < j*(m+1)
  rw [padicValInt.mul hp hc,hpow,Nat.mul_add,Nat.mul_one]
  omega

end MMN.RandomizedQuartic
