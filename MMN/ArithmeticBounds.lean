/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterminantWeightQuery

/-! # Bounds for numerical determinant evaluation

Bounds are on the intermediate entries of the tabulated recurrence, not
only on the final determinant. The valuation block widths are controlled
by the dimensions and the multiplier bit width.
-/
namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators Matrix

private theorem nat_le_binary (n : ℕ) : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self

/-- A norm on the dual integers controls both coordinates simultaneously. -/
def dualNorm (z : IntegerDual) : ℕ := z.fst.natAbs+z.snd.natAbs

private theorem dualNorm_add (x y : IntegerDual) : dualNorm (x+y) ≤ dualNorm x+dualNorm y := by
  unfold dualNorm
  rw [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add]
  have h₁ := Int.natAbs_add_le x.fst y.fst
  have h₂ := Int.natAbs_add_le x.snd y.snd
  omega

private theorem dualNorm_neg (x : IntegerDual) : dualNorm (-x) = dualNorm x := by
  simp [dualNorm,TrivSqZeroExt.fst_neg,TrivSqZeroExt.snd_neg]

private theorem dualNorm_mul (x y : IntegerDual) : dualNorm (x*y) ≤ dualNorm x*dualNorm y := by
  unfold dualNorm
  rw [TrivSqZeroExt.fst_mul,DualNumber.snd_mul]
  have h := Int.natAbs_add_le (x.fst*y.snd) (x.snd*y.fst)
  simp only [Int.natAbs_mul] at h ⊢
  nlinarith [Nat.zero_le (x.snd.natAbs*y.snd.natAbs)]

private theorem dualNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → IntegerDual) :
    dualNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (dualNorm_add _ _).trans (Nat.add_le_add_left ih _)

private theorem dualNorm_tail {n : ℕ} (f : Fin n → IntegerDual) (B : ℕ)
    (h : ∀ i, dualNorm (f i) ≤ B) (i : Fin n) :
    dualNorm (∑ j ∈ Finset.Ioi i, f j) ≤ n*B := by
  calc
    _ ≤ ∑ j ∈ Finset.Ioi i, dualNorm (f j) := dualNorm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ioi i, B := Finset.sum_le_sum fun j _ => h j
    _ = (Finset.Ioi i).card*B := by simp [Nat.mul_comm]
    _ ≤ n*B := Nat.mul_le_mul_right B (by simpa using Finset.card_le_univ (Finset.Ioi i))

/-- The two coordinates of every intermediate dual matrix remain bounded. -/
def dualEntriesBound {n : ℕ} (A : Matrix (Fin n) (Fin n) IntegerDual) (B : ℕ) : Prop :=
  ∀ i j, dualNorm (A i j) ≤ B

theorem dualBirdStep_bound {n : ℕ} (A F : Matrix (Fin n) (Fin n) IntegerDual) (B C : ℕ)
    (hA : dualEntriesBound A B) (hF : dualEntriesBound F C) :
    dualEntriesBound (BirdDet.Spec.stepEntry A F) (2*n*C*B) := by
  intro i j
  have h₁ := dualNorm_tail (fun k => F k k) C (fun k => hF k k) i
  have h₂ := dualNorm_tail (fun k => F i k*A k j) (C*B)
    (fun k => (dualNorm_mul _ _).trans (Nat.mul_le_mul (hF i k) (hA k j))) i
  rw [BirdDet.Spec.stepEntry_eq,Matrix.of_apply]
  calc
    _ ≤ dualNorm (-(∑ k ∈ Finset.Ioi i, F k k)*A i j) +
        dualNorm (∑ k ∈ Finset.Ioi i, F i k*A k j) := dualNorm_add _ _
    _ ≤ n*C*B + n*(C*B) := by
      apply Nat.add_le_add _ h₂
      exact (dualNorm_mul _ _).trans (Nat.mul_le_mul (by rwa [dualNorm_neg]) (hA i j))
    _ = _ := by ring

theorem dualBirdTable_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) IntegerDual) (B t : ℕ)
    (hA : dualEntriesBound A B) :
    dualEntriesBound (readMatrix (birdTable A t)) (B*(2*n*B)^t) := by
  rw [readMatrix_birdTable]
  induction t with
  | zero => simpa using hA
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h := dualBirdStep_bound A ((BirdDet.Spec.stepEntry A)^[t] A) B _ hA ih
    convert h using 1 <;> rw [pow_succ] <;> ring

/-- A convenient exponent bound for both integer and dual Bird iterations. -/
def birdEntryBits (n b t : ℕ) : ℕ := b+(1+n+b)*t

theorem birdMagnitude_binary (n b t : ℕ) :
    2^b*(2*n*2^b)^t ≤ 2^birdEntryBits n b t := by
  have h : 2*n*2^b ≤ 2^(1+n+b) := by
    rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (nat_le_binary n))
  unfold birdEntryBits
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h t)

theorem dualBirdTable_binary {n : ℕ} (A : Matrix (Fin n) (Fin n) IntegerDual) (b t : ℕ)
    (hA : dualEntriesBound A (2^b)) :
    dualEntriesBound (readMatrix (birdTable A t)) (2^birdEntryBits n b t) :=
  fun i j => (dualBirdTable_bound A _ t hA i j).trans (birdMagnitude_binary n b t)

section CountedOperands

variable {R : Type*} [CommRing R]

end CountedOperands

end MMN.RandomizedQuartic
