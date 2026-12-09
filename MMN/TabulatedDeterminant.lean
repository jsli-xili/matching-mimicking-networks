/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-! # Tabulated division-free determinants

Each iterate of Bird's recurrence is materialized before the next iterate
is formed. The correctness proof uses the matrix version in Mathlib.
-/
namespace MMN.RandomizedQuartic

open Matrix
open scoped BigOperators Matrix

section
variable {R : Type*} {n : ℕ}

abbrev MatrixTable (R : Type*) (n : ℕ) := List.Vector (List.Vector R n) n

def tabulateMatrix (A : Matrix (Fin n) (Fin n) R) : MatrixTable R n :=
  List.Vector.ofFn fun i => List.Vector.ofFn fun j => A i j

def readMatrix (T : MatrixTable R n) : Matrix (Fin n) (Fin n) R :=
  fun i j => (T.get i).get j

@[simp] theorem readMatrix_tabulate (A : Matrix (Fin n) (Fin n) R) :
    readMatrix (tabulateMatrix A) = A := by
  ext i j
  simp [readMatrix, tabulateMatrix, List.Vector.get_ofFn]

variable [CommRing R]

/-- The previous table is computed once and reused for every entry. -/
def birdTable (A : Matrix (Fin n) (Fin n) R) : ℕ → MatrixTable R n
  | 0 => tabulateMatrix A
  | t+1 =>
    let T := birdTable A t
    tabulateMatrix (BirdDet.Spec.stepEntry A (readMatrix T))

theorem readMatrix_birdTable (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    readMatrix (birdTable A t) = (BirdDet.Spec.stepEntry A)^[t] A := by
  induction t with
  | zero => simp [birdTable]
  | succ t ih =>
    rw [birdTable, readMatrix_tabulate, ih, Function.iterate_succ_apply']

def tabulatedDet : {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | k+1, A =>
    let T := tabulateMatrix A
    (-1 : R)^k * readMatrix (birdTable (readMatrix T) k) 0 0

private theorem birdSumFrom_eq (f : ℕ → R) (lo : ℕ) :
    BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih =>
    rw [BirdDet.sumFrom_step n lo f hlo, ih, ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo => rw [BirdDet.sumFrom_stop n lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

private theorem birdSumFrom_tail (i : Fin n) (f : ℕ → R) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  rw [birdSumFrom_eq]
  calc
    _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by congr; ext; aesop
    _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, if i.val < k then f k else 0 := by rw [← Fin.sum_univ_eq_sum_range]
    _ = _ := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

private theorem birdIterate_array (A : Array R) (hA : A.size = n * n) (t : ℕ) (i j : Fin n) :
    ((BirdDet.stepEntry n A)^[t] (BirdDet.get n A)) i.val j.val =
      (BirdDet.Spec.stepEntry (Matrix.ofArray A hA))^[t] (Matrix.ofArray A hA) i j := by
  rw [Matrix.ofArray_eq_of_getD]
  induction t generalizing i j with
  | zero => simp [BirdDet.get_eq]
  | succ t ih =>
    simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
      birdSumFrom_tail, Matrix.of_apply, BirdDet.get_eq, ih]

/-- Tabulation changes the evaluation order while preserving the determinant. -/
theorem tabulatedDet_eq_det (A : Matrix (Fin n) (Fin n) R) :
    tabulatedDet A = A.det := by
  let entries := Array.ofFn fun k : Fin (n * n) => A k.divNat k.modNat
  have size_eq : entries.size = n * n := Array.size_ofFn
  have matrix_eq : Matrix.ofArray entries size_eq = A := Matrix.ofArray_ofFn A
  have det_eq := BirdDet.det_eq_birdDet entries size_eq
  rw [matrix_eq] at det_eq
  rw [det_eq]
  cases n with
  | zero => simp [tabulatedDet, BirdDet.birdDet_zero]
  | succ k =>
    rw [tabulatedDet, readMatrix_tabulate, readMatrix_birdTable, BirdDet.birdDet_succ]
    have h := birdIterate_array entries size_eq k (0 : Fin (k + 1)) (0 : Fin (k + 1))
    rw [matrix_eq] at h
    exact congrArg (fun a : R => (-1 : R)^k * a) h.symm

end

section Size
variable {n : ℕ}

/-- Uniform absolute-value bound on an integer matrix. -/
def entriesBound (A : Matrix (Fin n) (Fin n) ℤ) (B : ℕ) : Prop :=
  ∀ i j, (A i j).natAbs ≤ B

end Size

section Counts
variable {R : Type*} [CommRing R] {n : ℕ}

/-- A tail sum with one recorded addition per visited index. -/
def sumFromCount (n lo : ℕ) (f : ℕ → R) : R × ℕ :=
  if h : lo < n then
    let q := sumFromCount n (lo+1) f
    (f lo + q.1,1+q.2)
  else (0,0)
termination_by n-lo
decreasing_by omega

@[simp] theorem sumFromCount_result (n lo : ℕ) (f : ℕ → R) :
    (sumFromCount n lo f).1 = BirdDet.sumFrom n lo f := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih =>
    rw [sumFromCount,BirdDet.sumFrom_step n lo f hlo]
    simp only [hlo,dif_pos,if_pos]
    exact congrArg (fun z : R => f lo+z) ih
  | stop lo hlo =>
    rw [sumFromCount,BirdDet.sumFrom_stop n lo f hlo]
    simp [show ¬ lo < n by omega]

/-- Count ring operations in a single entry of the Bird recurrence.
The two tail sums use explicit bounded loops. -/
def birdEntryCount (A F : Matrix (Fin n) (Fin n) R) (i j : Fin n) : R × ℕ :=
  let u := sumFromCount n (i.val+1) (fun k => if h : k < n then F ⟨k,h⟩ ⟨k,h⟩ else 0)
  let v := sumFromCount n (i.val+1) (fun k => if h : k < n then F i ⟨k,h⟩ * A ⟨k,h⟩ j else 0)
  (-u.1*A i j+v.1,u.2+2*v.2+3)

@[simp] theorem birdEntryCount_result (A F : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (birdEntryCount A F i j).1 = BirdDet.Spec.stepEntry A F i j := by
  simp only [birdEntryCount,sumFromCount_result,birdSumFrom_tail,BirdDet.Spec.stepEntry_eq,
    Matrix.of_apply]
  simp

/-- Materialize the counted entries before separating their values and counts. -/
def birdStepCount (A F : Matrix (Fin n) (Fin n) R) : MatrixTable R n × ℕ :=
  let T := tabulateMatrix (Matrix.of fun i j => birdEntryCount A F i j)
  (tabulateMatrix (Matrix.of fun i j => (readMatrix T i j).1),∑ i, ∑ j, (readMatrix T i j).2)

@[simp] theorem birdStepCount_result (A F : Matrix (Fin n) (Fin n) R) :
    (birdStepCount A F).1 = tabulateMatrix (BirdDet.Spec.stepEntry A F) := by
  simp only [birdStepCount, readMatrix_tabulate, Matrix.of_apply, birdEntryCount_result]
  rfl

/-- A counted execution of the materialized recurrence. The count excludes
initial entry evaluation and table access; these are separate costs. -/
def birdTableCount (A : Matrix (Fin n) (Fin n) R) : ℕ → MatrixTable R n × ℕ
  | 0 => (tabulateMatrix A,0)
  | t+1 =>
    let P := birdTableCount A t
    let Q := birdStepCount A (readMatrix P.1)
    (Q.1,P.2+Q.2)

@[simp] theorem birdTableCount_result (A : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    (birdTableCount A t).1 = birdTable A t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [birdTableCount,birdTable,ih]

end Counts

end MMN.RandomizedQuartic
