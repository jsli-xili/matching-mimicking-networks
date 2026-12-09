/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TabulatedDeterminant
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Rank profiles by bordered minors

Extend a nonsingular minor by one row and one column at a time. If no
extension is nonsingular, its Schur complement vanishes on the entire
matrix.
-/

namespace MMN.RandomizedQuartic
open Matrix

variable {A B R : Type*}

/-- A common enumeration of an index set with one extra index. -/
def borderEquiv (r : ℕ) : Fin r ⊕ Unit ≃ Fin (r+1) :=
  (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

/-- The selected row and column labels, in pivot order. -/
structure RankProfile (A B : Type*) where
  size : ℕ
  rows : Fin size → A
  cols : Fin size → B

namespace RankProfile

def empty : RankProfile A B := ⟨0, Fin.elim0, Fin.elim0⟩

def extend (P : RankProfile A B) (a : A) (b : B) : RankProfile A B :=
  ⟨P.size+1, Sum.elim P.rows (fun _ => a) ∘ (borderEquiv P.size).symm,
    Sum.elim P.cols (fun _ => b) ∘ (borderEquiv P.size).symm⟩

def minor (P : RankProfile A B) (M : Matrix A B R) : Matrix (Fin P.size) (Fin P.size) R :=
  M.submatrix P.rows P.cols

theorem minor_map {S : Type*} [CommRing R] [CommRing S] (P : RankProfile A B)
    (M : Matrix A B R) (f : R →+* S) :
    P.minor (M.map f) = (P.minor M).map f := rfl

section Search
variable [CommRing R] [DecidableEq R]

def nonzero (M : Matrix A B R) (P : RankProfile A B) : Bool :=
  decide (tabulatedDet (P.minor M) ≠ 0)

@[simp] theorem nonzero_eq_true (M : Matrix A B R) (P : RankProfile A B) :
    P.nonzero M = true ↔ (P.minor M).det ≠ 0 := by
  simp [nonzero, tabulatedDet_eq_det]

/-- Search only the one-row, one-column extensions of the current minor. -/
def next (M : Matrix A B R) (as : List A) (bs : List B) (P : RankProfile A B) : Option (A × B) :=
  (as.flatMap fun a => bs.map fun b => (a,b)).find?
    (fun z => (P.extend z.1 z.2).nonzero M)

theorem next_some (M : Matrix A B R) (as : List A) (bs : List B) (P : RankProfile A B)
    {z : A × B} (h : P.next M as bs = some z) :
    ((P.extend z.1 z.2).minor M).det ≠ 0 := by
  unfold next at h
  exact (nonzero_eq_true _ _).mp
    (List.find?_some (p := fun q : A × B => (P.extend q.1 q.2).nonzero M) h)

theorem next_none (M : Matrix A B R) (as : List A) (bs : List B) (P : RankProfile A B)
    (h : P.next M as bs = none) (a : A) (b : B) (ha : a ∈ as) (hb : b ∈ bs) :
    ((P.extend a b).minor M).det = 0 := by
  have hm : (a,b) ∈ as.flatMap (fun x => bs.map fun y => (x,y)) := by
    simp [ha,hb]
  have hz := (List.find?_eq_none.mp h) (a,b) hm
  by_contra hn
  have ht := (nonzero_eq_true M (P.extend a b)).mpr hn
  simp_all

/-- Exhaustion of the fuel is checked, even on an erroneous random tape. -/
def search (M : Matrix A B R) (as : List A) (bs : List B) :
    ℕ → RankProfile A B → Option (RankProfile A B)
  | 0, P => if (P.next M as bs).isNone then some P else none
  | fuel+1, P => match P.next M as bs with
    | none => some P
    | some (a,b) => search M as bs fuel (P.extend a b)

theorem search_spec (M : Matrix A B R) (as : List A) (bs : List B) (fuel : ℕ)
    (P Q : RankProfile A B) (hP : (P.minor M).det ≠ 0)
    (h : search M as bs fuel P = some Q) :
    (Q.minor M).det ≠ 0 ∧ Q.next M as bs = none := by
  induction fuel generalizing P with
  | zero =>
    cases hn : P.next M as bs with
    | none =>
      have he : P = Q := by simpa [search,hn] using h
      subst Q
      exact ⟨hP,hn⟩
    | some z => simp [search,hn] at h
  | succ fuel ih =>
    cases hn : P.next M as bs with
    | none =>
      have he : P = Q := by simpa [search,hn] using h
      subst Q
      exact ⟨hP,hn⟩
    | some z =>
      rcases z with ⟨a,b⟩
      exact ih (P.extend a b) (next_some M as bs P hn)
        (by simpa [search,hn] using h)

/-- If every nonsingular minor has size at most `cap`, the checked search
cannot exhaust its fuel before reaching a maximal minor. -/
theorem search_exists (M : Matrix A B R) (as : List A) (bs : List B)
    (cap fuel : ℕ) (P : RankProfile A B) (hP : (P.minor M).det ≠ 0)
    (hcap : ∀ Q : RankProfile A B, (Q.minor M).det ≠ 0 → Q.size ≤ cap)
    (hfuel : cap ≤ P.size+fuel) : ∃ Q, search M as bs fuel P = some Q := by
  induction fuel generalizing P with
  | zero =>
    cases hn : P.next M as bs with
    | none => exact ⟨P,by simp [search,hn]⟩
    | some z =>
      have hc := hcap (P.extend z.1 z.2) (next_some M as bs P hn)
      change P.size+1 ≤ cap at hc
      omega
  | succ fuel ih =>
    cases hn : P.next M as bs with
    | none => exact ⟨P,by simp [search,hn]⟩
    | some z =>
      rcases z with ⟨a,b⟩
      have hf : cap ≤ (P.extend a b).size+fuel := by
        change cap ≤ P.size+1+fuel
        omega
      obtain ⟨Q,hQ⟩ := ih (P.extend a b) (next_some M as bs P hn) hf
      exact ⟨Q,by simpa [search,hn] using hQ⟩

/-- The scan counts each predicate evaluation, including the last successful one. -/
def findWithCount {X : Type*} (test : X → Bool) : List X → Option X × ℕ
  | [] => (none,0)
  | x::xs => if test x then (some x,1) else
      let a := findWithCount test xs
      (a.1,a.2+1)

@[simp] theorem findWithCount_result {X : Type*} (test : X → Bool) (xs : List X) :
    (findWithCount test xs).1 = xs.find? test := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [findWithCount,List.find?,h,ih]

end Search

section Factor
variable {F : Type*} [Field F]

/-- A maximal nonsingular minor factors the matrix through its selected columns. -/
theorem factor_of_maximal (M : Matrix A B F) (P : RankProfile A B)
    (hn : (P.minor M).det ≠ 0)
    (hm : ∀ a b, ((P.extend a b).minor M).det = 0) :
    M = (M.submatrix id P.cols) * (P.minor M)⁻¹ * (M.submatrix P.rows id) := by
  classical
  let J := P.minor M
  let C := M.submatrix P.rows id
  let L := M.submatrix id P.cols
  letI := J.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hn)
  change M = L * J⁻¹ * C
  ext a b
  let U : Matrix (Fin P.size) Unit F := fun i _ => M (P.rows i) b
  let V : Matrix Unit (Fin P.size) F := fun _ j => M a (P.cols j)
  let W : Matrix Unit Unit F := fun _ _ => M a b
  have he : ((P.extend a b).minor M).submatrix (borderEquiv P.size) (borderEquiv P.size) =
      Matrix.fromBlocks J U V W := by
    ext (i|i) (j|j) <;> simp [minor,extend,J,U,V,W,Matrix.fromBlocks]
  have hz : (Matrix.fromBlocks J U V W).det = 0 := by
    rw [← he]
    exact (Matrix.det_submatrix_equiv_self (borderEquiv P.size)
      (show Matrix (Fin (P.size+1)) (Fin (P.size+1)) F from (P.extend a b).minor M)).trans (hm a b)
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,
    Matrix.det_eq_elem_of_subsingleton _ ()] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left hn
  have hv : (W - V * J⁻¹ * U) () () = M a b - (L * J⁻¹ * C) a b := by
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rfl
  rw [hv,sub_eq_zero] at hz'
  exact hz'
end Factor

section Rank
variable {F : Type*} [Field F] [Fintype A] [Fintype B]

/-- A nonsingular minor with no nonsingular one-step extension has the full
rank. The proof factors the entire matrix through the selected square block. -/
theorem maximal_rank (M : Matrix A B F) (P : RankProfile A B)
    (hn : (P.minor M).det ≠ 0)
    (hm : ∀ a b, ((P.extend a b).minor M).det = 0) : M.rank = P.size := by
  classical
  let J := P.minor M
  let C := M.submatrix P.rows id
  let L := M.submatrix id P.cols
  have hfactor : M = L * J⁻¹ * C := factor_of_maximal M P hn hm
  apply le_antisymm
  · rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width L))
  · have h := Matrix.rank_submatrix_le M P.rows P.cols
    change (P.minor M).rank ≤ M.rank at h
    rw [Matrix.rank_of_det_ne_zero hn] at h
    simpa using h

end Rank
end RankProfile
end MMN.RandomizedQuartic
