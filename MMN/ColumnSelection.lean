/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticMarking
import MMN.RankProfile

/-! # Column selection by nonsingular minors

Each layer selects a maximal nonsingular minor of the original columns.
The selected column labels span the whole layer. The numerical search never
forms a recursively nested function of eliminated columns.
-/

namespace MMN.RandomizedQuartic

open Matrix
open scoped BigOperators

variable {P A F : Type*} [LinearOrder P] [DecidableEq A] [Field F] [DecidableEq F]

private def layerMatrix (S : Finset P) (v : P → A → F) : Matrix A (↥S) F :=
  fun a p => v p.val a

def layerColumns (S : Finset P) : List (↥S) := S.attach.sort

/-- Use only bordered minors of the unchanged numerical matrix. -/
def selectColumns (is : List A) (S : Finset P) (v : P → A → F) : Finset P :=
  match RankProfile.search (layerMatrix S v) is (layerColumns S) is.length RankProfile.empty with
  | none => ∅
  | some Q => Finset.univ.image (fun i : Fin Q.size => (Q.cols i).val)

/-- The factorization through a maximal minor proves the picker property;
no inverse is computed by the executable search. -/
theorem selectColumns_picker [Fintype A] (is : List A)
    (hmem : ∀ i : A, i ∈ is) (hlen : is.length = Fintype.card A)
    (v : P → A → F) :
    PickerSpec (F := F) v (Fintype.card A) (fun S => selectColumns is S v) := by
  classical
  intro S
  let M := layerMatrix S v
  let bs := layerColumns S
  have hbs (p : ↥S) : p ∈ bs := by simp [bs,layerColumns]
  have hcap (Q : RankProfile A (↥S)) (hq : (Q.minor M).det ≠ 0) :
      Q.size ≤ Fintype.card A := by
    have h := Matrix.rank_submatrix_le M Q.rows Q.cols
    change (Q.minor M).rank ≤ M.rank at h
    rw [Matrix.rank_of_det_ne_zero hq] at h
    exact (by simpa using h : Q.size ≤ M.rank).trans (Matrix.rank_le_card_height M)
  have hzero : ((RankProfile.empty (A := A) (B := ↥S)).minor M).det ≠ 0 := by
    simp [RankProfile.empty,RankProfile.minor]
  obtain ⟨Q,hQ⟩ := RankProfile.search_exists M is bs (Fintype.card A) is.length
    RankProfile.empty hzero hcap (by simp [RankProfile.empty,hlen])
  obtain ⟨hn,hm⟩ := RankProfile.search_spec M is bs is.length RankProfile.empty Q hzero hQ
  have hfactor := RankProfile.factor_of_maximal M Q hn
    (fun a b => RankProfile.next_none M is bs Q hm a b (hmem a) (hbs b))
  have hsel : selectColumns is S v = Finset.univ.image (fun i : Fin Q.size => (Q.cols i).val) := by
    unfold selectColumns
    change (match RankProfile.search M is bs is.length RankProfile.empty with
      | none => ∅
      | some T => Finset.univ.image (fun i : Fin T.size => (T.cols i).val)) = _
    rw [hQ]
  dsimp only
  rw [hsel]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (Q.cols i).property
  · calc
      _ ≤ (Finset.univ : Finset (Fin Q.size)).card := Finset.card_image_le
      _ = Q.size := by simp
      _ ≤ Fintype.card A := hcap Q hn
  · intro ℓ p hp hne
    by_contra! hz
    let C := (Q.minor M)⁻¹ * (M.submatrix Q.rows id)
    have he : v p = ∑ i : Fin Q.size, C i ⟨p,hp⟩ • v (Q.cols i).val := by
      funext a
      have h := congrFun (congrFun hfactor a) ⟨p,hp⟩
      rw [Matrix.mul_assoc,Matrix.mul_apply] at h
      simpa [C,M,layerMatrix,Matrix.submatrix_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h
    apply hne
    rw [he,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,hz _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),smul_zero]

/-- Choose the least label left after the prescribed number of marking layers. -/
def selectUnmarked (is : List A) (v : P → A → F) (R : ℕ) (S : Finset P) : Option P :=
  let U := S \ markLayers (fun T => selectColumns is T v) R S
  if h : U.Nonempty then some (U.min' h) else none

/-- The selected column annihilates every functional supported on at most
`R` of the original columns. -/
theorem selectUnmarked_spec [Fintype A] (is : List A)
    (hmem : ∀ i : A, i ∈ is) (hlen : is.length = Fintype.card A)
    (v : P → A → F) (R : ℕ) (S : Finset P)
    (hlarge : R * Fintype.card A < S.card) :
    ∃ p, selectUnmarked is v R S = some p ∧ p ∈ S ∧
      ∀ ℓ : (A → F) →ₗ[F] F,
        (S.filter (fun q => ℓ (v q) ≠ 0)).card ≤ R → ℓ (v p) = 0 := by
  classical
  let pick := fun T => selectColumns is T v
  have hp : PickerSpec (F := F) v (Fintype.card A) pick :=
    selectColumns_picker is hmem hlen v
  let U := S \ markLayers pick R S
  have hu : U.Nonempty := by
    by_contra hn
    have hsub : S ⊆ markLayers pick R S := by
      intro p hpS
      by_contra hpM
      exact hn ⟨p, Finset.mem_sdiff.mpr ⟨hpS, hpM⟩⟩
    exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (markLayers_card hp R S))) hlarge
  let p := U.min' hu
  have hpU : p ∈ U := Finset.min'_mem U hu
  obtain ⟨hpS, hpM⟩ := Finset.mem_sdiff.mp hpU
  refine ⟨p, ?_, hpS, ?_⟩
  · unfold selectUnmarked
    change (if h : U.Nonempty then some (U.min' h) else none) = some p
    rw [dif_pos hu]
  · intro ℓ hℓ
    apply unmarked_evaluation_zero hp ℓ R S p hpS hpM
    convert hℓ using 3

/-- The source marking recurrence invokes its picker twice per layer.
Reusing the result in this counted version gives the same union and
charges both calls. -/
def markLayersWithWork (pick : Finset P → Finset P × ℕ) :
    ℕ → Finset P → Finset P × ℕ
  | 0,_ => (∅,0)
  | R+1,S =>
    let Q := pick S
    let T := markLayersWithWork pick R (S \ Q.1)
    (Q.1 ∪ T.1,2*Q.2+T.2)

@[simp] theorem markLayersWithWork_result (pick : Finset P → Finset P × ℕ)
    (R : ℕ) (S : Finset P) :
    (markLayersWithWork pick R S).1 = markLayers (fun T => (pick T).1) R S := by
  induction R generalizing S with
  | zero => rfl
  | succ R ih => simp [markLayersWithWork,markLayers,ih]

section Integral

/-- Integer determinants suffice for selecting columns of a matrix with a
common nonzero denominator. The order of the pivot tests is unchanged. -/
def selectIntegralColumns (is : List A) (S : Finset P) (v : P → A → ℤ) : Finset P :=
  match RankProfile.search (fun a (p : ↥S) => v p.val a) is (layerColumns S)
      is.length RankProfile.empty with
  | none => ∅
  | some Q => Finset.univ.image (fun i : Fin Q.size => (Q.cols i).val)

private theorem scaledMinor_test {B : Type*} (M : Matrix A B ℤ) (d : ℤ) (hd : d ≠ 0)
    (Q : RankProfile A B) :
    Q.nonzero M = Q.nonzero (fun a b => (M a b : ℚ) / (d : ℚ)) := by
  have hc : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have he : Q.minor (fun a b => (M a b : ℚ) / (d : ℚ)) =
      (d : ℚ)⁻¹ • (Q.minor M).map (Int.castRingHom ℚ) := by
    ext i j
    change (M (Q.rows i) (Q.cols j) : ℚ) / (d : ℚ) =
      (d : ℚ)⁻¹ * (M (Q.rows i) (Q.cols j) : ℚ)
    rw [div_eq_mul_inv, mul_comm]
  have hmap : ((Q.minor M).map (Int.castRingHom ℚ)).det = ((Q.minor M).det : ℚ) :=
    ((Int.castRingHom ℚ).map_det (Q.minor M)).symm
  unfold RankProfile.nonzero
  rw [tabulatedDet_eq_det, tabulatedDet_eq_det, he, Matrix.det_smul, hmap]
  apply decide_eq_decide.mpr
  simp [hc]

private theorem scaledSearch_eq {B : Type*} (M : Matrix A B ℤ) (d : ℤ) (hd : d ≠ 0)
    (is : List A) (js : List B) (fuel : ℕ) (Q : RankProfile A B) :
    RankProfile.search M is js fuel Q =
      RankProfile.search (fun a b => (M a b : ℚ) / (d : ℚ)) is js fuel Q := by
  let M' : Matrix A B ℚ := fun a b => (M a b : ℚ) / (d : ℚ)
  have hnext (T : RankProfile A B) : T.next M is js = T.next M' is js := by
    unfold RankProfile.next
    have htest : (fun z : A × B => (T.extend z.1 z.2).nonzero M) =
        (fun z : A × B => (T.extend z.1 z.2).nonzero M') := by
      funext z
      exact scaledMinor_test M d hd (T.extend z.1 z.2)
    rw [htest]
  change RankProfile.search M is js fuel Q = RankProfile.search M' is js fuel Q
  induction fuel generalizing Q with
  | zero => simp only [RankProfile.search, hnext]
  | succ fuel ih =>
    cases h : Q.next M' is js with
    | none => simp [RankProfile.search, hnext, h]
    | some z => rcases z with ⟨a,b⟩; simp [RankProfile.search, hnext, h, ih]

theorem selectIntegralColumns_eq (is : List A) (S : Finset P) (v : P → A → ℤ)
    (d : ℤ) (hd : d ≠ 0) :
    selectIntegralColumns is S v = selectColumns is S (fun p a => (v p a : ℚ) / (d : ℚ)) := by
  unfold selectIntegralColumns selectColumns layerMatrix
  rw [scaledSearch_eq (fun a (p : ↥S) => v p.val a) d hd]

def selectIntegralUnmarked (is : List A) (v : P → A → ℤ) (R : ℕ) (S : Finset P) : Option P :=
  let U := S \ markLayers (fun T => selectIntegralColumns is T v) R S
  if h : U.Nonempty then some (U.min' h) else none

/-- The integral and rational procedures select the same label. -/
theorem selectIntegralUnmarked_eq (is : List A) (v : P → A → ℤ) (d : ℤ) (hd : d ≠ 0)
    (R : ℕ) (S : Finset P) :
    selectIntegralUnmarked is v R S =
      selectUnmarked is (fun p a => (v p a : ℚ) / (d : ℚ)) R S := by
  unfold selectIntegralUnmarked selectUnmarked
  have h : (fun T => selectIntegralColumns is T v) =
      (fun T => selectColumns is T (fun p a => (v p a : ℚ) / (d : ℚ))) := by
    funext T
    exact selectIntegralColumns_eq is T v d hd
  rw [h]

end Integral

end MMN.RandomizedQuartic
