/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RepairKernel
import MMN.Schur

/-!
# Bordered repair matrices

Defines the bordered Tutte matrices for cloned matched pairs and proves determinant
identities that characterize repair states.
-/

namespace MMN
open Matrix
open scoped BigOperators Matrix

section Border
variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The two added indices of the border are represented by `Bool`. -/
def repairBorder (A : Matrix I I F) (a b : I → F) (d : F) :
    Matrix (I ⊕ Bool) (I ⊕ Bool) F :=
  fun i j => match i, j with
  | .inl i, .inl j => A i j
  | .inl i, .inr false => a i
  | .inl i, .inr true => b i
  | .inr false, .inl j => -a j
  | .inr true, .inl j => -b j
  | .inr false, .inr true => d
  | .inr true, .inr false => -d
  | .inr false, .inr false => 0
  | .inr true, .inr true => 0

/-- The three block equations of the bordered matrix. -/
theorem repairBorder_mulVec_zero_iff (A : Matrix I I F) (a b : I → F) (d : F)
    (v : I → F) (s t : F) :
    repairBorder A a b d *ᵥ (Sum.elim v (fun c => if c then t else s)) = 0 ↔
      A *ᵥ v + s • a + t • b = 0 ∧ dotLinear a v = d*t ∧ dotLinear b v = -d*s := by
  classical
  have hl (i : I) :
      (repairBorder A a b d *ᵥ (Sum.elim v (fun c => if c then t else s))) (.inl i) =
        (A *ᵥ v + s • a + t • b) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, show (Finset.univ : Finset Bool) = {false, true} by decide,
      repairBorder, mul_comm, add_assoc] <;> ring
  have hf :
      (repairBorder A a b d *ᵥ (Sum.elim v (fun c => if c then t else s))) (.inr false) =
        -dotLinear a v + d*t := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, show (Finset.univ : Finset Bool) = {false, true} by decide,
      repairBorder, dotLinear, neg_mul, Finset.sum_neg_distrib, mul_comm] <;> ring
  have ht :
      (repairBorder A a b d *ᵥ (Sum.elim v (fun c => if c then t else s))) (.inr true) =
        -dotLinear b v + (-d)*s := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, show (Finset.univ : Finset Bool) = {false, true} by decide,
      repairBorder, dotLinear, neg_mul, Finset.sum_neg_distrib, mul_comm] <;> ring
  constructor
  · intro h
    refine ⟨funext (fun i => (hl i).symm.trans (congrFun h (.inl i))), ?_, ?_⟩
    · have h' := (hf.symm.trans (congrFun h (.inr false)))
      simp only [Pi.zero_apply] at h'
      linear_combination -h'
    · have h' := (ht.symm.trans (congrFun h (.inr true)))
      simp only [Pi.zero_apply] at h'
      linear_combination -h'
  · rintro ⟨h,hf',ht'⟩
    funext i
    rcases i with i | c
    · exact (hl i).trans (congrFun h i)
    · cases c
      · rw [hf,hf']; simp only [Pi.zero_apply]; ring
      · rw [ht,ht']; simp only [Pi.zero_apply]; ring

/-- Nonvanishing of the bordered determinant is equivalent to the BorderFree predicate. -/
theorem repairBorder_det_ne_zero_iff (A : Matrix I I F) (a b : I → F) (d : F) :
    (repairBorder A a b d).det ≠ 0 ↔
      BorderFree A.mulVecLin a b (dotLinear a) (dotLinear b) d := by
  classical
  constructor
  · intro hd v s t htop hl hm
    let z : I ⊕ Bool → F := Sum.elim v (fun c => if c then t else s)
    have hz : repairBorder A a b d *ᵥ z = 0 :=
      (repairBorder_mulVec_zero_iff A a b d v s t).mpr ⟨htop,hl,hm⟩
    have hzero : z = 0 := by
      by_contra hne
      exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hne,hz⟩)
    exact ⟨funext (fun i => congrFun hzero (.inl i)),
      congrFun hzero (.inr false), congrFun hzero (.inr true)⟩
  · intro h hd
    obtain ⟨z,hne,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let v : I → F := fun i => z (.inl i)
    let s := z (.inr false)
    let t := z (.inr true)
    have heq : Sum.elim v (fun c => if c then t else s) = z := by
      funext i
      rcases i with i | c
      · rfl
      · cases c <;> rfl
    have hsys := (repairBorder_mulVec_zero_iff A a b d v s t).mp (by rw [heq]; exact hz)
    obtain ⟨hv,hs,ht⟩ := h v s t hsys.1 hsys.2.1 hsys.2.2
    apply hne
    rw [← heq]
    funext i
    rcases i with i | c
    · exact congrFun hv i
    · cases c <;> simp [hs,ht]

/-- If some two-column border is nonsingular, a common pair of kernel
    vectors detects nonsingularity of every border in the family. -/
theorem repair_row_kernel_representation {P : Type*}
    (A : Matrix I I F) (a b : P → I → F) (d : P → F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) (hdet : A.det = 0)
    (hodd : ∀ i : I, Odd (Fintype.card {j : I // j ≠ i}))
    (hwork : ∃ p, (repairBorder A (a p) (b p) (d p)).det ≠ 0) :
    ∃ x y : I → F, ∀ p,
      (repairBorder A (a p) (b p) (d p)).det ≠ 0 ↔
        dotLinear (a p) x * dotLinear (b p) y -
          dotLinear (a p) y * dotLinear (b p) x ≠ 0 := by
  obtain ⟨p,hp⟩ := hwork
  obtain ⟨x,y,hx,hy,hind⟩ := skew_kernel_pair_of_odd_delete A hA h2 hdet hodd
  have hfree := (repairBorder_det_ne_zero_iff A (a p) (b p) (d p)).mp hp
  have hspan := border_kernel_spans A.mulVecLin (a p) (b p) x y
    (dotLinear (a p)) (dotLinear (b p)) (d p) hfree hx hy hind
  refine ⟨x,y,fun q => ?_⟩
  rw [repairBorder_det_ne_zero_iff]
  exact border_free_iff A.mulVecLin (a q) (b q) x y
    (dotLinear (a q)) (dotLinear (b q)) (d q) hx hy hind hspan
    (skew_border_orth A hA (a q) (b q))
end Border

section Uniform
variable {F W I P : Type*} [Field F] [Fintype W] [LinearOrder W]
  [Fintype I] [DecidableEq I]

/-- Zero extension commutes with pairing against a column restricted to I. -/
theorem sum_extend_mul (e : I ↪ W) (x : I → F) (a : W → F) :
    (∑ j, Function.extend e x 0 j * a j) = ∑ i, x i * a (e i) := by
  classical
  calc
    _ = ∑ j ∈ Finset.univ.map e, Function.extend e x 0 j * a j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : ¬∃ i, e i = j := by simpa [Finset.mem_map] using hj
      rw [Function.extend_apply' _ _ _ hn]
      simp only [Pi.zero_apply, zero_mul]
    _ = _ := by simp [Finset.sum_map, e.injective.extend_apply]

/-- All borders of one state are represented on the original terminal set.
    The row uses zero extension, so its ambient dimension is independent of X. -/
theorem repair_row_on_terminals (e : I ↪ W) (A : Matrix I I F)
    (a b : P → W → F) (d : P → F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) (hdet : A.det = 0)
    (hodd : ∀ i : I, Odd (Fintype.card {j : I // j ≠ i})) :
    ∃ R : Matrix W W F, R.transpose = -R ∧ ∀ p,
      (repairBorder A (a p ∘ e) (b p ∘ e) (d p)).det ≠ 0 ↔
        pairEval (a p) (b p) R ≠ 0 := by
  classical
  by_cases hwork : ∃ p, (repairBorder A (a p ∘ e) (b p ∘ e) (d p)).det ≠ 0
  · obtain ⟨x,y,hxy⟩ := repair_row_kernel_representation A
      (fun p => a p ∘ e) (fun p => b p ∘ e) d hA h2 hdet hodd hwork
    let x' : W → F := Function.extend e x 0
    let y' : W → F := Function.extend e y 0
    refine ⟨wedgeRow x' y',wedgeRow_skew x' y',fun p => ?_⟩
    rw [pairEval_wedgeRow]
    change _ ↔ (∑ i, Function.extend e x 0 i * a p i) *
      (∑ i, Function.extend e y 0 i * b p i) -
      (∑ i, Function.extend e y 0 i * a p i) *
      (∑ i, Function.extend e x 0 i * b p i) ≠ 0
    simp only [sum_extend_mul]
    exact hxy p
  · refine ⟨0,by simp,fun p => ?_⟩
    have hz : ¬ (repairBorder A (a p ∘ e) (b p ∘ e) (d p)).det ≠ 0 :=
      fun h => hwork ⟨p,h⟩
    simp [hz]
end Uniform

end MMN
