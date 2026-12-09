/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CloneResponseEncoding
import MMN.BitPolyAlignKit

/-! # Bitstring clone marking

Column selection, successive bases and pair reduction agree with the
corresponding graph operations.
-/

namespace MMN.RandomizedQuartic
namespace CloneMarkingEncoding

open scoped BigOperators
open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding CertificateProfileAlignment
open CloneResponseEncoding

/-- Bitstring representation of a Finset `S : Finset (Fin p)`. -/
def FinMaskRep {p : ℕ} (S : Finset (Fin p)) (mask : List Bool) : Prop :=
  mask.length = p ∧
  ∀ (j : Fin p) (j_u : List Bool), j_u.length = j.val →
    nthBit mask j_u = if j ∈ S then [true] else []

/-- Bitstring representation of a `RankProfile (UpperPair (Fin k)) ↥S` during column selection. -/
def ColProfRep {k p : ℕ} {S : Finset (Fin p)} (Q : RankProfile (UpperPair (Fin k)) ↥S)
    (k_u p_u sz_u rowA rowB cols : List Bool) : Prop :=
  sz_u.length = Q.size ∧
  rowA.length = Q.size * k ∧
  rowB.length = Q.size * k ∧
  cols.length = Q.size * p ∧
  ∀ (i : Fin Q.size) (i_u : List Bool), i_u.length = i.val →
    (readPaddedIdx k_u rowA i_u).length = (Q.rows i).val.1.val ∧
    (readPaddedIdx k_u rowB i_u).length = (Q.rows i).val.2.val ∧
    (readPaddedIdx p_u cols i_u).length = (Q.cols i).val.val

private theorem readPaddedIdx_append {w : ℕ} (w_u base item i_u : List Bool)
    (hw : w_u.length = w) (hbase : ∃ s, base.length = s * w)
    (hitem : item.length = w) :
    (i_u.length * w < base.length →
      readPaddedIdx w_u (base ++ item) i_u = readPaddedIdx w_u base i_u) ∧
    (i_u.length * w = base.length →
      readPaddedIdx w_u (base ++ item) i_u = countTrue item) := by
  rcases hbase with ⟨s, hs⟩
  constructor
  · intro hlt
    unfold readPaddedIdx sliceAt
    rw [hw]
    have hi_lt : i_u.length < s := by
      by_contra hge; push_neg at hge
      have := Nat.mul_le_mul_right w hge
      omega
    have hle : i_u.length * w + w ≤ base.length := by
      rw [hs]; have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi_lt); rw [Nat.succ_mul] at this; exact this
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · intro heq
    unfold readPaddedIdx sliceAt
    rw [hw, heq, List.drop_left, List.take_of_length_le (by omega)]

/-! ## 1. `cloneExtNonzeroBits_spec` -/

theorem cloneExtNonzeroBits_spec {k p : ℕ} {S : Finset (Fin p)}
    (v : Fin p → UpperPair (Fin k) → ℤ)
    (k_u p_u w_col colTable sz_u rowA rowB cols : List Bool)
    (hk : k_u.length = k) (hp : p_u.length = p)
    (hcol : ∀ (j : Fin p) (q : UpperPair (Fin k)) (idx_u : List Bool),
      idx_u.length = j.val * (k * k) + (q.val.1.val * k + q.val.2.val) →
      signedBitsVal (sliceAt (true :: w_col) colTable idx_u) = v j q)
    (Q : RankProfile (UpperPair (Fin k)) ↥S)
    (hQ : ColProfRep Q k_u p_u sz_u rowA rowB cols)
    (q : UpperPair (Fin k)) (j : Fin p) (hjS : j ∈ S)
    (t1_u t2_u j_u : List Bool)
    (ht1 : t1_u.length = q.val.1.val) (ht2 : t2_u.length = q.val.2.val) (hj : j_u.length = j.val)
    (hall1 : ∀ b ∈ t1_u, b = true) (hall2 : ∀ b ∈ t2_u, b = true) (hallj : ∀ b ∈ j_u, b = true) :
    cloneExtNonzeroBits k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u =
      if (Q.extend q ⟨j, hjS⟩).nonzero (fun a (c : ↥S) => v c.val a) = true then [true] else [] := by
  let M : Matrix (UpperPair (Fin k)) ↥S ℤ := fun a c => v c.val a
  let Q' := Q.extend q ⟨j, hjS⟩
  let A : Matrix (Fin (Q.size + 1)) (Fin (Q.size + 1)) ℤ := Q'.minor M
  let sz1_u := true :: sz_u
  let rA' := rowA ++ padFalse k_u t1_u
  let rB' := rowB ++ padFalse k_u t2_u
  let c' := cols ++ padFalse p_u j_u
  let k2_u := List.replicate (k_u.length * k_u.length) true
  let w_out := birdWidthUnary sz1_u w_col
  have hsz1 : sz1_u.length = Q.size + 1 := by simp [sz1_u, hQ.1]
  have hw_out_len : w_out.length = birdEntryBits (Q.size + 1) w_col.length (Q.size + 1) + 1 := by
    simp [w_out, birdWidthUnary_length, hsz1]
  have hw_col_le : w_col.length ≤ w_out.length := by
    rw [hw_out_len]; unfold birdEntryBits; omega
  have hrA'_read : ∀ (a : Fin (Q.size + 1)) (a_u : List Bool), a_u.length = a.val →
      (readPaddedIdx k_u rA' a_u).length = (Q'.rows a).val.1.val := by
    intro a a_u ha
    dsimp only [rA', Q', RankProfile.extend, Function.comp_apply]
    by_cases hlt : a.val < Q.size
    · rw [borderEquiv_symm_lt a hlt, Sum.elim_inl]
      have h1 := (readPaddedIdx_append k_u rowA (padFalse k_u t1_u) a_u hk ⟨Q.size, hQ.2.1⟩ (by rw [padFalse_length, hk])).1
        (by rw [hQ.2.1, ha]; exact Nat.mul_lt_mul_of_pos_right hlt (by have := q.val.1.isLt; omega))
      rw [h1]
      exact (hQ.2.2.2.2 ⟨a.val, hlt⟩ a_u ha).1
    · rw [borderEquiv_symm_ge a hlt, Sum.elim_inr]
      have ha_eq : a.val = Q.size := by omega
      have h1 := (readPaddedIdx_append k_u rowA (padFalse k_u t1_u) a_u hk ⟨Q.size, hQ.2.1⟩ (by rw [padFalse_length, hk])).2
        (by rw [hQ.2.1, ha, ha_eq])
      rw [h1, countTrue_padFalse_allTrue k_u t1_u hall1 (by rw [ht1, hk]; exact le_of_lt q.val.1.isLt), ht1]
  have hrB'_read : ∀ (a : Fin (Q.size + 1)) (a_u : List Bool), a_u.length = a.val →
      (readPaddedIdx k_u rB' a_u).length = (Q'.rows a).val.2.val := by
    intro a a_u ha
    dsimp only [rB', Q', RankProfile.extend, Function.comp_apply]
    by_cases hlt : a.val < Q.size
    · rw [borderEquiv_symm_lt a hlt, Sum.elim_inl]
      have h1 := (readPaddedIdx_append k_u rowB (padFalse k_u t2_u) a_u hk ⟨Q.size, hQ.2.2.1⟩ (by rw [padFalse_length, hk])).1
        (by rw [hQ.2.2.1, ha]; exact Nat.mul_lt_mul_of_pos_right hlt (by have := q.val.2.isLt; omega))
      rw [h1]
      exact (hQ.2.2.2.2 ⟨a.val, hlt⟩ a_u ha).2.1
    · rw [borderEquiv_symm_ge a hlt, Sum.elim_inr]
      have ha_eq : a.val = Q.size := by omega
      have h1 := (readPaddedIdx_append k_u rowB (padFalse k_u t2_u) a_u hk ⟨Q.size, hQ.2.2.1⟩ (by rw [padFalse_length, hk])).2
        (by rw [hQ.2.2.1, ha, ha_eq])
      rw [h1, countTrue_padFalse_allTrue k_u t2_u hall2 (by rw [ht2, hk]; exact le_of_lt q.val.2.isLt), ht2]
  have hc'_read : ∀ (b : Fin (Q.size + 1)) (b_u : List Bool), b_u.length = b.val →
      (readPaddedIdx p_u c' b_u).length = (Q'.cols b).val.val := by
    intro b b_u hb
    dsimp only [c', Q', RankProfile.extend, Function.comp_apply]
    by_cases hlt : b.val < Q.size
    · rw [borderEquiv_symm_lt b hlt, Sum.elim_inl]
      have h1 := (readPaddedIdx_append p_u cols (padFalse p_u j_u) b_u hp ⟨Q.size, hQ.2.2.2.1⟩ (by rw [padFalse_length, hp])).1
        (by rw [hQ.2.2.2.1, hb]; exact Nat.mul_lt_mul_of_pos_right hlt (by have := j.isLt; omega))
      rw [h1]
      exact (hQ.2.2.2.2 ⟨b.val, hlt⟩ b_u hb).2.2
    · rw [borderEquiv_symm_ge b hlt, Sum.elim_inr]
      have hb_eq : b.val = Q.size := by omega
      have h1 := (readPaddedIdx_append p_u cols (padFalse p_u j_u) b_u hp ⟨Q.size, hQ.2.2.2.1⟩ (by rw [padFalse_length, hp])).2
        (by rw [hQ.2.2.2.1, hb, hb_eq])
      rw [h1, countTrue_padFalse_allTrue p_u j_u hallj (by rw [hj, hp]; exact le_of_lt j.isLt), hj]
  let cell : List Bool → List Bool → List Bool := fun a_u b_u =>
    let ta := readPaddedIdx k_u rA' a_u
    let tb := readPaddedIdx k_u rB' a_u
    let pairOff := List.replicate (ta.length * k_u.length) true ++ tb
    let cj := readPaddedIdx p_u c' b_u
    let idx := List.replicate (cj.length * k2_u.length) true ++ pairOff
    padDual w_out (sliceAt (true :: w_col) colTable idx) []
  have hcell_len : ∀ a_u b_u, (cell a_u b_u).length = 2 * (w_out.length + 1) := fun _ _ => padDual_length _ _ _
  have hcell_congr : ∀ a1 a2 b1 b2, a1.length = a2.length → b1.length = b2.length → cell a1 b1 = cell a2 b2 := by
    intro a1 a2 b1 b2 ha hb
    dsimp only [cell]
    have hta : readPaddedIdx k_u rA' a1 = readPaddedIdx k_u rA' a2 := by unfold readPaddedIdx sliceAt; rw [ha]
    have htb : readPaddedIdx k_u rB' a1 = readPaddedIdx k_u rB' a2 := by unfold readPaddedIdx sliceAt; rw [ha]
    have hcj : readPaddedIdx p_u c' b1 = readPaddedIdx p_u c' b2 := by unfold readPaddedIdx sliceAt; rw [hb]
    rw [hta, htb, hcj]
  have hMA : MatEncodes (Q.size + 1) w_out
      (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) sz1_u) sz1_u)
      (A.map (TrivSqZeroExt.inlHom ℤ ℤ)) := by
    intro m_u a_u b_u ha hb hm
    have hm_eq : matGet m_u w_out (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) sz1_u) sz1_u) a_u b_u =
        matGet sz1_u w_out (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) sz1_u) sz1_u) a_u b_u := by
      unfold matGet; rw [hm, hsz1]
    rw [hm_eq, matGet_concatRows sz1_u w_out cell hcell_len hcell_congr a_u b_u (by rw [hsz1]; exact ha) (by rw [hsz1]; exact hb)]
    dsimp only [cell]
    have hslice_len : (sliceAt (true :: w_col) colTable
        (List.replicate ((readPaddedIdx p_u c' b_u).length * k2_u.length) true ++
          (List.replicate ((readPaddedIdx k_u rA' a_u).length * k_u.length) true ++ readPaddedIdx k_u rB' a_u))).length ≤
        w_out.length + 1 := by
      unfold sliceAt
      exact le_trans (List.length_take_le _ _) (by simp only [List.length_cons]; omega)
    rw [padDual_val_of_lt w_out _ [] (signedBitsVal_abs_lt_pow _ _ hslice_len) (by simp [signedBitsVal])]
    apply TrivSqZeroExt.ext
    · simp only [Matrix.map_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
      change signedBitsVal (sliceAt (true :: w_col) colTable _) = v (Q'.cols ⟨b_u.length, hb⟩).val (Q'.rows ⟨a_u.length, ha⟩)
      apply hcol (Q'.cols ⟨b_u.length, hb⟩).val (Q'.rows ⟨a_u.length, ha⟩)
      simp only [List.length_append, List.length_replicate, k2_u, hk]
      rw [hrA'_read ⟨a_u.length, ha⟩ a_u rfl, hrB'_read ⟨a_u.length, ha⟩ a_u rfl, hc'_read ⟨b_u.length, hb⟩ b_u rfl]; rfl
    · simp [Matrix.map_apply, signedBitsVal]
  have hA_bound : entriesBound A (2 ^ w_col.length) := by
    intro a b
    let idx_u := List.replicate ((Q'.cols b).val.val * (k * k) + ((Q'.rows a).val.1.val * k + (Q'.rows a).val.2.val)) true
    have hv := hcol (Q'.cols b).val (Q'.rows a) idx_u List.length_replicate
    change (v (Q'.cols b).val (Q'.rows a)).natAbs ≤ 2 ^ w_col.length
    rw [← hv]
    have hlen : (sliceAt (true :: w_col) colTable idx_u).length ≤ w_col.length + 1 := by
      unfold sliceAt; exact le_trans (List.length_take_le _ _) (by simp)
    exact le_of_lt (signedBitsVal_abs_lt_pow _ _ hlen)
  have hdet := birdDetBits_int_val sz1_u w_out _ A hsz1 hMA hA_bound (by rw [hw_out_len])
  unfold cloneExtNonzeroBits; dsimp only
  have hdet_eq : signedBitsVal ((birdDetBits sz1_u w_out (concatRows (fun a_u =>
      let ta := readPaddedIdx k_u rA' a_u
      let tb := readPaddedIdx k_u rB' a_u
      let pairOff := List.replicate (ta.length * k_u.length) true ++ tb
      concatRows (fun b_u =>
        let cj := readPaddedIdx p_u c' b_u
        let idx := List.replicate (cj.length * k2_u.length) true ++ pairOff
        padDual w_out (sliceAt (true :: w_col) colTable idx) []) sz1_u) sz1_u)).take (w_out.length + 1)) = A.det := by
    rw [← hdet]; rfl
  rw [signedIsZeroBits_eq, hdet_eq]
  have hnz_iff : Q'.nonzero M = true ↔ A.det ≠ 0 := RankProfile.nonzero_eq_true M Q'
  by_cases hz : A.det = 0
  · rw [if_pos hz, if_neg (fun h => hnz_iff.mp h hz)]; rfl
  · rw [if_neg hz, if_pos (hnz_iff.mpr hz)]; rfl

/-! ## 2. `selectColStepBits_spec` and `markLayerStepBits_spec` -/

private theorem upperPairList_ordered {k : ℕ} :
    ∀ a b : UpperPair (Fin k),
      (upperPairList k).idxOf a < (upperPairList k).idxOf b ↔
        a.val.1.val < b.val.1.val ∨ (a.val.1.val = b.val.1.val ∧ a.val.2.val < b.val.2.val) := by
  let ord : LinearOrder (UpperPair (Fin k)) :=
    LinearOrder.lift' (fun q : UpperPair (Fin k) => finProdFinEquiv q.val)
      (fun _ _ h => Subtype.ext (finProdFinEquiv.injective h))
  letI : LinearOrder (UpperPair (Fin k)) := ord
  haveI : Std.Total (fun x1 x2 : UpperPair (Fin k) => ord.le x1 x2) := ⟨ord.le_total⟩
  haveI : IsTrans (UpperPair (Fin k)) (fun x1 x2 => ord.le x1 x2) := ⟨fun _ _ _ => ord.le_trans _ _ _⟩
  haveI : Std.Antisymm (fun x1 x2 : UpperPair (Fin k) => ord.le x1 x2) := ⟨fun _ _ => ord.le_antisymm _ _⟩
  have hle : (upperPairList k).Pairwise (fun x y => ord.le x y) :=
    Finset.pairwise_sort (Finset.univ : Finset (UpperPair (Fin k))) (fun x y => ord.le x y)
  have hnd : (upperPairList k).Nodup :=
    Finset.sort_nodup (Finset.univ : Finset (UpperPair (Fin k))) (fun x y => ord.le x y)
  have hsorted : (upperPairList k).Pairwise (fun x y => ord.lt x y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
    have hne : (upperPairList k)[i]'hi ≠ (upperPairList k)[j]'hj := fun heq =>
      Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
    exact (ord.lt_iff_le_not_ge _ _).mpr ⟨h1, fun hge => hne (ord.le_antisymm _ _ h1 hge)⟩
  intro a b
  have ha : a ∈ upperPairList k := mem_upperPairList a
  have hb : b ∈ upperPairList k := mem_upperPairList b
  have hlt_idx : (upperPairList k).idxOf a < (upperPairList k).idxOf b ↔ ord.lt a b := by
    constructor
    · intro h
      have h1 := List.pairwise_iff_getElem.mp hsorted _ _ (List.idxOf_lt_length_of_mem ha)
        (List.idxOf_lt_length_of_mem hb) h
      simpa [List.getElem_idxOf] using h1
    · intro h
      by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have : b = a := by
          have h1 : (upperPairList k)[(upperPairList k).idxOf b]'(List.idxOf_lt_length_of_mem hb) =
              (upperPairList k)[(upperPairList k).idxOf a]'(List.idxOf_lt_length_of_mem ha) := by
            congr 1
          simpa [List.getElem_idxOf] using h1
        exact ((ord.lt_iff_le_not_ge _ _).mp (this ▸ h)).2 (ord.le_refl a)
      · have h1 := List.pairwise_iff_getElem.mp hsorted _ _ (List.idxOf_lt_length_of_mem hb)
          (List.idxOf_lt_length_of_mem ha) hgt
        simp only [List.getElem_idxOf] at h1
        exact ((ord.lt_iff_le_not_ge _ _).mp h).2 ((ord.lt_iff_le_not_ge _ _).mp h1).1
  rw [hlt_idx]
  have hord_lt : ord.lt a b ↔ (finProdFinEquiv a.val).val < (finProdFinEquiv b.val).val := by
    change finProdFinEquiv a.val < finProdFinEquiv b.val ↔ _; exact Fin.lt_def
  rw [hord_lt]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  have ha2 : a.val.2.val < k := a.val.2.isLt
  have hb2 : b.val.2.val < k := b.val.2.isLt
  constructor
  · intro h
    by_cases h1 : a.val.1.val < b.val.1.val
    · exact Or.inl h1
    · by_cases h2 : a.val.1.val = b.val.1.val
      · right; exact ⟨h2, by rw [h2] at h; omega⟩
      · have hgt : b.val.1.val + 1 ≤ a.val.1.val := by omega
        have hmul : k * (b.val.1.val + 1) ≤ k * a.val.1.val := Nat.mul_le_mul_left k hgt
        rw [Nat.mul_succ] at hmul; omega
  · rintro (h1 | ⟨h1, h2⟩)
    · have hmul : k * (a.val.1.val + 1) ≤ k * b.val.1.val := Nat.mul_le_mul_left k h1
      rw [Nat.mul_succ] at hmul; omega
    · rw [h1]; omega

private theorem layerColumns_ordered {p : ℕ} (S : Finset (Fin p)) :
    ∀ a b : ↥S, (layerColumns S).idxOf a < (layerColumns S).idxOf b ↔ a.val.val < b.val.val := by
  have hle : (layerColumns S).Pairwise (· ≤ ·) := Finset.pairwise_sort S.attach (· ≤ ·)
  have hnd : (layerColumns S).Nodup := Finset.sort_nodup S.attach (· ≤ ·)
  have hsorted : (layerColumns S).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
    have hne : (layerColumns S)[i]'hi ≠ (layerColumns S)[j]'hj := fun heq =>
      Nat.ne_of_lt hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq))
    exact lt_of_le_of_ne h1 hne
  intro a b
  have ha : a ∈ layerColumns S := by simp [layerColumns]
  have hb : b ∈ layerColumns S := by simp [layerColumns]
  constructor
  · intro h
    have h1 := List.pairwise_iff_getElem.mp hsorted _ _ (List.idxOf_lt_length_of_mem ha)
      (List.idxOf_lt_length_of_mem hb) h
    simpa [List.getElem_idxOf] using h1
  · intro h
    by_contra hge; push_neg at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : b = a := by
        have h1 : (layerColumns S)[(layerColumns S).idxOf b]'(List.idxOf_lt_length_of_mem hb) =
            (layerColumns S)[(layerColumns S).idxOf a]'(List.idxOf_lt_length_of_mem ha) := by congr 1
        simpa [List.getElem_idxOf] using h1
      exact Nat.lt_irrefl _ (congrArg (fun x : ↥S => x.val.val) this ▸ h)
    · have h1 := List.pairwise_iff_getElem.mp hsorted _ _ (List.idxOf_lt_length_of_mem hb)
        (List.idxOf_lt_length_of_mem ha) hgt
      simp only [List.getElem_idxOf] at h1
      have : b.val.val < a.val.val := h1
      omega

private theorem list_find?_flatMap_eq_some {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (as : List α) (bs : List β) (P : α → β → Bool) (a : α) (b : β)
    (ha : a ∈ as) (hb : b ∈ bs) (hP : P a b = true)
    (hminA : ∀ a' ∈ as, as.idxOf a' < as.idxOf a → ∀ b' ∈ bs, P a' b' = false)
    (hminB : ∀ b' ∈ bs, bs.idxOf b' < bs.idxOf b → P a b' = false) :
    (as.flatMap (fun x => bs.map (fun y => (x, y)))).find? (fun z => P z.1 z.2) = some (a, b) := by
  induction as with
  | nil => simp at ha
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.find?_append]
    by_cases heq : hd = a
    · subst heq
      have hfind : (bs.map (fun y => (hd, y))).find? (fun z => P z.1 z.2) = some (hd, b) := by
        clear ih hminA ha
        induction bs with
        | nil => simp at hb
        | cons b0 bs' ihb =>
          simp only [List.map_cons, List.find?_cons]
          by_cases hbe : b0 = b
          · subst hbe; simp [hP]
          · have hb_in : b ∈ bs' := by rcases List.mem_cons.mp hb with rfl | h; exact absurd rfl hbe; exact h
            have hidx0 : (b0 :: bs').idxOf b0 < (b0 :: bs').idxOf b := by
              rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by simp [hbe])]; omega
            rw [hminB b0 (List.mem_cons_self ..) hidx0]
            apply ihb hb_in
            intro b' hb' hlt
            apply hminB b' (List.mem_cons_of_mem _ hb')
            by_cases hb'0 : b0 = b'
            · subst hb'0; exact hidx0
            · rw [List.idxOf_cons_ne _ (by simp [hb'0]), List.idxOf_cons_ne _ (by simp [hbe])]; omega
      rw [hfind]; rfl
    · have ha_tl : a ∈ tl := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl heq; exact h
      have hnone : (bs.map (fun y => (hd, y))).find? (fun z => P z.1 z.2) = none := by
        rw [List.find?_eq_none]
        intro z hz
        rcases List.mem_map.mp hz with ⟨b', hb', rfl⟩
        have hidx0 : (hd :: tl).idxOf hd < (hd :: tl).idxOf a := by
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by simp [heq])]; omega
        simp [hminA hd (List.mem_cons_self ..) hidx0 b' hb']
      rw [hnone, Option.none_or]
      apply ih ha_tl
      intro a' ha' hlt b' hb'
      apply hminA a' (List.mem_cons_of_mem _ ha') _ b' hb'
      by_cases ha'0 : hd = a'
      · subst ha'0; rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by simp [heq])]; omega
      · rw [List.idxOf_cons_ne _ (by simp [ha'0]), List.idxOf_cons_ne _ (by simp [heq])]; omega

/-- Bitstring representation of the `selectColStepBits` loop state. -/
def ColSelStateRep {k p : ℕ} {S : Finset (Fin p)} (done : Bool)
    (Q : RankProfile (UpperPair (Fin k)) ↥S) (k_u p_u st : List Bool) : Prop :=
  ∃ sz_u rowA rowB cols,
    st = packPair (if done then [true] else []) (packPair sz_u (packPair rowA (packPair rowB cols))) ∧
    ColProfRep Q k_u p_u sz_u rowA rowB cols

theorem selectColStepBits_spec {k p : ℕ} {S : Finset (Fin p)}
    (v : Fin p → UpperPair (Fin k) → ℤ)
    (k_u p_u w_col colTable sMask st : List Bool)
    (hk : k_u.length = k) (hp : p_u.length = p)
    (hk_all : ∀ b ∈ k_u, b = true) (hp_all : ∀ b ∈ p_u, b = true)
    (hsMask : FinMaskRep S sMask)
    (hcol : ∀ (j : Fin p) (q : UpperPair (Fin k)) (idx_u : List Bool),
      idx_u.length = j.val * (k * k) + (q.val.1.val * k + q.val.2.val) →
      signedBitsVal (sliceAt (true :: w_col) colTable idx_u) = v j q)
    (done : Bool) (Q : RankProfile (UpperPair (Fin k)) ↥S)
    (hst : ColSelStateRep done Q k_u p_u st) :
    let M : Matrix (UpperPair (Fin k)) ↥S ℤ := fun a c => v c.val a
    match done with
    | true => selectColStepBits k_u p_u w_col colTable sMask st = st
    | false =>
      match Q.next M (upperPairList k) (layerColumns S) with
      | none => ColSelStateRep true Q k_u p_u (selectColStepBits k_u p_u w_col colTable sMask st)
      | some (q, c) => ColSelStateRep false (Q.extend q c) k_u p_u (selectColStepBits k_u p_u w_col colTable sMask st) := by
  dsimp only
  let M : Matrix (UpperPair (Fin k)) ↥S ℤ := fun a c => v c.val a
  rcases hst with ⟨sz_u, rowA, rowB, cols, rfl, hQ⟩
  unfold selectColStepBits
  simp only [unpackFst_packPair, unpackSnd_packPair]
  cases done
  · simp only [Bool.false_eq_true, ite_false, iteBits_false]
    let p3 (t1 t2 m : ℕ) : Bool :=
      if h : t1 < k ∧ t2 < k ∧ t1 < t2 ∧ m < p then
        if hm : ⟨m, h.2.2.2⟩ ∈ S then (Q.extend ⟨(⟨t1, h.1⟩, ⟨t2, h.2.1⟩), h.2.2.1⟩ ⟨⟨m, h.2.2.2⟩, hm⟩).nonzero M else false
      else false
    let p2 (t1 m2 : ℕ) : Bool :=
      decide (t1 < m2) && ((List.finRange p).find? (fun j => p3 t1 m2 j.val)).isSome
    let p1 (m1 : ℕ) : Bool :=
      ((List.finRange k).find? (fun j => p2 m1 j.val)).isSome
    let P3 (t1_u t2_u j_u : List Bool) : List Bool :=
      boolAnd (nthBit sMask j_u) (cloneExtNonzeroBits k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u)
    let P2 (t1_u t2_u : List Bool) : List Bool :=
      boolAnd (unaryLt t1_u t2_u) (unpackFst (firstIdxAux (fun j_u => P3 t1_u t2_u j_u) p_u))
    let P1 (t1_u : List Bool) : List Bool :=
      unpackFst (firstIdxAux (fun t2_u => P2 t1_u t2_u) k_u)
    have hp2_of_nz : ∀ (q' : UpperPair (Fin k)) (c' : ↥S), (Q.extend q' c').nonzero M = true →
        p2 q'.val.1.val q'.val.2.val = true := by
      intro q' c' htrue
      have hp3' : p3 q'.val.1.val q'.val.2.val c'.val.val = true := by
        dsimp only [p3]
        rw [dif_pos ⟨q'.val.1.isLt, q'.val.2.isLt, q'.prop, c'.val.isLt⟩, dif_pos c'.prop]
        exact htrue
      dsimp only [p2]
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true q'.prop, finRange_find?_isSome_of_true (fun j => p3 q'.val.1.val q'.val.2.val j.val) c'.val hp3'⟩
    have hp1_of_nz : ∀ (q' : UpperPair (Fin k)) (c' : ↥S), (Q.extend q' c').nonzero M = true →
        p1 q'.val.1.val = true := fun q' c' htrue =>
      finRange_find?_isSome_of_true (fun j => p2 q'.val.1.val j.val) q'.val.2 (hp2_of_nz q' c' htrue)
    have hP3_match : ∀ t1_u t2_u (ht1 : t1_u.length < k) (ht2 : t2_u.length < k) (hlt : t1_u.length < t2_u.length)
        (ha1 : ∀ b ∈ t1_u, b = true) (ha2 : ∀ b ∈ t2_u, b = true)
        (j_u : List Bool) (hj : j_u.length < p) (haj : ∀ b ∈ j_u, b = true),
        (match P3 t1_u t2_u j_u with | true :: _ => true | _ => false) = p3 t1_u.length t2_u.length j_u.length := by
      intro t1_u t2_u ht1 ht2 hlt ha1 ha2 j_u hj haj
      dsimp only [P3, p3]
      rw [dif_pos ⟨ht1, ht2, hlt, hj⟩, hsMask.2 ⟨j_u.length, hj⟩ j_u rfl]
      by_cases hjS : ⟨j_u.length, hj⟩ ∈ S
      · rw [if_pos hjS, dif_pos hjS]
        rw [cloneExtNonzeroBits_spec v k_u p_u w_col colTable sz_u rowA rowB cols hk hp hcol Q hQ
          ⟨(⟨t1_u.length, ht1⟩, ⟨t2_u.length, ht2⟩), hlt⟩ ⟨j_u.length, hj⟩ hjS t1_u t2_u j_u rfl rfl rfl ha1 ha2 haj]
        cases (Q.extend ⟨(⟨t1_u.length, ht1⟩, ⟨t2_u.length, ht2⟩), hlt⟩ ⟨⟨j_u.length, hj⟩, hjS⟩).nonzero M <;> rfl
      · rw [if_neg hjS, dif_neg hjS]; rfl
    have hP2_match : ∀ t1_u (ht1 : t1_u.length < k) (ha1 : ∀ b ∈ t1_u, b = true)
        (t2_u : List Bool) (ht2 : t2_u.length < k) (ha2 : ∀ b ∈ t2_u, b = true),
        (match P2 t1_u t2_u with | true :: _ => true | _ => false) = p2 t1_u.length t2_u.length := by
      intro t1_u ht1 ha1 t2_u ht2 ha2
      dsimp only [P2, p2]
      rw [unaryLt_eq]
      by_cases hlt : t1_u.length < t2_u.length
      · rw [if_pos hlt]
        have hf3 := firstIdxAux_spec_allTrue_eq (fun j_u => P3 t1_u t2_u j_u) (p3 t1_u.length t2_u.length) p_u hp hp_all
          (fun j_u hj haj => hP3_match t1_u t2_u ht1 ht2 hlt ha1 ha2 j_u hj haj)
        cases hfind : (List.finRange p).find? (fun j => p3 t1_u.length t2_u.length j.val) with
        | none => rw [hfind] at hf3; rw [hf3]; simp only [hlt, decide_true, Bool.true_and]; rfl
        | some j => rw [hfind] at hf3; rw [hf3.1]; simp only [hlt, decide_true, Bool.true_and]; rfl
      · rw [if_neg hlt]; simp only [hlt, decide_false, Bool.false_and]; rfl
    have hP1_match : ∀ t1_u (ht1 : t1_u.length < k) (ha1 : ∀ b ∈ t1_u, b = true),
        (match P1 t1_u with | true :: _ => true | _ => false) = p1 t1_u.length := by
      intro t1_u ht1 ha1
      dsimp only [P1, p1]
      have hf2 := firstIdxAux_spec_allTrue_eq (fun t2_u => P2 t1_u t2_u) (p2 t1_u.length) k_u hk hk_all
        (fun t2_u ht2 ha2 => hP2_match t1_u ht1 ha1 t2_u ht2 ha2)
      cases hfind : (List.finRange k).find? (fun j => p2 t1_u.length j.val) with
      | none => rw [hfind] at hf2; rw [hf2]; rfl
      | some j => rw [hfind] at hf2; rw [hf2.1]; rfl
    have hf1 := firstIdxAux_spec_allTrue_eq P1 p1 k_u hk hk_all hP1_match
    cases hfind1 : (List.finRange k).find? (fun i => p1 i.val) with
    | none =>
      rw [hfind1] at hf1
      have hnone1 := (finRange_find?_eq_none_iff (fun j => p1 j.val)).mp hfind1
      have hnext : Q.next M (upperPairList k) (layerColumns S) = none := by
        unfold RankProfile.next
        rw [List.find?_eq_none]
        intro z hz
        rcases List.mem_flatMap.mp hz with ⟨q', _, hzq⟩
        rcases List.mem_map.mp hzq with ⟨c', _, rfl⟩
        by_contra hne
        have htrue : (Q.extend q' c').nonzero M = true := by simpa using hne
        have := hnone1 q'.val.1
        rw [hp1_of_nz q' c' htrue] at this; exact Bool.noConfusion this
      rw [hnext]
      change ColSelStateRep true Q k_u p_u (iteBits (unpackFst (firstIdxAux P1 k_u)) _ _)
      rw [hf1, iteBits_false]
      exact ⟨sz_u, rowA, rowB, cols, rfl, hQ⟩
    | some t1 =>
      rw [hfind1] at hf1
      rcases (finRange_find?_eq_some_iff (fun j => p1 j.val) t1).mp hfind1 with ⟨ht1_ok, ht1_min⟩
      let t1_u := unpackSnd (firstIdxAux P1 k_u)
      have ht1_len : t1_u.length = t1.val := hf1.2
      have ht1_all : ∀ b ∈ t1_u, b = true := firstIdxAux_snd_allTrue P1 k_u hk_all
      have hf2 := firstIdxAux_spec_allTrue_eq (fun t2_u => P2 t1_u t2_u) (p2 t1.val) k_u hk hk_all
        (fun t2_u ht2 ha2 => by rw [← ht1_len]; exact hP2_match t1_u (by rw [ht1_len]; exact t1.isLt) ht1_all t2_u ht2 ha2)
      cases hfind2 : (List.finRange k).find? (fun i => p2 t1.val i.val) with
      | none =>
        dsimp only [p1] at ht1_ok; rw [hfind2] at ht1_ok; exact Bool.noConfusion ht1_ok
      | some t2 =>
        rw [hfind2] at hf2
        rcases (finRange_find?_eq_some_iff (fun j => p2 t1.val j.val) t2).mp hfind2 with ⟨ht2_ok, ht2_min⟩
        have hlt12 : t1 < t2 := by
          dsimp only [p2] at ht2_ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at ht2_ok; exact ht2_ok.1
        let t2_u := unpackSnd (firstIdxAux (fun t2_u => P2 t1_u t2_u) k_u)
        have ht2_len : t2_u.length = t2.val := hf2.2
        have ht2_all : ∀ b ∈ t2_u, b = true := firstIdxAux_snd_allTrue (fun t2_u => P2 t1_u t2_u) k_u hk_all
        have hf3 := firstIdxAux_spec_allTrue_eq (fun j_u => P3 t1_u t2_u j_u) (p3 t1.val t2.val) p_u hp hp_all
          (fun j_u hj haj => by
            rw [← ht1_len, ← ht2_len]
            exact hP3_match t1_u t2_u (by rw [ht1_len]; exact t1.isLt) (by rw [ht2_len]; exact t2.isLt)
              (by rw [ht1_len, ht2_len]; exact hlt12) ht1_all ht2_all j_u hj haj)
        cases hfind3 : (List.finRange p).find? (fun j => p3 t1.val t2.val j.val) with
        | none =>
          dsimp only [p2] at ht2_ok; rw [hfind3] at ht2_ok; simp at ht2_ok
        | some mj =>
          rw [hfind3] at hf3
          rcases (finRange_find?_eq_some_iff (fun j => p3 t1.val t2.val j.val) mj).mp hfind3 with ⟨hmj_ok, hmj_min⟩
          have hmjS : mj ∈ S := by
            dsimp only [p3] at hmj_ok
            rw [dif_pos ⟨t1.isLt, t2.isLt, hlt12, mj.isLt⟩] at hmj_ok
            by_contra hnot; rw [dif_neg hnot] at hmj_ok; exact Bool.noConfusion hmj_ok
          have hnz : (Q.extend ⟨(t1, t2), hlt12⟩ ⟨mj, hmjS⟩).nonzero M = true := by
            dsimp only [p3] at hmj_ok
            rw [dif_pos ⟨t1.isLt, t2.isLt, hlt12, mj.isLt⟩, dif_pos hmjS] at hmj_ok
            exact hmj_ok
          let j_u := unpackSnd (firstIdxAux (fun j_u => P3 t1_u t2_u j_u) p_u)
          have hj_len : j_u.length = mj.val := hf3.2
          have hj_all : ∀ b ∈ j_u, b = true := firstIdxAux_snd_allTrue (fun j_u => P3 t1_u t2_u j_u) p_u hp_all
          let qSel : UpperPair (Fin k) := ⟨(t1, t2), hlt12⟩
          let cSel : ↥S := ⟨mj, hmjS⟩
          have hnext : Q.next M (upperPairList k) (layerColumns S) = some (qSel, cSel) := by
            unfold RankProfile.next
            apply list_find?_flatMap_eq_some (upperPairList k) (layerColumns S)
              (fun a b => (Q.extend a b).nonzero M) qSel cSel (mem_upperPairList qSel) (by simp [layerColumns]) hnz
            · intro q' _ hltq c' _
              rw [upperPairList_ordered] at hltq
              by_contra hne
              have htrue : (Q.extend q' c').nonzero M = true := Bool.eq_true_of_not_eq_false hne
              rcases hltq with h1lt | ⟨h1eq, h2lt⟩
              · have := ht1_min q'.val.1 h1lt; rw [hp1_of_nz q' c' htrue] at this; exact Bool.noConfusion this
              · have h2 := hp2_of_nz q' c' htrue; rw [h1eq] at h2
                have := ht2_min q'.val.2 h2lt; rw [h2] at this; exact Bool.noConfusion this
            · intro c' _ hltc
              rw [layerColumns_ordered] at hltc
              by_contra hne
              have htrue : (Q.extend qSel c').nonzero M = true := Bool.eq_true_of_not_eq_false hne
              have hp3' : p3 t1.val t2.val c'.val.val = true := by
                dsimp only [p3]; rw [dif_pos ⟨t1.isLt, t2.isLt, hlt12, c'.val.isLt⟩, dif_pos c'.prop]; exact htrue
              have := hmj_min c'.val hltc; rw [hp3'] at this; exact Bool.noConfusion this
          rw [hnext]
          change ColSelStateRep false (Q.extend qSel cSel) k_u p_u
            (iteBits (unpackFst (firstIdxAux P1 k_u)) _ _)
          rw [hf1.1, iteBits_true]
          refine ⟨true :: sz_u, rowA ++ padFalse k_u t1_u, rowB ++ padFalse k_u t2_u,
            cols ++ padFalse p_u j_u, rfl, ?_⟩
          refine ⟨by simp [RankProfile.extend, hQ.1], by simp [RankProfile.extend, hQ.2.1, padFalse_length, hk]; ring,
            by simp [RankProfile.extend, hQ.2.2.1, padFalse_length, hk]; ring, by simp [RankProfile.extend, hQ.2.2.2.1, padFalse_length, hp]; ring, ?_⟩
          intro i i_u hi
          change (readPaddedIdx k_u (rowA ++ padFalse k_u t1_u) i_u).length = (Sum.elim Q.rows (fun _ => qSel) ((borderEquiv Q.size).symm i)).val.1.val ∧
            (readPaddedIdx k_u (rowB ++ padFalse k_u t2_u) i_u).length = (Sum.elim Q.rows (fun _ => qSel) ((borderEquiv Q.size).symm i)).val.2.val ∧
            (readPaddedIdx p_u (cols ++ padFalse p_u j_u) i_u).length = (Sum.elim Q.cols (fun _ => cSel) ((borderEquiv Q.size).symm i)).val.val
          by_cases hilt : i.val < Q.size
          · rw [borderEquiv_symm_lt i hilt, Sum.elim_inl]
            have h1 := (readPaddedIdx_append k_u rowA (padFalse k_u t1_u) i_u hk ⟨Q.size, hQ.2.1⟩ (by rw [padFalse_length, hk])).1
              (by rw [hQ.2.1, hi]; exact Nat.mul_lt_mul_of_pos_right hilt (by have := t1.isLt; omega))
            have h2 := (readPaddedIdx_append k_u rowB (padFalse k_u t2_u) i_u hk ⟨Q.size, hQ.2.2.1⟩ (by rw [padFalse_length, hk])).1
              (by rw [hQ.2.2.1, hi]; exact Nat.mul_lt_mul_of_pos_right hilt (by have := t2.isLt; omega))
            have h3 := (readPaddedIdx_append p_u cols (padFalse p_u j_u) i_u hp ⟨Q.size, hQ.2.2.2.1⟩ (by rw [padFalse_length, hp])).1
              (by rw [hQ.2.2.2.1, hi]; exact Nat.mul_lt_mul_of_pos_right hilt (by have := mj.isLt; omega))
            rw [h1, h2, h3]
            exact hQ.2.2.2.2 ⟨i.val, hilt⟩ i_u hi
          · rw [borderEquiv_symm_ge i hilt, Sum.elim_inr]
            have hilt' : i.val < Q.size + 1 := i.isLt
            have hieq : i.val = Q.size := by omega
            have h1 := (readPaddedIdx_append k_u rowA (padFalse k_u t1_u) i_u hk ⟨Q.size, hQ.2.1⟩ (by rw [padFalse_length, hk])).2
              (by rw [hQ.2.1, hi, hieq])
            have h2 := (readPaddedIdx_append k_u rowB (padFalse k_u t2_u) i_u hk ⟨Q.size, hQ.2.2.1⟩ (by rw [padFalse_length, hk])).2
              (by rw [hQ.2.2.1, hi, hieq])
            have h3 := (readPaddedIdx_append p_u cols (padFalse p_u j_u) i_u hp ⟨Q.size, hQ.2.2.2.1⟩ (by rw [padFalse_length, hp])).2
              (by rw [hQ.2.2.2.1, hi, hieq])
            rw [h1, h2, h3,
              countTrue_padFalse_allTrue k_u t1_u ht1_all (by rw [ht1_len, hk]; exact le_of_lt t1.isLt),
              countTrue_padFalse_allTrue k_u t2_u ht2_all (by rw [ht2_len, hk]; exact le_of_lt t2.isLt),
              countTrue_padFalse_allTrue p_u j_u hj_all (by rw [hj_len, hp]; exact le_of_lt mj.isLt),
              ht1_len, ht2_len, hj_len]
            exact ⟨rfl, rfl, rfl⟩
  · simp only [ite_true, iteBits_true]

private theorem card_upperPair_eq_choose2 (k : ℕ) :
    Fintype.card (UpperPair (Fin k)) = k.choose 2 := by
  have h1 : Fintype.card (UpperPair (Fin k)) = (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have h2 : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
    apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k)))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      have hm1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin k)) := by rw [← heq]; simp
      have hm2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin k)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · rw [h11, h21] at hp1; exact absurd hp1 (lt_irrefl _)
      · exact Prod.ext h11 h22
      · rw [h12, h21] at hp1; exact absurd hp1 (not_lt.mpr (le_of_lt hp2))
      · rw [h12, h22] at hp1; exact absurd hp1 (lt_irrefl _)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem length_upperPairList_eq_choose2 (k : ℕ) :
    (upperPairList k).length = k.choose 2 := by
  let ord : LinearOrder (UpperPair (Fin k)) :=
    LinearOrder.lift' (fun q : UpperPair (Fin k) => finProdFinEquiv q.val)
      (fun _ _ h => Subtype.ext (finProdFinEquiv.injective h))
  letI : LinearOrder (UpperPair (Fin k)) := ord
  letI : LE (UpperPair (Fin k)) := ord.toLE
  change ((Finset.univ : Finset (UpperPair (Fin k))).sort (fun a b => a ≤ b)).length = k.choose 2
  rw [Finset.length_sort, Finset.card_univ, card_upperPair_eq_choose2]

theorem markLayerStepBits_spec {k p : ℕ} {S : Finset (Fin p)}
    (v : Fin p → UpperPair (Fin k) → ℤ)
    (k_u p_u w_col colTable sMask : List Bool)
    (hk : k_u.length = k) (hp : p_u.length = p)
    (hk_all : ∀ b ∈ k_u, b = true) (hp_all : ∀ b ∈ p_u, b = true)
    (hsMask : FinMaskRep S sMask)
    (hcol : ∀ (j : Fin p) (q : UpperPair (Fin k)) (idx_u : List Bool),
      idx_u.length = j.val * (k * k) + (q.val.1.val * k + q.val.2.val) →
      signedBitsVal (sliceAt (true :: w_col) colTable idx_u) = v j q) :
    FinMaskRep (S \ selectIntegralColumns (upperPairList k) S v)
      (markLayerStepBits k_u p_u w_col colTable sMask) := by
  let M : Matrix (UpperPair (Fin k)) ↥S ℤ := fun a c => v c.val a
  let is := upperPairList k
  let bs := layerColumns S
  have his_len : is.length = k.choose 2 := length_upperPairList_eq_choose2 k
  have hcap_M : ∀ Q : RankProfile (UpperPair (Fin k)) ↥S, (Q.minor M).det ≠ 0 → Q.size ≤ Fintype.card (UpperPair (Fin k)) := by
    intro Q hdet
    let Mq : Matrix (UpperPair (Fin k)) ↥S ℚ := M.map (Int.castRingHom ℚ)
    have hdetq : (Q.minor Mq).det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix (Q.minor M)).det ≠ 0
      rw [← RingHom.map_det]
      simp only [RingHom.coe_coe, eq_intCast]; exact Int.cast_ne_zero.mpr hdet
    have h := Matrix.rank_submatrix_le Mq Q.rows Q.cols
    change (Q.minor Mq).rank ≤ Mq.rank at h
    rw [Matrix.rank_of_det_ne_zero hdetq] at h
    exact (by simpa using h : Q.size ≤ Mq.rank).trans (Matrix.rank_le_card_height Mq)
  have hzero : ((RankProfile.empty (A := UpperPair (Fin k)) (B := ↥S)).minor M).det ≠ 0 := by
    simp [RankProfile.empty, RankProfile.minor]
  obtain ⟨Qfin, hQfin⟩ := RankProfile.search_exists M is bs (Fintype.card (UpperPair (Fin k))) is.length
    RankProfile.empty hzero hcap_M (by simp [RankProfile.empty, is, his_len, card_upperPair_eq_choose2])
  let fuel_u := true :: List.replicate (k_u.length.choose 2) true
  let cap := List.replicate (10 * fuel_u.length * (k_u.length + p_u.length + 1) + 40) true
  let stepF : List Bool → List Bool := selectColStepBits k_u p_u w_col colTable sMask
  have hst_len_le : ∀ (done : Bool) (Q : RankProfile (UpperPair (Fin k)) ↥S) (st : List Bool),
      ColSelStateRep done Q k_u p_u st → Q.size ≤ k.choose 2 → st.length ≤ cap.length := by
    intro done Q st hst hsz
    rcases hst with ⟨sz_u, rowA, rowB, cols, rfl, hQ⟩
    rw [packPair_length, packPair_length, packPair_length, packPair_length]
    rw [hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1]
    have hd_le : (if done then [true] else []).length ≤ 1 := by cases done <;> simp
    have hcap_eq : cap.length = 10 * (k.choose 2 + 1) * (k + p + 1) + 40 := by
      simp [cap, fuel_u, hk, hp]
    rw [hcap_eq]
    have h1 : Q.size * k ≤ (k.choose 2 + 1) * (k + p + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : Q.size * p ≤ (k.choose 2 + 1) * (k + p + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : Q.size ≤ (k.choose 2 + 1) * (k + p + 1) :=
      le_trans (by omega : Q.size ≤ k.choose 2 + 1) (Nat.le_mul_of_pos_right _ (by omega))
    have hmul : 10 * (k.choose 2 + 1) * (k + p + 1) = 10 * ((k.choose 2 + 1) * (k + p + 1)) := by ring
    omega
  -- Show by induction on f that stepF^[t] st stays within cap and reaches ColSelStateRep true Qfin at t = f + 1
  have hiter : ∀ (f : ℕ) (Q : RankProfile (UpperPair (Fin k)) ↥S) (st : List Bool),
      ColSelStateRep false Q k_u p_u st →
      (Q.minor M).det ≠ 0 →
      RankProfile.search M is bs f Q = some Qfin →
      (∀ t ≤ f + 1, (stepF^[t] st).length ≤ cap.length) ∧
      ColSelStateRep true Qfin k_u p_u (stepF^[f + 1] st) := by
    intro f
    induction f with
    | zero =>
      intro Q st hst hdet hsearch
      cases hnext : Q.next M is bs with
      | none =>
        have hQeq : Q = Qfin := by simpa [RankProfile.search, hnext] using hsearch
        subst hQeq
        have hstep := selectColStepBits_spec v k_u p_u w_col colTable sMask st hk hp hk_all hp_all hsMask hcol false Q hst
        dsimp only at hstep; rw [hnext] at hstep; dsimp only at hstep
        have hlen0 := hst_len_le false Q st hst (by rw [← card_upperPair_eq_choose2]; exact hcap_M Q hdet)
        have hlen1 := hst_len_le true Q (stepF st) hstep (by rw [← card_upperPair_eq_choose2]; exact hcap_M Q hdet)
        refine ⟨fun t ht => ?_, hstep⟩
        cases t with
        | zero => exact hlen0
        | succ t' =>
          have : t' = 0 := by omega
          subst this; exact hlen1
      | some z => simp [RankProfile.search, hnext] at hsearch
    | succ f ih =>
      intro Q st hst hdet hsearch
      have hlen0 := hst_len_le false Q st hst (by rw [← card_upperPair_eq_choose2]; exact hcap_M Q hdet)
      cases hnext : Q.next M is bs with
      | none =>
        have hQeq : Q = Qfin := by simpa [RankProfile.search, hnext] using hsearch
        subst hQeq
        have hstep := selectColStepBits_spec v k_u p_u w_col colTable sMask st hk hp hk_all hp_all hsMask hcol false Q hst
        dsimp only at hstep; rw [hnext] at hstep; dsimp only at hstep
        have hlen1 := hst_len_le true Q (stepF st) hstep (by rw [← card_upperPair_eq_choose2]; exact hcap_M Q hdet)
        have hfix : ∀ m, stepF^[m] (stepF st) = stepF st := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm]
            exact selectColStepBits_spec v k_u p_u w_col colTable sMask (stepF st) hk hp hk_all hp_all hsMask hcol true Q hstep
        refine ⟨fun t ht => ?_, ?_⟩
        · cases t with
          | zero => exact hlen0
          | succ t' => rw [Function.iterate_succ_apply, hfix t']; exact hlen1
        · rw [Function.iterate_succ_apply, hfix (f + 1)]; exact hstep
      | some z =>
        rcases z with ⟨q', c'⟩
        have hdet' : ((Q.extend q' c').minor M).det ≠ 0 := RankProfile.next_some M is bs Q hnext
        have hsearch' : RankProfile.search M is bs f (Q.extend q' c') = some Qfin := by
          simpa [RankProfile.search, hnext] using hsearch
        have hstep := selectColStepBits_spec v k_u p_u w_col colTable sMask st hk hp hk_all hp_all hsMask hcol false Q hst
        dsimp only at hstep; rw [hnext] at hstep; dsimp only at hstep
        rcases ih (Q.extend q' c') (stepF st) hstep hdet' hsearch' with ⟨hlen_ih, hfin_ih⟩
        refine ⟨fun t ht => ?_, ?_⟩
        · cases t with
          | zero => exact hlen0
          | succ t' => rw [Function.iterate_succ_apply]; exact hlen_ih t' (by omega)
        · rw [Function.iterate_succ_apply]; exact hfin_ih
  have hinit_rep : ColSelStateRep false (RankProfile.empty (A := UpperPair (Fin k)) (B := ↥S)) k_u p_u
      (packPair [] (packPair [] (packPair [] (packPair [] [])))) :=
    ⟨[], [], [], [], rfl, by refine ⟨rfl, by simp [RankProfile.empty], by simp [RankProfile.empty], by simp [RankProfile.empty], fun i => Fin.elim0 i⟩⟩
  rcases hiter is.length RankProfile.empty _ hinit_rep hzero hQfin with ⟨hlen_all, hfin_iter⟩
  have hfuel_len : fuel_u.length = is.length + 1 := by simp [fuel_u, his_len, hk]
  have hfixed := fixedLoop_const_eq_iterate cap (packPair [] (packPair [] (packPair [] (packPair [] [])))) stepF fuel_u
    (fun t ht => hlen_all t (by omega))
  rw [hfuel_len] at hfixed
  rw [← hfixed] at hfin_iter
  rcases hfin_iter with ⟨sz_u, rowA, rowB, cols, hfin_eq, hQrep⟩
  have hsel : selectIntegralColumns is S v = Finset.univ.image (fun i : Fin Qfin.size => (Qfin.cols i).val) := by
    unfold selectIntegralColumns
    rw [show RankProfile.search (fun a (p : ↥S) => v p.val a) is (layerColumns S) is.length RankProfile.empty = some Qfin from hQfin]
  unfold markLayerStepBits
  dsimp only
  rw [hfin_eq, hsel]
  simp only [unpackFst_packPair, unpackSnd_packPair]
  refine ⟨by rw [buildRow_length, hp], ?_⟩
  intro j j_u hj
  have hdep : ∀ a b : List Bool, a.length = b.length →
      (match boolAnd (nthBit sMask a) (boolNot (unpackFst (firstIdxAux (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) a) sz_u))) with
        | true :: _ => true | _ => false) =
      (match boolAnd (nthBit sMask b) (boolNot (unpackFst (firstIdxAux (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) b) sz_u))) with
        | true :: _ => true | _ => false) := by
    intro a b hab
    have h1 : nthBit sMask a = nthBit sMask b := by unfold nthBit; rw [hab]
    have h2 : (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) a) = (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) b) := by
      funext a_u; simp only [unaryEq_eq, hab]
    rw [h1, h2]
  change nthBit (buildRow (fun j_u => match boolAnd (nthBit sMask j_u) (boolNot (unpackFst (firstIdxAux (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) j_u) sz_u))) with | true :: _ => true | _ => false) p_u) j_u = _
  rw [nthBit_buildRow_eq _ p_u j_u hdep (by rw [hj, hp]; exact j.isLt)]
  rw [hsMask.2 j j_u hj]
  let pCol (m : ℕ) : Bool := if hm : m < Qfin.size then decide ((Qfin.cols ⟨m, hm⟩).val = j) else false
  have hf_col := firstIdxAux_spec (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) j_u) pCol sz_u
    (fun a_u ha => by
      have ha' : a_u.length < Qfin.size := by rw [hQrep.1] at ha; exact ha
      rw [unaryEq_eq, (hQrep.2.2.2.2 ⟨a_u.length, ha'⟩ a_u rfl).2.2, hj]
      dsimp only [pCol]; rw [dif_pos ha']
      by_cases heq : (Qfin.cols ⟨a_u.length, ha'⟩).val = j
      · rw [heq, if_pos rfl]; simp
      · have hne : (Qfin.cols ⟨a_u.length, ha'⟩).val.val ≠ j.val := fun h => heq (Fin.ext h)
        rw [if_neg hne]; simp [heq])
  by_cases hjS : j ∈ S
  · rw [if_pos hjS]
    cases hfc : (List.finRange sz_u.length).find? (fun i => pCol i.val) with
    | none =>
      rw [hfc] at hf_col
      rw [hf_col]
      have hnotP : j ∉ Finset.univ.image (fun i : Fin Qfin.size => (Qfin.cols i).val) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have := (finRange_find?_eq_none_iff (fun j => pCol j.val)).mp hfc ⟨i.val, by rw [hQrep.1]; exact i.isLt⟩
        dsimp only [pCol] at this
        rw [dif_pos i.isLt] at this
        simp [hi] at this
      simp [hjS, hnotP, boolNot, boolAnd]
    | some i =>
      rw [hfc] at hf_col
      rw [hf_col.1]
      have hi_ok := List.find?_some (p := fun i : Fin sz_u.length => pCol i.val) hfc
      have hi_lt : i.val < Qfin.size := by rw [← hQrep.1]; exact i.isLt
      dsimp only [pCol] at hi_ok; rw [dif_pos hi_lt] at hi_ok
      have hinP : j ∈ Finset.univ.image (fun i : Fin Qfin.size => (Qfin.cols i).val) :=
        Finset.mem_image.mpr ⟨⟨i.val, hi_lt⟩, Finset.mem_univ _, by simpa using hi_ok⟩
      simp [hinP, boolNot, boolAnd]
  · simp [hjS, boolNot, boolAnd]

/-! ## 3. `reducePairBits_spec` -/

private theorem vertices_ordered {k n : ℕ} (x y : Vertex k n) :
    (EdgeListGraph.vertices k n).idxOf x < (EdgeListGraph.vertices k n).idxOf y ↔
      (finSumFinEquiv x).val < (finSumFinEquiv y).val := by
  have hget : ∀ i : Fin (k + n), (EdgeListGraph.vertices k n)[i.val]'(by simp [EdgeListGraph.vertices]) = finSumFinEquiv.symm i := by
    intro i
    unfold EdgeListGraph.vertices
    by_cases hi : i.val < k
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      symm; rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]
      symm; rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]; omega
  have hidx : ∀ v : Vertex k n, (EdgeListGraph.vertices k n).idxOf v = (finSumFinEquiv v).val := by
    intro v
    have hnd : (EdgeListGraph.vertices k n).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      have hi' : i.val < k + n := by simpa [EdgeListGraph.vertices] using i.isLt
      have hj' : j.val < k + n := by simpa [EdgeListGraph.vertices] using j.isLt
      have h1 := hget ⟨i.val, hi'⟩
      have h2 := hget ⟨j.val, hj'⟩
      have hsymm : finSumFinEquiv.symm ⟨i.val, hi'⟩ = finSumFinEquiv.symm ⟨j.val, hj'⟩ := by
        rw [← h1, ← h2]; exact heq
      have hval : i.val = j.val := congrArg (Fin.val : Fin (k + n) → ℕ) (finSumFinEquiv.symm.injective hsymm)
      exact Fin.ext hval
    have h1 := hget (finSumFinEquiv v)
    rw [Equiv.symm_apply_apply] at h1
    have h2 := nodup_idxOf_getElem (EdgeListGraph.vertices k n) hnd (finSumFinEquiv v).val (by simp [EdgeListGraph.vertices])
    rw [h1] at h2
    exact h2
  rw [hidx x, hidx y]

theorem reducePairBits_spec {k n : ℕ} (G : EdgeListGraph k n)
    (k_u n_u adj u_u v_u : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (u v : Fin n) (hu : u_u.length = u.val) (hv : v_u.length = v.val) :
    ∃ n'_u adj',
      reducePairBits k_u n_u adj u_u v_u = packPair n'_u adj' ∧
      n'_u.length = (reducePair G u v).1 ∧
      RandomizedRestoration.AdjRep (reducePair G u v).2 adj' := by
  let vTot := k_u ++ n_u
  have hvTot : vTot.length = k + n := by simp [vTot, hk, hn]
  let ku := k_u ++ u_u
  let kv := k_u ++ v_u
  have hku : ku.length = (finSumFinEquiv (Sum.inr u : Vertex k n)).val := by simp [ku, finSumFinEquiv, hk, hu]
  have hkv : kv.length = (finSumFinEquiv (Sum.inr v : Vertex k n)).val := by simp [kv, finSumFinEquiv, hk, hv]
  let isCross (x_u y_u : List Bool) : List Bool :=
    let neq := boolAnd (boolAnd (boolNot (unaryEq x_u ku)) (boolNot (unaryEq x_u kv)))
      (boolAnd (boolAnd (boolNot (unaryEq y_u ku)) (boolNot (unaryEq y_u kv))) (boolNot (unaryEq x_u y_u)))
    let path1 := boolAnd (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ ku))
      (nthBit adj (List.replicate (kv.length * vTot.length) true ++ y_u))
    let path2 := boolAnd (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ kv))
      (nthBit adj (List.replicate (ku.length * vTot.length) true ++ y_u))
    boolAnd (boolAnd neq (boolOr path1 path2))
      (boolNot (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ y_u)))
  have hisCross_eq : ∀ (x y : Vertex k n) (x_u y_u : List Bool),
      x_u.length = (finSumFinEquiv x).val → y_u.length = (finSumFinEquiv y).val →
      isCross x_u y_u =
        if (crossBool G (.inr u) (.inr v) x y && !G.adjacent x y) = true then [true] else [] := by
    intro x y x_u y_u hx hy
    dsimp only [isCross]
    have hxy := hadj.2 (finSumFinEquiv x) (finSumFinEquiv y) (List.replicate (x_u.length * vTot.length) true ++ y_u)
      (by simp [hx, hy, hvTot])
    have hxu := hadj.2 (finSumFinEquiv x) (finSumFinEquiv (.inr u)) (List.replicate (x_u.length * vTot.length) true ++ ku)
      (by simp [hx, hku, hvTot])
    have hxv := hadj.2 (finSumFinEquiv x) (finSumFinEquiv (.inr v)) (List.replicate (x_u.length * vTot.length) true ++ kv)
      (by simp [hx, hkv, hvTot])
    have huy := hadj.2 (finSumFinEquiv (.inr u)) (finSumFinEquiv y) (List.replicate (ku.length * vTot.length) true ++ y_u)
      (by simp [hku, hy, hvTot])
    have hvy := hadj.2 (finSumFinEquiv (.inr v)) (finSumFinEquiv y) (List.replicate (kv.length * vTot.length) true ++ y_u)
      (by simp [hkv, hy, hvTot])
    simp only [Equiv.symm_apply_apply] at hxy hxu hxv huy hvy
    rw [hxy, hxu, hxv, huy, hvy]
    rw [unaryEq_eq, unaryEq_eq, unaryEq_eq, unaryEq_eq, unaryEq_eq, hx, hy, hku, hkv]
    have hfin_eq : ∀ a b : Vertex k n, (finSumFinEquiv a).val = (finSumFinEquiv b).val ↔ a = b :=
      fun a b => ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
    simp only [hfin_eq]
    simp only [boolNot_ite, boolAnd_ite, boolOr_ite]
    have hiff : (((x ≠ .inr u ∧ x ≠ .inr v) ∧ ((y ≠ .inr u ∧ y ≠ .inr v) ∧ x ≠ y)) ∧
        ((G.adjacent x (.inr u) = true ∧ G.adjacent (.inr v) y = true) ∨
          (G.adjacent x (.inr v) = true ∧ G.adjacent (.inr u) y = true))) ∧
        ¬G.adjacent x y = true ↔
        (crossBool G (.inr u) (.inr v) x y && !G.adjacent x y) = true := by
      unfold crossBool; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, and_assoc]
    simp only [hiff]
  unfold reducePairBits reducePair
  dsimp only
  let pred : EdgeListGraph.Edge k n → Bool := fun e => crossBool G (.inr u) (.inr v) e.1 e.2 && !G.adjacent e.1 e.2
  let pY (mx my : ℕ) : Bool :=
    if h : mx < k + n ∧ my < k + n then pred (finSumFinEquiv.symm ⟨mx, h.1⟩, finSumFinEquiv.symm ⟨my, h.2⟩) else false
  let pX (mx : ℕ) : Bool := ((List.finRange (k + n)).find? (fun j => pY mx j.val)).isSome
  have hpY_match : ∀ x_u (hx : x_u.length < k + n) (y_u : List Bool) (hy : y_u.length < k + n),
      (match isCross x_u y_u with | true :: _ => true | _ => false) = pY x_u.length y_u.length := by
    intro x_u hx y_u hy
    have h1 := hisCross_eq (finSumFinEquiv.symm ⟨x_u.length, hx⟩) (finSumFinEquiv.symm ⟨y_u.length, hy⟩) x_u y_u
      (by simp) (by simp)
    rw [h1]
    dsimp only [pY, pred]; rw [dif_pos ⟨hx, hy⟩]
    cases (crossBool G (.inr u) (.inr v) (finSumFinEquiv.symm ⟨x_u.length, hx⟩) (finSumFinEquiv.symm ⟨y_u.length, hy⟩) &&
      !G.adjacent (finSumFinEquiv.symm ⟨x_u.length, hx⟩) (finSumFinEquiv.symm ⟨y_u.length, hy⟩)) <;> rfl
  have hpX_match : ∀ x_u (hx : x_u.length < k + n),
      (match unpackFst (firstIdxAux (fun y_u => isCross x_u y_u) vTot) with | true :: _ => true | _ => false) = pX x_u.length := by
    intro x_u hx
    have hfY := firstIdxAux_spec_eq (fun y_u => isCross x_u y_u) (pY x_u.length) vTot hvTot
      (fun y_u hy => hpY_match x_u hx y_u hy)
    dsimp only [pX]
    cases hfy : (List.finRange (k + n)).find? (fun j => pY x_u.length j.val) with
    | none => rw [hfy] at hfY; rw [hfY]; rfl
    | some j => rw [hfy] at hfY; rw [hfY.1]; rfl
  have hfX := firstIdxAux_spec_eq (fun x_u => unpackFst (firstIdxAux (fun y_u => isCross x_u y_u) vTot)) pX vTot hvTot hpX_match
  have hloop_find : ∀ (l : List (EdgeListGraph.Edge k n)), (firstSuccess pred l).value = l.find? pred := by
    intro l; induction l with
    | nil => rfl
    | cons e es ih => unfold firstSuccess; cases hp : pred e <;> simp [firstSuccess, hp, ih]
  cases hfx : (List.finRange (k + n)).find? (fun i => pX i.val) with
  | some ix =>
    rw [hfx] at hfX
    rcases (finRange_find?_eq_some_iff (fun j => pX j.val) ix).mp hfx with ⟨hix_ok, hix_min⟩
    let ax := unpackSnd (firstIdxAux (fun x_u => unpackFst (firstIdxAux (fun y_u => isCross x_u y_u) vTot)) vTot)
    have hax_len : ax.length = ix.val := hfX.2
    have hfY := firstIdxAux_spec_eq (fun y_u => isCross ax y_u) (pY ix.val) vTot hvTot
      (fun y_u hy => by rw [← hax_len]; exact hpY_match ax (by rw [hax_len]; exact ix.isLt) y_u hy)
    cases hfy : (List.finRange (k + n)).find? (fun j => pY ix.val j.val) with
    | none => dsimp only [pX] at hix_ok; rw [hfy] at hix_ok; exact Bool.noConfusion hix_ok
    | some iy =>
      rw [hfy] at hfY
      rcases (finRange_find?_eq_some_iff (fun j => pY ix.val j.val) iy).mp hfy with ⟨hiy_ok, hiy_min⟩
      let ay := unpackSnd (firstIdxAux (fun y_u => isCross ax y_u) vTot)
      have hay_len : ay.length = iy.val := hfY.2
      let ex : Vertex k n := finSumFinEquiv.symm ix
      let ey : Vertex k n := finSumFinEquiv.symm iy
      have hpred_xy : pred (ex, ey) = true := by
        dsimp only [pY] at hiy_ok; rw [dif_pos ⟨ix.isLt, iy.isLt⟩] at hiy_ok; exact hiy_ok
      have hmiss : missingCrossEdge G u v = some (ex, ey) := by
        unfold missingCrossEdge
        rw [hloop_find]
        unfold EdgeListGraph.edgeCandidates
        apply list_find?_flatMap_eq_some (EdgeListGraph.vertices k n) (EdgeListGraph.vertices k n) (fun x y => pred (x, y))
          ex ey (EdgeListGraph.mem_vertices ex) (EdgeListGraph.mem_vertices ey) hpred_xy
        · intro x' _ hltx y' _
          rw [vertices_ordered] at hltx
          simp only [ex, Equiv.apply_symm_apply] at hltx
          by_contra hne
          have ht : pred (x', y') = true := by cases h : pred (x', y') <;> simp_all
          have hpY' : pY (finSumFinEquiv x').val (finSumFinEquiv y').val = true := by
            dsimp only [pY]; rw [dif_pos ⟨(finSumFinEquiv x').isLt, (finSumFinEquiv y').isLt⟩]
            simpa using ht
          have hpX' : pX (finSumFinEquiv x').val = true :=
            finRange_find?_isSome_of_true (fun j => pY (finSumFinEquiv x').val j.val) (finSumFinEquiv y') hpY'
          have := hix_min (finSumFinEquiv x') hltx; rw [hpX'] at this; exact Bool.noConfusion this
        · intro y' _ hlty
          rw [vertices_ordered] at hlty
          simp only [ey, Equiv.apply_symm_apply] at hlty
          by_contra hne
          have ht : pred (ex, y') = true := by cases h : pred (ex, y') <;> simp_all
          have hpY' : pY ix.val (finSumFinEquiv y').val = true := by
            dsimp only [pY]; rw [dif_pos ⟨ix.isLt, (finSumFinEquiv y').isLt⟩]
            simpa [ex] using ht
          have := hiy_min (finSumFinEquiv y') hlty; rw [hpY'] at this; exact Bool.noConfusion this
      rw [hmiss, hfX.1, iteBits_true]
      refine ⟨n_u, _, rfl, hn, ?_⟩
      have hne_xy : ex ≠ ey := (missingCrossEdge_some G u v (ex, ey) hmiss).1.2.2.1
      let rowFn (x_u : List Bool) : List Bool :=
        buildRow (fun y_u =>
          let isNew := boolOr (boolAnd (unaryEq x_u ax) (unaryEq y_u ay))
            (boolAnd (unaryEq x_u ay) (unaryEq y_u ax))
          match boolOr (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ y_u)) isNew with
          | true :: _ => true | _ => false) vTot
      have hrow_len : ∀ x_u, (rowFn x_u).length = vTot.length := fun _ => buildRow_length _ _
      have hrow_congr : ∀ x1 x2, x1.length = x2.length → rowFn x1 = rowFn x2 := by
        intro x1 x2 hx; dsimp only [rowFn]
        apply congrArg (fun f => buildRow f vTot); funext y_u
        have : nthBit adj (List.replicate (x1.length * vTot.length) true ++ y_u) =
            nthBit adj (List.replicate (x2.length * vTot.length) true ++ y_u) := by unfold nthBit; simp [hx]
        simp only [unaryEq_eq, hx, this]
      refine ⟨by change (concatRows rowFn vTot).length = (k + n) * (k + n); rw [concatRows_length_of_lt _ vTot (fun x _ => hrow_len x), hvTot], ?_⟩
      intro i j idx_u hidx
      have hbit := nthBit_concatRows_eq vTot rowFn vTot hrow_len hrow_congr i.val j.val idx_u
        (by rw [hvTot]; exact i.isLt) (by rw [hvTot]; exact j.isLt) (by rw [hvTot]; exact hidx)
      change nthBit (concatRows rowFn vTot) idx_u = _
      rw [hbit]
      dsimp only [rowFn]
      rw [nthBit_buildRow_eq _ vTot (List.replicate j.val true)
        (fun a b hab => by rw [nthBit_len_inv adj (List.replicate ((List.replicate i.val true).length * vTot.length) true ++ a) (List.replicate ((List.replicate i.val true).length * vTot.length) true ++ b) (by simp [hab])]; simp only [unaryEq_eq, hab])
        (by rw [List.length_replicate, hvTot]; exact j.isLt)]
      have h1 := hadj.2 i j (List.replicate (i.val * vTot.length) true ++ List.replicate j.val true) (by simp [hvTot])
      rw [List.length_replicate, h1]
      have hadd_adj : (G.addEdge (ex, ey)).adjacent (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = true ↔
          G.adjacent (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = true ∨
          (i.val = ix.val ∧ j.val = iy.val) ∨ (i.val = iy.val ∧ j.val = ix.val) := by
        rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, EdgeListGraph.toGraph_addEdge]
        simp only [SimpleGraph.sup_adj, SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq]
        have hsym : ∀ a b : Fin (k + n), finSumFinEquiv.symm a = finSumFinEquiv.symm b ↔ a.val = b.val := fun a b =>
          ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => congrArg finSumFinEquiv.symm (Fin.ext h)⟩
        simp only [ex, ey, hsym]
        constructor
        · rintro (h | ⟨h1 | h1, _⟩) <;> tauto
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl h
          · right; exact ⟨Or.inl ⟨h1, h2⟩, fun heq => hne_xy (congrArg finSumFinEquiv.symm (Fin.ext (by have := (hsym i j).mp heq; omega)))⟩
          · right; exact ⟨Or.inr ⟨h1, h2⟩, fun heq => hne_xy (congrArg finSumFinEquiv.symm (Fin.ext (by have := (hsym i j).mp heq; omega)))⟩
      simp only [unaryEq_eq, List.length_replicate, hax_len, hay_len, boolAnd_ite, boolOr_ite, hadd_adj]
      by_cases h : G.adjacent (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = true ∨
          (i.val = ix.val ∧ j.val = iy.val) ∨ (i.val = iy.val ∧ j.val = ix.val)
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; rfl
  | none =>
    rw [hfx] at hfX
    have hnoneX := (finRange_find?_eq_none_iff (fun j => pX j.val)).mp hfx
    have hmiss : missingCrossEdge G u v = none := by
      unfold missingCrossEdge
      rw [hloop_find, List.find?_eq_none]
      intro e _
      by_contra hne
      have ht : pred e = true := by cases h : pred e <;> simp_all
      have hpY' : pY (finSumFinEquiv e.1).val (finSumFinEquiv e.2).val = true := by
        dsimp only [pY]; rw [dif_pos ⟨(finSumFinEquiv e.1).isLt, (finSumFinEquiv e.2).isLt⟩]; simpa using ht
      have hpX' : pX (finSumFinEquiv e.1).val = true :=
        finRange_find?_isSome_of_true (fun j => pY (finSumFinEquiv e.1).val j.val) (finSumFinEquiv e.2) hpY'
      have := hnoneX (finSumFinEquiv e.1); rw [hpX'] at this; exact Bool.noConfusion this
    rw [hmiss, hfX, iteBits_false]
    let keepMask := buildRow (fun i_u =>
      match boolAnd (boolNot (unaryEq i_u u_u)) (boolNot (unaryEq i_u v_u)) with
      | true :: _ => true | _ => false) n_u
    let S0 : Finset (Vertex 0 n) := (pairKeep u v).map ⟨Sum.inr, Sum.inr_injective⟩
    have hS0_card : S0.card = (pairKeep u v).card := Finset.card_map _
    have hMask0 : MaskRep S0 keepMask := by
      refine ⟨by rw [buildRow_length, hn, zero_add], ?_⟩
      intro x x_u hx
      dsimp only [keepMask]
      rw [nthBit_buildRow_eq _ n_u x_u (fun a b hab => by simp only [unaryEq_eq, hab]) (by rw [hx, hn]; omega)]
      have hmem : finSumFinEquiv.symm x ∈ S0 ↔ x.val ≠ u.val ∧ x.val ≠ v.val := by
        have hx_eq : (finSumFinEquiv.symm x : Vertex 0 n) = Sum.inr ⟨x.val, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]
        rw [hx_eq]
        simp [S0, pairKeep, Fin.ext_iff, and_comm]
      simp only [unaryEq_eq, hx, hu, hv, boolNot_ite, boolAnd_ite, hmem]
      by_cases h : x.val ≠ u.val ∧ x.val ≠ v.val <;> simp [h]
    have hn'_len : (countTrue keepMask).length = (pairKeep u v).card := by
      rw [MaskRep_countTrue hMask0, hS0_card]
    let n'_u := countTrue keepMask
    let v'_u := k_u ++ n'_u
    have hv'_len : v'_u.length = k + (pairKeep u v).card := by dsimp only [v'_u]; rw [List.length_append, hk, hn'_len]
    have hkeep_emb : ∀ (idx : Fin (pairKeep u v).card) (idx_u : List Bool), idx_u.length = idx.val →
        (maskNthActive n_u keepMask idx_u).length = ((pairKeep u v).orderEmbOfFin rfl idx).val := by
      intro idx idx_u hidx
      letI ord0 : LinearOrder (Vertex 0 n) := vertexOrder 0 n
      have h1 := maskNthActive_eq (k := 0) (n := n) (S := S0) (v_u := n_u) (mask := keepMask) (i_u := idx_u)
        (by simp [hn]) hMask0 ⟨idx.val, by rw [hS0_card]; exact idx.isLt⟩ hidx
      rw [h1]
      let f : Fin (pairKeep u v).card → Fin n := fun t =>
        ((finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)) (@activeEmbedding _ ord0 S0 ⟨t.val, by rw [hS0_card]; exact t.isLt⟩)).cast (zero_add n)
      have hf_mono : StrictMono f := by
        intro a b hab
        have hlt : ord0.lt ((@Finset.orderEmbOfFin _ ord0 S0 _ rfl) ⟨a.val, by rw [hS0_card]; exact a.isLt⟩)
            ((@Finset.orderEmbOfFin _ ord0 S0 _ rfl) ⟨b.val, by rw [hS0_card]; exact b.isLt⟩) :=
          @OrderEmbedding.strictMono (Fin S0.card) (Vertex 0 n) _ ord0.toPreorder (@Finset.orderEmbOfFin _ ord0 S0 _ rfl)
            ⟨a.val, by rw [hS0_card]; exact a.isLt⟩ ⟨b.val, by rw [hS0_card]; exact b.isLt⟩ hab
        change (f a).val < (f b).val
        exact hlt
      have hf_mem : ∀ t, f t ∈ pairKeep u v := by
        intro t
        have hmem := (@Finset.orderIsoOfFin _ ord0 S0 _ rfl ⟨t.val, by rw [hS0_card]; exact t.isLt⟩).prop
        rcases Finset.mem_map.mp hmem with ⟨z, hz, hzeq⟩
        have hf_eq : f t = z := by
          apply Fin.ext; dsimp only [f, Fin.val_cast]
          have hact : @activeEmbedding _ ord0 S0 ⟨t.val, by rw [hS0_card]; exact t.isLt⟩ = Sum.inr z := hzeq.symm
          rw [hact]; simp [finSumFinEquiv]
        rw [hf_eq]; exact hz
      have huniq : f = (pairKeep u v).orderEmbOfFin rfl :=
        Finset.orderEmbOfFin_unique (s := pairKeep u v) rfl hf_mem hf_mono
      have hval := congrArg (fun g : Fin (pairKeep u v).card → Fin n => (g idx).val) huniq
      exact hval
    refine ⟨n'_u, _, rfl, hn'_len, ?_⟩
    let keepToOrig (z_u : List Bool) : List Bool :=
      iteBits (unaryLt z_u k_u) z_u (k_u ++ maskNthActive n_u keepMask (z_u.drop k_u.length))
    have hkeepToOrig : ∀ (z : Fin (k + (pairKeep u v).card)) (z_u : List Bool), z_u.length = z.val →
        (keepToOrig z_u).length = (finSumFinEquiv (keepMap k (pairKeep u v) (finSumFinEquiv.symm z))).val := by
      intro z z_u hz
      dsimp only [keepToOrig]
      rw [unaryLt_eq, hz, hk]
      by_cases hzk : z.val < k
      · rw [if_pos hzk, iteBits_true, hz]
        have hz_eq : (finSumFinEquiv.symm z : Vertex k (pairKeep u v).card) = Sum.inl ⟨z.val, hzk⟩ := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]
        rw [hz_eq]; simp [keepMap, keepEquiv, keptEmbedding, finSumFinEquiv]; rfl
      · rw [if_neg hzk, iteBits_false]
        have hz_eq : (finSumFinEquiv.symm z : Vertex k (pairKeep u v).card) = Sum.inr ⟨z.val - k, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; apply Fin.ext; simp [finSumFinEquiv]; omega
        rw [hz_eq, List.length_append, hk, hkeep_emb ⟨z.val - k, by omega⟩ (z_u.drop k) (by rw [List.length_drop, hz])]
        dsimp only [keepMap, keepEquiv, keptEmbedding, Equiv.sumCongr_apply, Sum.map_inr, Equiv.toFun_as_coe, Function.Embedding.coeFn_mk]
        simp only [finSumFinEquiv, Equiv.coe_fn_mk, Fin.coe_natAdd]; rfl
    have hkeepToOrig_len : ∀ a b : List Bool, a.length = b.length → (keepToOrig a).length = (keepToOrig b).length := by
      intro a b hab
      dsimp only [keepToOrig]
      rw [unaryLt_eq, unaryLt_eq, hab]
      by_cases hlt : b.length < k_u.length
      · rw [if_pos hlt, iteBits_true, iteBits_true, hab]
      · rw [if_neg hlt, iteBits_false, iteBits_false]
        have hd : (a.drop k_u.length).length = (b.drop k_u.length).length := by simp [List.length_drop, hab]
        have hm : maskNthActive n_u keepMask (a.drop k_u.length) = maskNthActive n_u keepMask (b.drop k_u.length) := by
          unfold maskNthActive; simp only [unaryEq_eq, hd]
        rw [hm]
    let rowFn (x_u : List Bool) : List Bool :=
      buildRow (fun y_u =>
        let ox := keepToOrig x_u; let oy := keepToOrig y_u
        match nthBit adj (List.replicate (ox.length * vTot.length) true ++ oy) with
        | true :: _ => true | _ => false) v'_u
    have hrow_len : ∀ x_u, (rowFn x_u).length = v'_u.length := fun _ => buildRow_length _ _
    have hrow_congr : ∀ x1 x2, x1.length = x2.length → rowFn x1 = rowFn x2 := by
      intro x1 x2 hx; dsimp only [rowFn]
      have hox := hkeepToOrig_len x1 x2 hx
      apply congrArg (fun f => buildRow f v'_u); funext y_u
      have : nthBit adj (List.replicate ((keepToOrig x1).length * vTot.length) true ++ keepToOrig y_u) =
          nthBit adj (List.replicate ((keepToOrig x2).length * vTot.length) true ++ keepToOrig y_u) := by
        unfold nthBit; simp [hox]
      rw [this]
    refine ⟨by change (concatRows rowFn v'_u).length = (k + (pairKeep u v).card) * (k + (pairKeep u v).card); rw [concatRows_length_of_lt _ v'_u (fun x _ => hrow_len x), hv'_len], ?_⟩
    intro i j idx_u hidx
    have hbit := nthBit_concatRows_eq v'_u rowFn v'_u hrow_len hrow_congr i.val j.val idx_u
      (by rw [hv'_len]; exact i.isLt) (by rw [hv'_len]; exact j.isLt) (by rw [hv'_len]; exact hidx)
    change nthBit (concatRows rowFn v'_u) idx_u = _
    rw [hbit]
    dsimp only [rowFn]
    rw [nthBit_buildRow_eq _ v'_u (List.replicate j.val true)
      (fun a b hab => by rw [nthBit_len_inv adj (List.replicate ((keepToOrig (List.replicate i.val true)).length * vTot.length) true ++ keepToOrig a) (List.replicate ((keepToOrig (List.replicate i.val true)).length * vTot.length) true ++ keepToOrig b) (by simp [hkeepToOrig_len a b hab])])
      (by rw [List.length_replicate, hv'_len]; exact j.isLt)]
    have hox := hkeepToOrig i (List.replicate i.val true) List.length_replicate
    have hoy := hkeepToOrig j (List.replicate j.val true) List.length_replicate
    have h1 := hadj.2 (finSumFinEquiv (keepMap k (pairKeep u v) (finSumFinEquiv.symm i)))
      (finSumFinEquiv (keepMap k (pairKeep u v) (finSumFinEquiv.symm j)))
      (List.replicate ((keepToOrig (List.replicate i.val true)).length * vTot.length) true ++ keepToOrig (List.replicate j.val true))
      (by simp [hox, hoy, hvTot])
    simp only [Equiv.symm_apply_apply] at h1
    rw [h1]
    have hdel_adj : (deleteInternalPair G u v).adjacent (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = true ↔
        G.adjacent (keepMap k (pairKeep u v) (finSumFinEquiv.symm i)) (keepMap k (pairKeep u v) (finSumFinEquiv.symm j)) = true := by
      rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, deleteInternalPair, restrictInternal_toGraph]
      rfl
    by_cases hG : G.adjacent (keepMap k (pairKeep u v) (finSumFinEquiv.symm i)) (keepMap k (pairKeep u v) (finSumFinEquiv.symm j)) = true
    · rw [if_pos hG, if_pos (hdel_adj.mpr hG)]; rfl
    · rw [if_neg hG, if_neg (mt hdel_adj.mp hG)]; rfl

/-! ## 4. `cloneMarkAndReduceBits_spec` -/

theorem cloneMarkAndReduceBits_spec {k n p r d : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u r_u d_u adj pairF pairT zTape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = r) (hd : d_u.length = d)
    (hk_all : ∀ b ∈ k_u, b = true) (hp_all : ∀ b ∈ p_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (zSeed : Seed (((k + n) + p * 2) * ((k + n) + p * 2) * d))
    (hzTape : ∀ idx : Fin (((k + n) + p * 2) * ((k + n) + p * 2) * d), zTape[idx.val]?.getD false = zSeed idx) :
    let v := (evaluatedIntegralCloneColumns G pair (drawCloneEdges k n p d zSeed)).2
    let res := (selectIntegralUnmarked (upperPairList k) v (2 * k * (k - 2) + r) Finset.univ).map
      (fun j => reducePair G (pair (j, false)) (pair (j, true)))
    match res with
    | none => cloneMarkAndReduceBits k_u n_u p_u r_u d_u adj pairF pairT zTape = packPair [] (packPair [] [])
    | some H => ∃ n'_u adj',
        cloneMarkAndReduceBits k_u n_u p_u r_u d_u adj pairF pairT zTape = packPair [true] (packPair n'_u adj') ∧
        n'_u.length = H.1 ∧
        RandomizedRestoration.AdjRep H.2 adj' := by
  intro v res
  have hp : p_u.length = p := hpair.2.1
  let w_in := true :: true :: d_u
  let w_B := birdWidthUnary (true :: n_u) w_in
  let w_col := w_B ++ w_B ++ [true, true]
  let colTable := buildCloneColTableBits k_u n_u p_u d_u w_col adj pairF pairT zTape
  have hcol := buildCloneColTableBits_spec G pair k_u n_u p_u d_u adj pairF pairT zTape hk hn hd hadj hpair zSeed hzTape
  let pick : Finset (Fin p) → Finset (Fin p) := fun S => selectIntegralColumns (upperPairList k) S v
  let stepM : List Bool → List Bool := markLayerStepBits k_u p_u w_col colTable
  have hR_len : (List.replicate (2 * k_u.length * k_u.tail.tail.length) true ++ r_u).length = 2 * k * (k - 2) + r := by
    simp only [List.length_append, List.length_replicate, List.length_tail, hk, hr]
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub]
  have hiter : ∀ (R : ℕ) (S : Finset (Fin p)) (sMask : List Bool),
      FinMaskRep S sMask →
      FinMaskRep (S \ markLayers pick R S) (stepM^[R] sMask) := by
    intro R
    induction R with
    | zero =>
      intro S sMask hsM
      simpa [markLayers] using hsM
    | succ R ih =>
      intro S sMask hsM
      rw [Function.iterate_succ_apply]
      have hstep := markLayerStepBits_spec v k_u p_u w_col colTable sMask hk hp hk_all hp_all hsM hcol
      have hih := ih (S \ pick S) (stepM sMask) hstep
      have hset : (S \ pick S) \ markLayers pick R (S \ pick S) = S \ markLayers pick (R + 1) S := by
        ext x; simp [markLayers]; tauto
      rwa [hset] at hih
  have hinitMask : FinMaskRep (Finset.univ : Finset (Fin p)) (List.replicate p_u.length true) := by
    refine ⟨by simp [hp], fun j j_u hj => ?_⟩
    unfold nthBit
    have hj_lt : j_u.length < (List.replicate p_u.length true).length := by rw [List.length_replicate, hp, hj]; exact j.isLt
    rw [List.drop_eq_getElem_cons hj_lt, List.getElem_replicate]
    simp
  have hfixed := fixedLoop_const_eq_iterate (true :: p_u) (List.replicate p_u.length true) stepM
    (List.replicate (2 * k_u.length * k_u.tail.tail.length) true ++ r_u)
    (fun t _ => by
      have ht := hiter t Finset.univ (List.replicate p_u.length true) hinitMask
      rw [ht.1, List.length_cons, hp]; omega)
  have hrem : FinMaskRep (Finset.univ \ markLayers pick (2 * k * (k - 2) + r) Finset.univ)
      (fixedLoop (true :: p_u) (List.replicate p_u.length true) (fun _ sm => stepM sm)
        (List.replicate (2 * k_u.length * k_u.tail.tail.length) true ++ r_u)) := by
    rw [hfixed, hR_len]
    exact hiter (2 * k * (k - 2) + r) Finset.univ (List.replicate p_u.length true) hinitMask
  let U := Finset.univ \ markLayers pick (2 * k * (k - 2) + r) Finset.univ
  unfold cloneMarkAndReduceBits; dsimp only
  let remMask := fixedLoop (true :: p_u) (List.replicate p_u.length true)
    (fun _ sm => markLayerStepBits k_u p_u w_col colTable sm)
    (List.replicate (2 * k_u.length * k_u.tail.tail.length) true ++ r_u)
  let pU (m : ℕ) : Bool := if hm : m < p then decide (⟨m, hm⟩ ∈ U) else false
  have hfound := firstIdxAux_spec_eq (fun j_u => nthBit remMask j_u) pU p_u hp
    (fun j_u hj => by
      have hbit := hrem.2 ⟨j_u.length, hj⟩ j_u rfl
      change nthBit (fixedLoop (true :: p_u) (List.replicate p_u.length true) (fun _ sm => stepM sm) _) j_u = _ at hbit
      change (match nthBit (fixedLoop (true :: p_u) (List.replicate p_u.length true) (fun _ sm => stepM sm) _) j_u with | true :: _ => true | _ => false) = _
      rw [hbit]
      dsimp only [pU]; rw [dif_pos hj]
      by_cases hm : ⟨j_u.length, hj⟩ ∈ U
      · rw [if_pos hm]; simp [hm]
      · rw [if_neg hm]; simp [hm])
  by_cases hU : U.Nonempty
  · have hmin_mem : U.min' hU ∈ U := Finset.min'_mem U hU
    have hfindU : (List.finRange p).find? (fun j => pU j.val) = some (U.min' hU) := by
      rw [finRange_find?_eq_some_iff]
      refine ⟨by dsimp only [pU]; rw [dif_pos (U.min' hU).isLt]; simp [hmin_mem], fun j hj => ?_⟩
      dsimp only [pU]; rw [dif_pos j.isLt]
      have hnot : j ∉ U := fun hmem => not_lt_of_ge (Finset.min'_le U j hmem) hj
      simp [hnot]
    rw [hfindU] at hfound
    have hres : res = some (reducePair G (pair (U.min' hU, false)) (pair (U.min' hU, true))) := by
      dsimp only [res, selectIntegralUnmarked]
      rw [dif_pos hU]; rfl
    rw [hres, hfound.1, iteBits_true]
    have hpf := (hpair.2.2 (U.min' hU) _ hfound.2).1
    have hpt := (hpair.2.2 (U.min' hU) _ hfound.2).2
    rcases reducePairBits_spec G k_u n_u adj
        (readPaddedIdx n_u pairF (unpackSnd (firstIdxAux (fun j_u => nthBit remMask j_u) p_u)))
        (readPaddedIdx n_u pairT (unpackSnd (firstIdxAux (fun j_u => nthBit remMask j_u) p_u)))
        hk hn hadj (pair (U.min' hU, false)) (pair (U.min' hU, true)) hpf hpt with
      ⟨n'_u, adj', hred_eq, hn'_eq, hadj'⟩
    exact ⟨n'_u, adj', by rw [hred_eq], hn'_eq, hadj'⟩
  · have hfindU : (List.finRange p).find? (fun j => pU j.val) = none := by
      rw [finRange_find?_eq_none_iff]
      intro j; dsimp only [pU]; rw [dif_pos j.isLt]
      have hnot : j ∉ U := fun hmem => hU ⟨j, hmem⟩
      simp [hnot]
    rw [hfindU] at hfound
    have hres : res = none := by
      dsimp only [res, selectIntegralUnmarked]
      rw [dif_neg hU]; rfl
    rw [hres, hfound, iteBits_false]

end CloneMarkingEncoding
end MMN.RandomizedQuartic
