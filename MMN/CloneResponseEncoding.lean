/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CertificateProfileSearchAlignment
import MMN.TightCutSemanticAlignment
import MMN.BitPolyAlignKit

/-! # Bitstring clone-response columns

The clone adjacency, bordered determinants and integral column table
agree with their graph and matrix definitions.
-/

namespace MMN.RandomizedQuartic
namespace CloneResponseEncoding

open scoped BigOperators
open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding CertificateProfileAlignment BitPolyAlignKit

/-! ## Helpers -/

private theorem binSucc_length_le (l : List Bool) : (binSucc l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [binSucc]
  | cons b tl ih =>
    cases b
    · simp [binSucc]
    · simp only [binSucc, List.length_cons]; omega

theorem borderEquiv_symm_lt {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n) :
    (borderEquiv n).symm i = .inl ⟨i.val, hi⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [borderEquiv, finSumFinEquiv]

theorem borderEquiv_symm_ge {n : ℕ} (i : Fin (n + 1)) (hi : ¬i.val < n) :
    (borderEquiv n).symm i = .inr () := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  have : i.val = n := by omega
  simp [borderEquiv, finSumFinEquiv, this]

private theorem cloneAdjBit_congr (k_u n_u adj pairF pairT : List Bool)
    {x1 x2 y1 y2 : List Bool} (hx : x1.length = x2.length) (hy : y1.length = y2.length) :
    cloneAdjBit k_u n_u adj pairF pairT x1 y1 = cloneAdjBit k_u n_u adj pairF pairT x2 y2 := by
  unfold cloneAdjBit; dsimp only
  have h1 : nthBit adj (List.replicate (x1.length * (k_u ++ n_u).length) true ++ y1) =
      nthBit adj (List.replicate (x2.length * (k_u ++ n_u).length) true ++ y2) := by
    unfold nthBit; simp [hx, hy]
  have h2 : (x1.drop (k_u ++ n_u).length).length = (x2.drop (k_u ++ n_u).length).length := by
    rw [List.length_drop, List.length_drop, hx]
  have h3 : (y1.drop (k_u ++ n_u).length).length = (y2.drop (k_u ++ n_u).length).length := by
    rw [List.length_drop, List.length_drop, hy]
  have hd1 : (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]).length =
      (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]).length := by
    rw [unaryDiv_length, unaryDiv_length, h2]
  have hd2 : (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]).length =
      (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]).length := by
    rw [unaryDiv_length, unaryDiv_length, h3]
  have hrf1 : readPaddedIdx n_u pairF (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]) =
      readPaddedIdx n_u pairF (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]) := by
    unfold readPaddedIdx sliceAt; rw [hd1]
  have hrt1 : readPaddedIdx n_u pairT (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]) =
      readPaddedIdx n_u pairT (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]) := by
    unfold readPaddedIdx sliceAt; rw [hd1]
  have hrf2 : readPaddedIdx n_u pairF (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]) =
      readPaddedIdx n_u pairF (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]) := by
    unfold readPaddedIdx sliceAt; rw [hd2]
  have hrt2 : readPaddedIdx n_u pairT (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]) =
      readPaddedIdx n_u pairT (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]) := by
    unfold readPaddedIdx sliceAt; rw [hd2]
  have hlt1 : unaryLt (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true] ++
        unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]) (x1.drop (k_u ++ n_u).length) =
      unaryLt (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true] ++
        unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]) (x2.drop (k_u ++ n_u).length) := by
    simp only [unaryLt_eq, List.length_append] at hd1 h2 ⊢
    rw [hd1, h2]
  have hlt2 : unaryLt (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true] ++
        unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]) (y1.drop (k_u ++ n_u).length) =
      unaryLt (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true] ++
        unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]) (y2.drop (k_u ++ n_u).length) := by
    simp only [unaryLt_eq, List.length_append] at hd2 h3 ⊢
    rw [hd2, h3]
  have hnthA : nthBit adj (List.replicate (x1.length * (k_u ++ n_u).length) true ++
        iteBits (unaryLt (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]) (y1.drop (k_u ++ n_u).length))
          (k_u ++ readPaddedIdx n_u pairT (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]))
          (k_u ++ readPaddedIdx n_u pairF (unaryDiv (y1.drop (k_u ++ n_u).length) [true, true]))) =
      nthBit adj (List.replicate (x2.length * (k_u ++ n_u).length) true ++
        iteBits (unaryLt (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]) (y2.drop (k_u ++ n_u).length))
          (k_u ++ readPaddedIdx n_u pairT (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]))
          (k_u ++ readPaddedIdx n_u pairF (unaryDiv (y2.drop (k_u ++ n_u).length) [true, true]))) := by
    rw [hlt2, hrf2, hrt2]; unfold nthBit; simp [hx]
  have hnthB : nthBit adj (List.replicate (y1.length * (k_u ++ n_u).length) true ++
        iteBits (unaryLt (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]) (x1.drop (k_u ++ n_u).length))
          (k_u ++ readPaddedIdx n_u pairT (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]))
          (k_u ++ readPaddedIdx n_u pairF (unaryDiv (x1.drop (k_u ++ n_u).length) [true, true]))) =
      nthBit adj (List.replicate (y2.length * (k_u ++ n_u).length) true ++
        iteBits (unaryLt (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]) (x2.drop (k_u ++ n_u).length))
          (k_u ++ readPaddedIdx n_u pairT (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]))
          (k_u ++ readPaddedIdx n_u pairF (unaryDiv (x2.drop (k_u ++ n_u).length) [true, true]))) := by
    rw [hlt1, hrf1, hrt1]; unfold nthBit; simp [hy]
  rw [h1, hnthA, hnthB, hlt1, hlt2, hrf1, hrt1, hrf2, hrt2]
  simp only [unaryLt_eq, unaryEq_eq, hx, hy, hd1, hd2]

private theorem cloneTutteEntryBits_congr (k_u n_u p_u d_u w_u adj pairF pairT zTape : List Bool)
    (x1 x2 y1 y2 : List Bool) (hx : x1.length = x2.length) (hy : y1.length = y2.length) :
    cloneTutteEntryBits k_u n_u p_u d_u w_u adj pairF pairT zTape x1 y1 =
    cloneTutteEntryBits k_u n_u p_u d_u w_u adj pairF pairT zTape x2 y2 := by
  have hca := cloneAdjBit_congr k_u n_u adj pairF pairT hx hy
  have hde : drawEdgeWord (k_u ++ n_u ++ p_u ++ p_u) d_u zTape x1 y1 =
      drawEdgeWord (k_u ++ n_u ++ p_u ++ p_u) d_u zTape x2 y2 := by
    unfold drawEdgeWord drawDyadicWord sliceAt
    simp [unaryMin_length, unaryMax_length, hx, hy]
  unfold cloneTutteEntryBits; dsimp only
  rw [hca, hde, unaryLt_eq, unaryLt_eq, hx, hy]

private theorem cloneTutteEntryBits_length (k_u n_u p_u d_u w_u adj pairF pairT zTape x_u y_u : List Bool) :
    (cloneTutteEntryBits k_u n_u p_u d_u w_u adj pairF pairT zTape x_u y_u).length = w_u.length + 1 := by
  unfold cloneTutteEntryBits; dsimp only
  cases cloneAdjBit k_u n_u adj pairF pairT x_u y_u with
  | nil => unfold iteBits; exact padSigned_length w_u []
  | cons b _ =>
    cases b <;> unfold iteBits
    · exact padSigned_length w_u []
    · exact padSigned_length w_u _

/-! ## 1. `cloneAdjBit_spec` -/

theorem cloneLabelEquiv_inl {k n p : ℕ} (u : Vertex k n) :
    (cloneLabelEquiv k n p (.inl u)).val = (finSumFinEquiv u).val := by
  simp [cloneLabelEquiv, finSumFinEquiv]

theorem cloneLabelEquiv_inr {k n p : ℕ} (j : Fin p) (b : Bool) :
    (cloneLabelEquiv k n p (.inr (j, b))).val = (k + n) + (2 * j.val + if b then 1 else 0) := by
  cases b <;> simp [cloneLabelEquiv, finSumFinEquiv, finTwoEquiv, finProdFinEquiv] <;> omega

theorem cloneAdjBit_spec {k n p : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u adj pairF pairT : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (a b : CloneVertex k n p) (a_u b_u : List Bool)
    (ha : a_u.length = (cloneLabelEquiv k n p a).val)
    (hb : b_u.length = (cloneLabelEquiv k n p b).val) :
    letI := pairedCloneDecidable G pair
    cloneAdjBit k_u n_u adj pairF pairT a_u b_u =
      if (pairedCloneGraph G pair).Adj a b then [true] else [] := by
  let _ := pairedCloneDecidable G pair
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  unfold cloneAdjBit; dsimp only
  cases a with
  | inl u =>
    rw [cloneLabelEquiv_inl] at ha
    have ha_lt : a_u.length < (k_u ++ n_u).length := by rw [ha, hv]; exact (finSumFinEquiv u).isLt
    cases b with
    | inl w =>
      rw [cloneLabelEquiv_inl] at hb
      have hb_lt : b_u.length < (k_u ++ n_u).length := by rw [hb, hv]; exact (finSumFinEquiv w).isLt
      rw [unaryLt_eq, unaryLt_eq, if_pos ha_lt, if_pos hb_lt]
      simp only [boolAnd, iteBits_true]
      have h1 := hadj.2 (finSumFinEquiv u) (finSumFinEquiv w)
        (List.replicate (a_u.length * (k_u ++ n_u).length) true ++ b_u) (by simp [ha, hb, hv])
      rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply] at h1
      rw [h1]
      have hiff : G.adjacent u w = true ↔ (pairedCloneGraph G pair).Adj (.inl u) (.inl w) :=
        EdgeListGraph.adjacent_eq_true G u w
      by_cases hG : G.adjacent u w = true
      · rw [if_pos hG, if_pos (hiff.mp hG)]
      · rw [if_neg hG, if_neg (mt hiff.mpr hG)]
    | inr jb =>
      rcases jb with ⟨j, d⟩
      rw [cloneLabelEquiv_inr] at hb
      have hb_ge : ¬(b_u.length < (k_u ++ n_u).length) := by rw [hb, hv]; omega
      rw [unaryLt_eq, unaryLt_eq, if_pos ha_lt, if_neg hb_ge]
      simp only [boolAnd, boolNot, iteBits_false, iteBits_true]
      have hoff : (b_u.drop (k_u ++ n_u).length).length = 2 * j.val + if d then 1 else 0 := by
        rw [List.length_drop, hb, hv]; omega
      have hj_len : (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]).length = j.val := by
        rw [unaryDiv_length, hoff, List.length_cons, List.length_singleton]
        cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have hisT : unaryLt (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]) (b_u.drop (k_u ++ n_u).length) =
          if d then [true] else [] := by
        rw [unaryLt_eq, List.length_append, hj_len, hoff]
        cases d <;> simp <;> omega
      have hpf_len : (k_u ++ readPaddedIdx n_u pairF (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true])).length =
          (finSumFinEquiv (Sum.inr (pair (j, false)) : Vertex k n)).val := by
        rw [List.length_append, (hpair.2.2 j _ hj_len).1, hk]; simp [finSumFinEquiv]
      have hpt_len : (k_u ++ readPaddedIdx n_u pairT (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true])).length =
          (finSumFinEquiv (Sum.inr (pair (j, true)) : Vertex k n)).val := by
        rw [List.length_append, (hpair.2.2 j _ hj_len).2, hk]; simp [finSumFinEquiv]
      let tgt : Vertex k n := if d then .inr (pair (j, true)) else .inr (pair (j, false))
      have htarget_len : (iteBits (if d then [true] else [])
            (k_u ++ readPaddedIdx n_u pairT (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]))
            (k_u ++ readPaddedIdx n_u pairF (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]))).length =
          (finSumFinEquiv tgt).val := by
        cases d
        · simp only [Bool.false_eq_true, ite_false, iteBits_false, tgt]; exact hpf_len
        · simp only [ite_true, iteBits_true, tgt]; exact hpt_len
      have hadj_t : nthBit adj (List.replicate (a_u.length * (k_u ++ n_u).length) true ++
            iteBits (if d then [true] else [])
              (k_u ++ readPaddedIdx n_u pairT (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]))
              (k_u ++ readPaddedIdx n_u pairF (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]))) =
          if G.adjacent u tgt = true then [true] else [] := by
        have h1 := hadj.2 (finSumFinEquiv u) (finSumFinEquiv tgt)
          (List.replicate (a_u.length * (k_u ++ n_u).length) true ++
            iteBits (if d then [true] else [])
              (k_u ++ readPaddedIdx n_u pairT (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]))
              (k_u ++ readPaddedIdx n_u pairF (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true])))
          (by rw [List.length_append, List.length_replicate, htarget_len, ha, hv])
        rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply] at h1
        exact h1
      rw [hisT, hadj_t, unaryEq_eq, unaryEq_eq, ha, hpf_len, hpt_len]
      have hne_f : (finSumFinEquiv u).val = (finSumFinEquiv (Sum.inr (pair (j, false)) : Vertex k n)).val ↔
          u = .inr (pair (j, false)) :=
        ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
      have hne_t : (finSumFinEquiv u).val = (finSumFinEquiv (Sum.inr (pair (j, true)) : Vertex k n)).val ↔
          u = .inr (pair (j, true)) :=
        ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
      simp only [hne_f, hne_t]
      have hiff : (pairedCloneGraph G pair).Adj (.inl u) (.inr (j, d)) ↔
          (u ≠ .inr (pair (j, false)) ∧ u ≠ .inr (pair (j, true))) ∧ G.adjacent u tgt = true := by
        change (u ≠ .inr (pair (j, false)) ∧ u ≠ .inr (pair (j, true))) ∧ G.toGraph.Adj u tgt ↔ _
        rw [EdgeListGraph.adjacent_eq_true]
      by_cases h1 : u = .inr (pair (j, false)) <;> by_cases h2 : u = .inr (pair (j, true)) <;>
        by_cases h3 : G.adjacent u tgt = true
      · rw [if_pos h1, if_pos h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_pos h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_neg h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_neg h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_pos h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_pos h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_neg h2, if_pos h3, if_pos (by rw [hiff]; exact ⟨⟨h1, h2⟩, h3⟩)]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
  | inr jb =>
    rcases jb with ⟨i, c⟩
    rw [cloneLabelEquiv_inr] at ha
    have ha_ge : ¬(a_u.length < (k_u ++ n_u).length) := by rw [ha, hv]; omega
    cases b with
    | inl w =>
      rw [cloneLabelEquiv_inl] at hb
      have hb_lt : b_u.length < (k_u ++ n_u).length := by rw [hb, hv]; exact (finSumFinEquiv w).isLt
      rw [unaryLt_eq, unaryLt_eq, if_neg ha_ge, if_pos hb_lt]
      simp only [boolAnd, boolNot, iteBits_false, iteBits_true]
      have hoff : (a_u.drop (k_u ++ n_u).length).length = 2 * i.val + if c then 1 else 0 := by
        rw [List.length_drop, ha, hv]; omega
      have hi_len : (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]).length = i.val := by
        rw [unaryDiv_length, hoff, List.length_cons, List.length_singleton]
        cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have hisT : unaryLt (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]) (a_u.drop (k_u ++ n_u).length) =
          if c then [true] else [] := by
        rw [unaryLt_eq, List.length_append, hi_len, hoff]
        cases c <;> simp <;> omega
      have hpf_len : (k_u ++ readPaddedIdx n_u pairF (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true])).length =
          (finSumFinEquiv (Sum.inr (pair (i, false)) : Vertex k n)).val := by
        rw [List.length_append, (hpair.2.2 i _ hi_len).1, hk]; simp [finSumFinEquiv]
      have hpt_len : (k_u ++ readPaddedIdx n_u pairT (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true])).length =
          (finSumFinEquiv (Sum.inr (pair (i, true)) : Vertex k n)).val := by
        rw [List.length_append, (hpair.2.2 i _ hi_len).2, hk]; simp [finSumFinEquiv]
      let tgt : Vertex k n := if c then .inr (pair (i, true)) else .inr (pair (i, false))
      have htarget_len : (iteBits (if c then [true] else [])
            (k_u ++ readPaddedIdx n_u pairT (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]))
            (k_u ++ readPaddedIdx n_u pairF (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]))).length =
          (finSumFinEquiv tgt).val := by
        cases c
        · simp only [Bool.false_eq_true, ite_false, iteBits_false, tgt]; exact hpf_len
        · simp only [ite_true, iteBits_true, tgt]; exact hpt_len
      have hadj_t : nthBit adj (List.replicate (b_u.length * (k_u ++ n_u).length) true ++
            iteBits (if c then [true] else [])
              (k_u ++ readPaddedIdx n_u pairT (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]))
              (k_u ++ readPaddedIdx n_u pairF (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]))) =
          if G.adjacent w tgt = true then [true] else [] := by
        have h1 := hadj.2 (finSumFinEquiv w) (finSumFinEquiv tgt)
          (List.replicate (b_u.length * (k_u ++ n_u).length) true ++
            iteBits (if c then [true] else [])
              (k_u ++ readPaddedIdx n_u pairT (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]))
              (k_u ++ readPaddedIdx n_u pairF (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true])))
          (by rw [List.length_append, List.length_replicate, htarget_len, hb, hv])
        rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply] at h1
        exact h1
      rw [hisT, hadj_t, unaryEq_eq, unaryEq_eq, hb, hpf_len, hpt_len]
      have hne_f : (finSumFinEquiv w).val = (finSumFinEquiv (Sum.inr (pair (i, false)) : Vertex k n)).val ↔
          w = .inr (pair (i, false)) :=
        ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
      have hne_t : (finSumFinEquiv w).val = (finSumFinEquiv (Sum.inr (pair (i, true)) : Vertex k n)).val ↔
          w = .inr (pair (i, true)) :=
        ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
      simp only [hne_f, hne_t]
      have hiff : (pairedCloneGraph G pair).Adj (.inr (i, c)) (.inl w) ↔
          (w ≠ .inr (pair (i, false)) ∧ w ≠ .inr (pair (i, true))) ∧ G.adjacent w tgt = true := by
        change (w ≠ .inr (pair (i, false)) ∧ w ≠ .inr (pair (i, true))) ∧ G.toGraph.Adj w tgt ↔ _
        rw [EdgeListGraph.adjacent_eq_true]
      by_cases h1 : w = .inr (pair (i, false)) <;> by_cases h2 : w = .inr (pair (i, true)) <;>
        by_cases h3 : G.adjacent w tgt = true
      · rw [if_pos h1, if_pos h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_pos h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_neg h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_pos h1, if_neg h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_pos h2, if_pos h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_pos h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
      · rw [if_neg h1, if_neg h2, if_pos h3, if_pos (by rw [hiff]; exact ⟨⟨h1, h2⟩, h3⟩)]
      · rw [if_neg h1, if_neg h2, if_neg h3, if_neg (by rw [hiff]; tauto)]
    | inr jd =>
      rcases jd with ⟨j, d⟩
      rw [cloneLabelEquiv_inr] at hb
      have hb_ge : ¬(b_u.length < (k_u ++ n_u).length) := by rw [hb, hv]; omega
      rw [unaryLt_eq, unaryLt_eq, if_neg ha_ge, if_neg hb_ge]
      simp only [boolAnd, boolNot, iteBits_false]
      have hoffA : (a_u.drop (k_u ++ n_u).length).length = 2 * i.val + if c then 1 else 0 := by
        rw [List.length_drop, ha, hv]; omega
      have hoffB : (b_u.drop (k_u ++ n_u).length).length = 2 * j.val + if d then 1 else 0 := by
        rw [List.length_drop, hb, hv]; omega
      have hjA : (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]).length = i.val := by
        rw [unaryDiv_length, hoffA, List.length_cons, List.length_singleton]
        cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have hjB : (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]).length = j.val := by
        rw [unaryDiv_length, hoffB, List.length_cons, List.length_singleton]
        cases d <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
      have htA : unaryLt (unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (a_u.drop (k_u ++ n_u).length) [true, true]) (a_u.drop (k_u ++ n_u).length) =
          if c then [true] else [] := by
        rw [unaryLt_eq, List.length_append, hjA, hoffA]; cases c <;> simp <;> omega
      have htB : unaryLt (unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true] ++
            unaryDiv (b_u.drop (k_u ++ n_u).length) [true, true]) (b_u.drop (k_u ++ n_u).length) =
          if d then [true] else [] := by
        rw [unaryLt_eq, List.length_append, hjB, hoffB]; cases d <;> simp <;> omega
      rw [htA, htB, unaryEq_eq, unaryEq_eq, hjA, hjB]
      have hij : i.val = j.val ↔ i = j := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [hij]
      have hiff : (pairedCloneGraph G pair).Adj (.inr (i, c)) (.inr (j, d)) ↔ i = j ∧ c ≠ d := Iff.rfl
      by_cases h1 : i = j
      · by_cases h2 : c = d
        · rw [if_neg (fun h => (hiff.mp h).2 h2)]; subst h1 h2; cases c <;> simp [boolNot, boolAnd]
        · rw [if_pos (hiff.mpr ⟨h1, h2⟩)]; subst h1; cases c <;> cases d <;> simp_all [boolNot, boolAnd]
      · rw [if_neg (fun h => h1 (hiff.mp h).1)]
        cases c <;> cases d <;> simp [h1]

/-! ## 2. `cloneTutteEntryBits_val` and `cloneBorderDetBits_val` -/

theorem cloneTutteEntryBits_val {k n p d : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u d_u w_u adj pairF pairT zTape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hd : d_u.length = d)
    (hw : d + 1 ≤ w_u.length)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (zSeed : Seed (((k + n) + p * 2) * ((k + n) + p * 2) * d))
    (hzTape : ∀ idx : Fin (((k + n) + p * 2) * ((k + n) + p * 2) * d), zTape[idx.val]?.getD false = zSeed idx)
    (a b : CloneVertex k n p) (a_u b_u : List Bool)
    (ha : a_u.length = (cloneLabelEquiv k n p a).val)
    (hb : b_u.length = (cloneLabelEquiv k n p b).val) :
    letI := cloneLabelOrder k n p
    letI := pairedCloneDecidable G pair
    signedBitsVal (cloneTutteEntryBits k_u n_u p_u d_u w_u adj pairF pairT zTape a_u b_u) =
      evaluatedTutte (pairedCloneGraph G pair) (drawCloneEdges k n p d zSeed) a b := by
  let _ := cloneLabelOrder k n p
  let _ := pairedCloneDecidable G pair
  have hp : p_u.length = p := hpair.2.1
  have hcv : (k_u ++ n_u ++ p_u ++ p_u).length = (k + n) + p * 2 := by simp [hk, hn, hp]; ring
  unfold cloneTutteEntryBits evaluatedTutte; dsimp only
  rw [cloneAdjBit_spec G pair k_u n_u p_u adj pairF pairT hk hn hadj hpair a b a_u b_u ha hb]
  by_cases hA : (pairedCloneGraph G pair).Adj a b
  · rw [if_pos hA, if_pos hA, iteBits_true]
    have hmag_len : (drawEdgeWord (k_u ++ n_u ++ p_u ++ p_u) d_u zTape a_u b_u).length ≤ w_u.length := by
      unfold drawEdgeWord drawDyadicWord
      refine le_trans (binSucc_length_le _) ?_
      have h2 : (sliceAt d_u zTape (List.replicate ((unaryMin a_u b_u).length * (k_u ++ n_u ++ p_u ++ p_u).length) true ++ unaryMax a_u b_u)).length ≤ d_u.length := by
        unfold sliceAt; exact List.length_take_le _ _
      rw [hd] at h2; omega
    have hidx_eq : (min a_u.length b_u.length * (k_u ++ n_u ++ p_u ++ p_u).length + max a_u.length b_u.length) =
        (unorderedIndex (cloneLabelEquiv k n p).toEmbedding s(a, b)).val := by
      rw [ha, hb, hcv]
      unfold unorderedIndex
      simp only [Function.Embedding.coeFn_mk, finProdFinEquiv, Equiv.coe_fn_mk]
      set x := cloneLabelEquiv k n p a
      set y := cloneLabelEquiv k n p b
      change min x.val y.val * ((k + n) + p * 2) + max x.val y.val = (max x y).val + ((k + n) + p * 2) * (min x y).val
      by_cases h : x.val ≤ y.val
      · have h' : x ≤ y := h
        rw [max_eq_right h', min_eq_left h', Nat.min_eq_left h, Nat.max_eq_right h]; ring
      · have hle : y.val ≤ x.val := by omega
        have h' : y ≤ x := hle
        rw [max_eq_left h', min_eq_right h', Nat.min_eq_right hle, Nat.max_eq_left hle]; ring
    have hmag_val : (Binary.value (drawEdgeWord (k_u ++ n_u ++ p_u ++ p_u) d_u zTape a_u b_u) : ℤ) =
        drawCloneEdges k n p d zSeed s(a, b) := by
      unfold drawEdgeWord drawCloneEdges drawIndexed
      exact drawDyadicWord_value d_u zTape
        (List.replicate ((unaryMin a_u b_u).length * (k_u ++ n_u ++ p_u ++ p_u).length) true ++ unaryMax a_u b_u)
        hd (unorderedIndex (cloneLabelEquiv k n p).toEmbedding s(a, b))
        (by rw [List.length_append, List.length_replicate, unaryMin_length, unaryMax_length]; exact hidx_eq)
        zSeed hzTape
    have hlt_iff : a_u.length < b_u.length ↔ (cloneLabelOrder k n p).lt a b := by
      rw [ha, hb]
      change (cloneLabelEquiv k n p a).val < (cloneLabelEquiv k n p b).val ↔
        (cloneLabelEquiv k n p a) < (cloneLabelEquiv k n p b)
      exact Iff.rfl
    rw [unaryLt_eq]
    split_ifs with hlt1 hlt2 hlt2
    · rw [iteBits_true, padSigned_val w_u _ (by simpa using hmag_len)]
      simp only [signedBitsVal, hmag_val]
    · exact absurd (hlt_iff.mp hlt1) hlt2
    · exact absurd (hlt_iff.mpr hlt2) hlt1
    · rw [iteBits_false, padSigned_val w_u _ (by simpa using hmag_len)]
      simp only [signedBitsVal, hmag_val]
  · rw [if_neg hA, if_neg hA, iteBits_false]
    unfold padSignedZero; rw [padSigned_val w_u [] (by simp)]; rfl

private theorem drawDyadic_natAbs_le (m d : ℕ) (tape : Seed (m * d)) (i : Fin m) :
    (drawDyadic m d tape i).natAbs ≤ 2 ^ d := by
  have hmem := drawDyadic_mem m d tape i
  unfold dyadicBox at hmem
  rw [Finset.mem_map] at hmem
  rcases hmem with ⟨x, _, hx⟩
  rw [← hx]
  have hlt : x.val < 2 ^ d := x.isLt
  change ((x.val : ℤ) + 1).natAbs ≤ 2 ^ d
  omega

private theorem cloneTutteEntry_bound {k n p d : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (zSeed : Seed (((k + n) + p * 2) * ((k + n) + p * 2) * d)) (a b : CloneVertex k n p) :
    letI := cloneLabelOrder k n p
    letI := pairedCloneDecidable G pair
    (evaluatedTutte (pairedCloneGraph G pair) (drawCloneEdges k n p d zSeed) a b).natAbs ≤ 2 ^ (d + 2) := by
  let _ := cloneLabelOrder k n p
  let _ := pairedCloneDecidable G pair
  unfold evaluatedTutte drawCloneEdges drawIndexed
  split_ifs
  · exact le_trans (drawDyadic_natAbs_le _ d zSeed _) (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [Int.natAbs_neg]
    exact le_trans (drawDyadic_natAbs_le _ d zSeed _) (Nat.pow_le_pow_right (by decide) (by omega))
  · simp

theorem cloneBorderDetBits_val {k n p d : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u d_u adj pairF pairT zTape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hd : d_u.length = d)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (zSeed : Seed (((k + n) + p * 2) * ((k + n) + p * 2) * d))
    (hzTape : ∀ idx : Fin (((k + n) + p * 2) * ((k + n) + p * 2) * d), zTape[idx.val]?.getD false = zSeed idx)
    (optI optJ : Fin k ⊕ (Fin p × Bool)) (optI_u optJ_u : List Bool)
    (hI : optI_u.length = (cloneLabelEquiv k n p (optionalIndex optI)).val)
    (hJ : optJ_u.length = (cloneLabelEquiv k n p (optionalIndex optJ)).val) :
    letI := cloneLabelOrder k n p
    letI := pairedCloneDecidable G pair
    let A := evaluatedTutte (pairedCloneGraph G pair) (drawCloneEdges k n p d zSeed)
    let J := A.submatrix oldInternalIndex oldInternalIndex
    let C := A.submatrix oldInternalIndex optionalIndex
    let D := A.submatrix optionalIndex optionalIndex
    let w_in := true :: true :: d_u
    let w_B := birdWidthUnary (true :: n_u) w_in
    signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape optI_u optJ_u) =
      tabulatedDet ((borderedMatrix J C D optI optJ).submatrix (borderEquiv n).symm (borderEquiv n).symm) := by
  let _ := cloneLabelOrder k n p
  let _ := pairedCloneDecidable G pair
  intro A J C D w_in w_B
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    (borderedMatrix J C D optI optJ).submatrix (borderEquiv n).symm (borderEquiv n).symm
  have hw_in_len : w_in.length = d + 2 := by simp [w_in, hd]
  have hw_B_len : w_B.length = birdEntryBits (n + 1) (d + 2) (n + 1) + 1 := by
    simp [w_B, birdWidthUnary_length, hn, hw_in_len]
  have hwin_lt_wB : w_in.length ≤ w_B.length := by
    rw [hw_in_len, hw_B_len]; unfold birdEntryBits; omega
  have hM_bound : entriesBound M (2 ^ (d + 2)) := by
    intro i j
    dsimp only [M, Matrix.submatrix_apply]
    cases h1 : (borderEquiv n).symm i <;> cases h2 : (borderEquiv n).symm j
    · exact cloneTutteEntry_bound G pair zSeed _ _
    · exact cloneTutteEntry_bound G pair zSeed _ _
    · change (-C _ optI).natAbs ≤ _
      rw [Int.natAbs_neg]; exact cloneTutteEntry_bound G pair zSeed _ _
    · exact cloneTutteEntry_bound G pair zSeed _ _
  let cell : List Bool → List Bool → List Bool := fun a_u b_u =>
    let aLt := unaryLt a_u n_u
    let bLt := unaryLt b_u n_u
    let entry := iteBits (boolAnd aLt bLt)
      (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u))
      (iteBits (boolAnd aLt (boolNot bLt))
        (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) optJ_u)
        (iteBits (boolAnd (boolNot aLt) bLt)
          (padSigned w_in (signedNegBits (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ b_u) optI_u)))
          (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape optI_u optJ_u)))
    padDual w_B entry []
  have hcell_len : ∀ a_u b_u, (cell a_u b_u).length = 2 * (w_B.length + 1) := fun _ _ => padDual_length _ _ _
  have hcell_congr : ∀ a1 a2 b1 b2, a1.length = a2.length → b1.length = b2.length → cell a1 b1 = cell a2 b2 := by
    intro a1 a2 b1 b2 ha hb
    dsimp only [cell]
    rw [cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a1) (k_u ++ a2) (k_u ++ b1) (k_u ++ b2) (by simp [ha]) (by simp [hb]),
      cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a1) (k_u ++ a2) optJ_u optJ_u (by simp [ha]) rfl,
      cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ b1) (k_u ++ b2) optI_u optI_u (by simp [hb]) rfl]
    simp only [unaryLt_eq, ha, hb]
  have hpad_dual : ∀ s : List Bool, (signedBitsVal s).natAbs < 2 ^ w_B.length →
      padDualVal w_B (padDual w_B s []) = (TrivSqZeroExt.inlHom ℤ ℤ) (signedBitsVal s) := by
    intro s hs
    rw [padDual_val_of_lt w_B s [] hs (by simp [signedBitsVal])]
    apply TrivSqZeroExt.ext <;> rfl
  have hMA : MatEncodes (n + 1) w_B (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) (true :: n_u)) (true :: n_u))
      (M.map (TrivSqZeroExt.inlHom ℤ ℤ)) := by
    intro m_u i_u j_u hi hj hm_len
    have hm_eq : matGet m_u w_B (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) (true :: n_u)) (true :: n_u)) i_u j_u =
        matGet (true :: n_u) w_B (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) (true :: n_u)) (true :: n_u)) i_u j_u := by
      unfold matGet; simp [hm_len, hn]
    have hi_len : i_u.length < (true :: n_u).length := by rw [List.length_cons, hn]; exact hi
    have hj_len : j_u.length < (true :: n_u).length := by rw [List.length_cons, hn]; exact hj
    rw [hm_eq, matGet_concatRows (true :: n_u) w_B cell hcell_len hcell_congr i_u j_u hi_len hj_len]
    dsimp only [cell]
    have hlt_i : i_u.length < n_u.length ↔ i_u.length < n := by rw [hn]
    have hlt_j : j_u.length < n_u.length ↔ j_u.length < n := by rw [hn]
    rw [unaryLt_eq, unaryLt_eq, Matrix.map_apply]
    dsimp only [M, Matrix.submatrix_apply]
    by_cases hi_n : i_u.length < n <;> by_cases hj_n : j_u.length < n
    · have hbi := borderEquiv_symm_lt ⟨i_u.length, hi⟩ hi_n
      have hbj := borderEquiv_symm_lt ⟨j_u.length, hj⟩ hj_n
      rw [hbi, hbj, if_pos (hlt_i.mpr hi_n), if_pos (hlt_j.mpr hj_n)]
      simp only [boolAnd, iteBits_true]
      rw [hpad_dual _ (signedBitsVal_abs_lt_pow _ _ (by rw [cloneTutteEntryBits_length]; omega))]
      congr 1
      exact cloneTutteEntryBits_val G pair k_u n_u p_u d_u w_in adj pairF pairT zTape hk hn hd (by rw [hw_in_len]; omega)
        hadj hpair zSeed hzTape (oldInternalIndex ⟨i_u.length, hi_n⟩) (oldInternalIndex ⟨j_u.length, hj_n⟩)
        (k_u ++ i_u) (k_u ++ j_u)
        (by change (k_u ++ i_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨i_u.length, hi_n⟩))).val
            rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk])
        (by change (k_u ++ j_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨j_u.length, hj_n⟩))).val
            rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk])
    · have hbi := borderEquiv_symm_lt ⟨i_u.length, hi⟩ hi_n
      have hbj := borderEquiv_symm_ge ⟨j_u.length, hj⟩ hj_n
      rw [hbi, hbj, if_pos (hlt_i.mpr hi_n), if_neg (mt hlt_j.mp hj_n)]
      simp only [boolAnd, boolNot, iteBits_false, iteBits_true]
      rw [hpad_dual _ (signedBitsVal_abs_lt_pow _ _ (by rw [cloneTutteEntryBits_length]; omega))]
      congr 1
      exact cloneTutteEntryBits_val G pair k_u n_u p_u d_u w_in adj pairF pairT zTape hk hn hd (by rw [hw_in_len]; omega)
        hadj hpair zSeed hzTape (oldInternalIndex ⟨i_u.length, hi_n⟩) (optionalIndex optJ)
        (k_u ++ i_u) optJ_u
        (by change (k_u ++ i_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨i_u.length, hi_n⟩))).val
            rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk]) hJ
    · have hbi := borderEquiv_symm_ge ⟨i_u.length, hi⟩ hi_n
      have hbj := borderEquiv_symm_lt ⟨j_u.length, hj⟩ hj_n
      rw [hbi, hbj, if_neg (mt hlt_i.mp hi_n), if_pos (hlt_j.mpr hj_n)]
      simp only [boolAnd, boolNot, iteBits_false, iteBits_true]
      rw [hpad_dual _ (signedBitsVal_abs_lt_pow _ _ (by rw [padSigned_length]; omega))]
      congr 1
      have hneg_lt : (signedBitsVal (signedNegBits (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ j_u) optI_u))).natAbs < 2 ^ w_in.length := by
        rw [signedNegBits_val, Int.natAbs_neg]
        exact signedBitsVal_abs_lt_pow _ _ (by rw [cloneTutteEntryBits_length])
      rw [padSigned_val_of_lt w_in _ hneg_lt, signedNegBits_val]
      change -signedBitsVal _ = -C ⟨j_u.length, hj_n⟩ optI
      congr 1
      exact cloneTutteEntryBits_val G pair k_u n_u p_u d_u w_in adj pairF pairT zTape hk hn hd (by rw [hw_in_len]; omega)
        hadj hpair zSeed hzTape (oldInternalIndex ⟨j_u.length, hj_n⟩) (optionalIndex optI)
        (k_u ++ j_u) optI_u
        (by change (k_u ++ j_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨j_u.length, hj_n⟩))).val
            rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk]) hI
    · have hbi := borderEquiv_symm_ge ⟨i_u.length, hi⟩ hi_n
      have hbj := borderEquiv_symm_ge ⟨j_u.length, hj⟩ hj_n
      rw [hbi, hbj, if_neg (mt hlt_i.mp hi_n), if_neg (mt hlt_j.mp hj_n)]
      simp only [boolAnd, boolNot, iteBits_false]
      rw [hpad_dual _ (signedBitsVal_abs_lt_pow _ _ (by rw [cloneTutteEntryBits_length]; omega))]
      congr 1
      exact cloneTutteEntryBits_val G pair k_u n_u p_u d_u w_in adj pairF pairT zTape hk hn hd (by rw [hw_in_len]; omega)
        hadj hpair zSeed hzTape (optionalIndex optI) (optionalIndex optJ) optI_u optJ_u hI hJ
  have hdet := birdDetBits_int_val (true :: n_u) w_B
    (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) (true :: n_u)) (true :: n_u))
    M (by simp [hn]) hMA hM_bound (by rw [hw_B_len])
  unfold cloneBorderDetBits; dsimp only
  rw [tabulatedDet_eq_det]
  change signedBitsVal ((birdDetBits (true :: n_u) w_B (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) (true :: n_u)) (true :: n_u))).take (w_B.length + 1)) = M.det
  rw [← hdet]
  rfl

/-! ## 3. `buildCloneColTableBits_spec` -/

theorem buildCloneColTableBits_spec {k n p d : ℕ} (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u d_u adj pairF pairT zTape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hd : d_u.length = d)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (zSeed : Seed (((k + n) + p * 2) * ((k + n) + p * 2) * d))
    (hzTape : ∀ idx : Fin (((k + n) + p * 2) * ((k + n) + p * 2) * d), zTape[idx.val]?.getD false = zSeed idx) :
    let w_in := true :: true :: d_u
    let w_B := birdWidthUnary (true :: n_u) w_in
    let w_col := w_B ++ w_B ++ [true, true]
    let colTable := buildCloneColTableBits k_u n_u p_u d_u w_col adj pairF pairT zTape
    ∀ (j : Fin p) (q : UpperPair (Fin k)) (idx_u : List Bool),
      idx_u.length = j.val * (k * k) + (q.val.1.val * k + q.val.2.val) →
      signedBitsVal (sliceAt (true :: w_col) colTable idx_u) =
        (evaluatedIntegralCloneColumns G pair (drawCloneEdges k n p d zSeed)).2 j q := by
  let _ := cloneLabelOrder k n p
  let _ := pairedCloneDecidable G pair
  intro w_in w_B w_col colTable j q idx_u hidx_u
  have hp : p_u.length = p := hpair.2.1
  have hw_in_len : w_in.length = d + 2 := by simp [w_in, hd]
  have hw_B_len : w_B.length = birdEntryBits (n + 1) (d + 2) (n + 1) + 1 := by
    simp [w_B, birdWidthUnary_length, hn, hw_in_len]
  have hw_col_len : w_col.length = 2 * w_B.length + 2 := by simp [w_col]; omega
  let A := evaluatedTutte (pairedCloneGraph G pair) (drawCloneEdges k n p d zSeed)
  let J := A.submatrix oldInternalIndex oldInternalIndex
  let C := A.submatrix oldInternalIndex optionalIndex
  let D := A.submatrix optionalIndex optionalIndex
  -- 1. detJ = tabulatedDet J
  have hdetJ : signedBitsVal ((birdDetBits n_u w_B (concatRows (fun a_u => concatRows (fun b_u =>
      padDual w_B (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u)) []) n_u) n_u)).take (w_B.length + 1)) =
      tabulatedDet J := by
    let cellJ : List Bool → List Bool → List Bool := fun a_u b_u =>
      padDual w_B (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u)) []
    have hcellJ_len : ∀ a_u b_u, (cellJ a_u b_u).length = 2 * (w_B.length + 1) := fun _ _ => padDual_length _ _ _
    have hcellJ_congr : ∀ a1 a2 b1 b2, a1.length = a2.length → b1.length = b2.length → cellJ a1 b1 = cellJ a2 b2 := by
      intro a1 a2 b1 b2 ha hb
      dsimp only [cellJ]
      rw [cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a1) (k_u ++ a2) (k_u ++ b1) (k_u ++ b2) (by simp [ha]) (by simp [hb])]
    have hMJ : MatEncodes n w_B (concatRows (fun a_u => concatRows (fun b_u => cellJ a_u b_u) n_u) n_u)
        (J.map (TrivSqZeroExt.inlHom ℤ ℤ)) := by
      intro m_u i_u j_u hi hj hm_len
      have hm_eq : matGet m_u w_B (concatRows (fun a_u => concatRows (fun b_u => cellJ a_u b_u) n_u) n_u) i_u j_u =
          matGet n_u w_B (concatRows (fun a_u => concatRows (fun b_u => cellJ a_u b_u) n_u) n_u) i_u j_u := by
        unfold matGet; rw [hm_len, hn]
      rw [hm_eq, matGet_concatRows n_u w_B cellJ hcellJ_len hcellJ_congr i_u j_u (by rw [hn]; exact hi) (by rw [hn]; exact hj)]
      dsimp only [cellJ]
      have hwin_le : w_in.length ≤ w_B.length := by rw [hw_in_len, hw_B_len]; unfold birdEntryBits; omega
      rw [padDual_val_of_lt w_B _ []
        (signedBitsVal_abs_lt_pow _ _ (by rw [cloneTutteEntryBits_length]; omega))
        (by simp [signedBitsVal])]
      apply TrivSqZeroExt.ext
      · simp only [Matrix.map_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
        exact cloneTutteEntryBits_val G pair k_u n_u p_u d_u w_in adj pairF pairT zTape hk hn hd (by rw [hw_in_len]; omega)
          hadj hpair zSeed hzTape (oldInternalIndex ⟨i_u.length, hi⟩) (oldInternalIndex ⟨j_u.length, hj⟩)
          (k_u ++ i_u) (k_u ++ j_u)
          (by change (k_u ++ i_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨i_u.length, hi⟩))).val
              rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk])
          (by change (k_u ++ j_u).length = (cloneLabelEquiv k n p (.inl (.inr ⟨j_u.length, hj⟩))).val
              rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv, hk])
      · simp [Matrix.map_apply, signedBitsVal]
    have hJ_bound : entriesBound J (2 ^ (d + 2)) := fun i j => cloneTutteEntry_bound G pair zSeed _ _
    have hW_J : birdEntryBits n (d + 2) n + 1 ≤ w_B.length := by
      rw [hw_B_len]; unfold birdEntryBits
      have h1 : (1 + n + (d + 2)) * n ≤ (1 + (n + 1) + (d + 2)) * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hdet := birdDetBits_int_val n_u w_B _ J hn hMJ hJ_bound hW_J
    rw [tabulatedDet_eq_det, ← hdet]; rfl
  -- 2. Extract the (j, t1, t2) entry from the 3-level concatRows in buildCloneColTableBits
  let detJ := (birdDetBits n_u w_B (concatRows (fun a_u => concatRows (fun b_u =>
    padDual w_B (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u)) []) n_u) n_u)).take (w_B.length + 1)
  let detZero := signedIsZeroBits detJ
  let entryFn : List Bool → List Bool → List Bool → List Bool := fun j_u t1_u t2_u =>
    iteBits (unaryLt t1_u t2_u)
      (cloneColEntryBits k_u n_u p_u d_u w_in w_B w_col detZero adj pairF pairT zTape j_u t1_u t2_u)
      (padSignedZero w_col)
  have hentry_len : ∀ j_u t1_u t2_u, (entryFn j_u t1_u t2_u).length = (true :: w_col).length := by
    intro j_u t1_u t2_u
    dsimp only [entryFn]; rw [unaryLt_eq]
    split_ifs
    · rw [iteBits_true]; unfold cloneColEntryBits; dsimp only
      cases detZero with
      | nil => unfold iteBits; exact padSigned_length w_col _
      | cons b _ => cases b <;> unfold iteBits <;> exact padSigned_length w_col _
    · rw [iteBits_false]; exact padSigned_length w_col []
  have hentry_congr : ∀ j1 j2 a1 a2 b1 b2, j1.length = j2.length → a1.length = a2.length → b1.length = b2.length →
      entryFn j1 a1 b1 = entryFn j2 a2 b2 := by
    intro j1 j2 a1 a2 b1 b2 hj ha hb
    have hbd_congr : ∀ x1 x2 y1 y2, x1.length = x2.length → y1.length = y2.length →
        cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape x1 y1 =
        cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape x2 y2 := by
      intro x1 x2 y1 y2 hx hy
      unfold cloneBorderDetBits; dsimp only
      congr 1; apply congrArg (birdDetBits (true :: n_u) w_B)
      apply congrArg (fun f => concatRows f (true :: n_u)); funext r_u
      apply congrArg (fun f => concatRows f (true :: n_u)); funext c_u
      rw [cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ r_u) (k_u ++ r_u) y1 y2 rfl hy,
        cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ c_u) (k_u ++ c_u) x1 x2 rfl hx,
        cloneTutteEntryBits_congr k_u n_u p_u d_u w_in adj pairF pairT zTape x1 x2 y1 y2 hx hy]
    dsimp only [entryFn]; unfold cloneColEntryBits; dsimp only
    rw [unaryLt_eq, unaryLt_eq, ha, hb]
    rw [hbd_congr a1 a2 (k_u ++ n_u ++ j1 ++ j1) (k_u ++ n_u ++ j2 ++ j2) ha (by simp [hj]),
      hbd_congr b1 b2 (true :: (k_u ++ n_u ++ j1 ++ j1)) (true :: (k_u ++ n_u ++ j2 ++ j2)) hb (by simp [hj]),
      hbd_congr a1 a2 (true :: (k_u ++ n_u ++ j1 ++ j1)) (true :: (k_u ++ n_u ++ j2 ++ j2)) ha (by simp [hj]),
      hbd_congr b1 b2 (k_u ++ n_u ++ j1 ++ j1) (k_u ++ n_u ++ j2 ++ j2) hb (by simp [hj])]
  have hslice3 : sliceAt (true :: w_col) colTable idx_u =
      entryFn (List.replicate j.val true) (List.replicate q.val.1.val true) (List.replicate q.val.2.val true) := by
    let B := (true :: w_col).length
    let blkJ : List Bool → List Bool := fun j_u =>
      concatRows (fun t1_u => concatRows (fun t2_u => entryFn j_u t1_u t2_u) k_u) k_u
    have hblkJ_len : ∀ j_u, (blkJ j_u).length = (List.replicate (k * k * B) true).length := by
      intro j_u; rw [List.length_replicate]; dsimp only [blkJ]
      rw [concatRows_length_of_lt _ k_u (fun t1 _ => by
        rw [concatRows_length_of_lt _ k_u (fun t2 _ => hentry_len j_u t1 t2), hk]), hk, mul_assoc]
    have hblkJ_congr : ∀ j1 j2, j1.length = j2.length → blkJ j1 = blkJ j2 := by
      intro j1 j2 hj; dsimp only [blkJ]
      apply congrArg (fun f => concatRows f k_u); funext t1_u
      apply congrArg (fun f => concatRows f k_u); funext t2_u
      exact hentry_congr j1 j2 t1_u t1_u t2_u t2_u hj rfl rfl
    have hslice_j := sliceAt_concatRows (List.replicate (k * k * B) true) blkJ p_u (List.replicate j.val true)
      hblkJ_len hblkJ_congr (by simp [hp, j.isLt])
    have hrow_len : ∀ t1_u, (concatRows (fun t2_u => entryFn (List.replicate j.val true) t1_u t2_u) k_u).length =
        (List.replicate (k * B) true).length := by
      intro t1_u; rw [List.length_replicate, concatRows_length_of_lt _ k_u (fun t2 _ => hentry_len _ t1_u t2), hk]
    have hrow_congr : ∀ a1 a2, a1.length = a2.length →
        concatRows (fun t2_u => entryFn (List.replicate j.val true) a1 t2_u) k_u =
        concatRows (fun t2_u => entryFn (List.replicate j.val true) a2 t2_u) k_u := by
      intro a1 a2 ha; apply congrArg (fun f => concatRows f k_u); funext t2_u
      exact hentry_congr _ _ a1 a2 t2_u t2_u rfl ha rfl
    have hslice_t1 := sliceAt_concatRows (List.replicate (k * B) true)
      (fun t1_u => concatRows (fun t2_u => entryFn (List.replicate j.val true) t1_u t2_u) k_u)
      k_u (List.replicate q.val.1.val true) hrow_len hrow_congr (by simp [hk, q.val.1.isLt])
    have hslice_t2 := sliceAt_concatRows (true :: w_col)
      (fun t2_u => entryFn (List.replicate j.val true) (List.replicate q.val.1.val true) t2_u)
      k_u (List.replicate q.val.2.val true)
      (fun t2_u => hentry_len _ _ t2_u)
      (fun b1 b2 hb => hentry_congr _ _ _ _ b1 b2 rfl rfl hb)
      (by simp [hk, q.val.2.isLt])
    have hcomb : sliceAt (true :: w_col) colTable idx_u =
        sliceAt (true :: w_col)
          (sliceAt (List.replicate (k * B) true)
            (sliceAt (List.replicate (k * k * B) true) colTable (List.replicate j.val true))
            (List.replicate q.val.1.val true))
          (List.replicate q.val.2.val true) := by
      unfold sliceAt
      simp only [List.length_replicate, hidx_u]
      have h1 : q.val.2.val * B + B ≤ k * B := by
        have := Nat.mul_le_mul_right B q.val.2.isLt; rw [Nat.succ_mul] at this; exact this
      have h2 : q.val.1.val * (k * B) + k * B ≤ k * k * B := by
        have := Nat.mul_le_mul_right (k * B) q.val.1.isLt; rw [Nat.succ_mul] at this; rwa [mul_assoc]
      have hmin1 : min (true :: w_col).length (k * B - q.val.2.val * (true :: w_col).length) = B :=
        Nat.min_eq_left (by change B ≤ k * B - q.val.2.val * B; omega)
      have hmin2 : min B (k * k * B - (q.val.1.val * (k * B) + q.val.2.val * (true :: w_col).length)) = B :=
        Nat.min_eq_left (by change B ≤ k * k * B - (q.val.1.val * (k * B) + q.val.2.val * B); omega)
      rw [List.drop_take, List.take_take, hmin1, List.drop_drop,
        List.drop_take, List.take_take, hmin2, List.drop_drop]
      congr 2; ring
    rw [hcomb]
    change sliceAt (true :: w_col) (sliceAt (List.replicate (k * B) true) (sliceAt (List.replicate (k * k * B) true) (concatRows blkJ p_u) (List.replicate j.val true)) (List.replicate q.val.1.val true)) (List.replicate q.val.2.val true) = _
    rw [hslice_j, hslice_t1, hslice_t2]
  rw [hslice3]
  dsimp only [entryFn]
  have hq_lt : q.val.1.val < q.val.2.val := q.prop
  rw [unaryLt_eq, List.length_replicate, List.length_replicate, if_pos hq_lt, iteBits_true]
  unfold cloneColEntryBits evaluatedIntegralCloneColumns clearedResponseColumns; dsimp only [detZero]
  rw [signedIsZeroBits_eq, hdetJ]
  by_cases hdz : tabulatedDet J = 0
  · rw [if_pos hdz, if_pos hdz, iteBits_true]
    unfold padSignedZero; rw [padSigned_val w_col [] (by simp)]; rfl
  · rw [if_neg hdz, if_neg hdz, iteBits_false]
    have hb1F := cloneBorderDetBits_val G pair k_u n_u p_u d_u adj pairF pairT zTape hk hn hd hadj hpair zSeed hzTape
      (.inl q.val.1) (.inr (j, false)) (List.replicate q.val.1.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)
      (by change (List.replicate q.val.1.val true).length = (cloneLabelEquiv k n p (.inl (.inl q.val.1))).val
          rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv])
      (by change (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true).length = (cloneLabelEquiv k n p (.inr (j, false))).val
          rw [cloneLabelEquiv_inr]; simp [hk, hn]; omega)
    have hb2T := cloneBorderDetBits_val G pair k_u n_u p_u d_u adj pairF pairT zTape hk hn hd hadj hpair zSeed hzTape
      (.inl q.val.2) (.inr (j, true)) (List.replicate q.val.2.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))
      (by change (List.replicate q.val.2.val true).length = (cloneLabelEquiv k n p (.inl (.inl q.val.2))).val
          rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv])
      (by change (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)).length = (cloneLabelEquiv k n p (.inr (j, true))).val
          rw [cloneLabelEquiv_inr]; simp [hk, hn]; omega)
    have hb1T := cloneBorderDetBits_val G pair k_u n_u p_u d_u adj pairF pairT zTape hk hn hd hadj hpair zSeed hzTape
      (.inl q.val.1) (.inr (j, true)) (List.replicate q.val.1.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))
      (by change (List.replicate q.val.1.val true).length = (cloneLabelEquiv k n p (.inl (.inl q.val.1))).val
          rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv])
      (by change (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)).length = (cloneLabelEquiv k n p (.inr (j, true))).val
          rw [cloneLabelEquiv_inr]; simp [hk, hn]; omega)
    have hb2F := cloneBorderDetBits_val G pair k_u n_u p_u d_u adj pairF pairT zTape hk hn hd hadj hpair zSeed hzTape
      (.inl q.val.2) (.inr (j, false)) (List.replicate q.val.2.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)
      (by change (List.replicate q.val.2.val true).length = (cloneLabelEquiv k n p (.inl (.inl q.val.2))).val
          rw [cloneLabelEquiv_inl]; simp [finSumFinEquiv])
      (by change (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true).length = (cloneLabelEquiv k n p (.inr (j, false))).val
          rw [cloneLabelEquiv_inr]; simp [hk, hn]; omega)
    have hbd_len : ∀ x_u y_u, (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape x_u y_u).length ≤ w_B.length + 1 := by
      intro x_u y_u; unfold cloneBorderDetBits; exact List.length_take_le _ _
    have h1 := signedBitsVal_abs_lt_pow _ w_B.length (hbd_len (List.replicate q.val.1.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))
    have h2 := signedBitsVal_abs_lt_pow _ w_B.length (hbd_len (List.replicate q.val.2.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)))
    have h3 := signedBitsVal_abs_lt_pow _ w_B.length (hbd_len (List.replicate q.val.1.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)))
    have h4 := signedBitsVal_abs_lt_pow _ w_B.length (hbd_len (List.replicate q.val.2.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))
    have hlt_col : (signedBitsVal (signedAddBits
        (signedMulBits (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))
          (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))))
        (signedNegBits (signedMulBits (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)))
          (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)))))).natAbs <
        2 ^ w_col.length := by
      rw [signedAddBits_val, signedNegBits_val, signedMulBits_val, signedMulBits_val, hw_col_len]
      have hm1 : (signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)) *
          signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)))).natAbs ≤
          2 ^ w_B.length * 2 ^ w_B.length := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)
      have hm2 : (signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))) *
          signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))).natAbs ≤
          2 ^ w_B.length * 2 ^ w_B.length := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_lt h3) (Nat.le_of_lt h4)
      have hpow : 2 ^ (2 * w_B.length + 2) = 4 * (2 ^ w_B.length * 2 ^ w_B.length) := by
        rw [pow_add, two_mul, pow_add]; ring
      have hpos : 0 < 2 ^ w_B.length * 2 ^ w_B.length := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have h5 := Int.natAbs_add_le
        (signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true)) *
          signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))))
        (-(signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.1.val true) (true :: (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))) *
          signedBitsVal (cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape (List.replicate q.val.2.val true) (k_u ++ n_u ++ List.replicate j.val true ++ List.replicate j.val true))))
      rw [Int.natAbs_neg] at h5
      omega
    rw [padSigned_val_of_lt w_col _ hlt_col, signedAddBits_val, signedNegBits_val, signedMulBits_val, signedMulBits_val,
      hb1F, hb2T, hb1T, hb2F]
    ring

end CloneResponseEncoding
end MMN.RandomizedQuartic
