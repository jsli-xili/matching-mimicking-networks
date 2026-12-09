/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitProgramSemanticAlignment
import MMN.CutWeightEncoding
import MMN.BitPolyRankAndRecoveryCorrect

/-! # Semantic alignment: Cleared numerator determinant and certificate weight query

Proves:
- `ProfileRep`: representation invariant for `CertificateProfile G`.
- `internalIdxMap_rep`, `borderIdxMap_rep`: `IdxMapRep` for internal and bordered index maps.
- `clearedNumeratorDetBits_val`: exact equality with `evaluateNumeratorFromBorders`.
- `queryCertWeightBits_spec`: exact equality with `profileWeightQuery`.
-/

namespace MMN.RandomizedQuartic
namespace CertificateProfileAlignment

open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyRankAndRecovery
open BitPolyStepCore BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding

/-- Representation invariant for a `CertificateProfile G` encoded as `(r_u, rowA, rowB, colA, colB)`. -/
def ProfileRep {k n : ℕ} {G : EdgeListGraph k n} (P : CertificateProfile G)
    (v_u r_u rowA rowB colA colB : List Bool) : Prop :=
  v_u.length = k + n ∧ r_u.length = P.size ∧
  rowA.length = P.size * (k + n) ∧ rowB.length = P.size * (k + n) ∧
  colA.length = P.size * (k + n) ∧ colB.length = P.size * (k + n) ∧
  (∀ (a : Fin P.size) (a_u : List Bool), a_u.length = a.val →
    (countTrue (sliceAt v_u rowA a_u)).length = (P.rows a).val.1.val ∧
    (countTrue (sliceAt v_u rowB a_u)).length = (P.rows a).val.2.val) ∧
  (∀ (b : Fin P.size) (b_u : List Bool), b_u.length = b.val →
    (countTrue (sliceAt v_u colA b_u)).length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (P.cols b).val.1).val ∧
    (countTrue (sliceAt v_u colB b_u)).length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (P.cols b).val.2).val)

/-! ## 1. `IdxMapRep` for `internalIdxMap` and bordered maps -/

theorem internalIdxMap_length (k_u n_u : List Bool) :
    (internalIdxMap k_u n_u).length = n_u.length * (k_u ++ n_u).length := by
  unfold internalIdxMap
  exact concatRows_length_of_lt _ n_u (fun _ _ => padFalse_length _ _)

theorem internalIdxMap_rep (k n : ℕ) (k_u n_u : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hk_true : ∀ b ∈ k_u, b = true) :
    IdxMapRep (Sum.inr : Fin n → Vertex k n) (k_u ++ n_u) (internalIdxMap k_u n_u) := by
  refine ⟨by simp [hk, hn], ?_⟩
  intro i i_u hi
  unfold internalIdxMap
  have hlt : i_u.length < n_u.length := by omega
  have hcongr : ∀ u v : List Bool, u.length = v.length →
      k_u ++ List.replicate u.length true = k_u ++ List.replicate v.length true := by
    intro u v huv; rw [huv]
  have hall : ∀ b ∈ k_u ++ List.replicate i_u.length true, b = true := by
    intro b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · exact hk_true b hb1
    · exact List.eq_of_mem_replicate hb2
  have hle : (k_u ++ List.replicate i_u.length true).length ≤ (k_u ++ n_u).length := by
    simp [hk, hn]; omega
  have hlen := readPaddedIdx_concatRows hlt hcongr hall hle
  unfold readPaddedIdx at hlen
  rw [hlen]
  simp [hk, hi, finSumFinEquiv, Fin.val_natAdd]

theorem borderIdxMap_rep (k n : ℕ) (k_u n_u t_u : List Bool) (t : Fin k)
    (hk : k_u.length = k) (hn : n_u.length = n) (ht : t_u.length = t.val)
    (hk_true : ∀ b ∈ k_u, b = true) (ht_true : ∀ b ∈ t_u, b = true) :
    IdxMapRep (fun i : Fin (n + 1) => Sum.elim Sum.inr (fun _ => Sum.inl t) ((borderEquiv n).symm i))
      (k_u ++ n_u) (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) t_u) := by
  refine ⟨by simp [hk, hn], ?_⟩
  intro i i_u hi
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hint_len : (internalIdxMap k_u n_u).length = n * (k_u ++ n_u).length := by
    rw [internalIdxMap_length, hn]
  by_cases hilt : i.val < n
  · have hslice : sliceAt (k_u ++ n_u) (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) t_u) i_u =
        sliceAt (k_u ++ n_u) (internalIdxMap k_u n_u) i_u := by
      unfold sliceAt
      have hle : i_u.length * (k_u ++ n_u).length + (k_u ++ n_u).length ≤ (internalIdxMap k_u n_u).length := by
        rw [hint_len]
        have h1 : (i_u.length + 1) * (k_u ++ n_u).length ≤ n * (k_u ++ n_u).length :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; exact h1
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rw [hslice]
    have hrep := (internalIdxMap_rep k n k_u n_u hk hn hk_true).2 ⟨i.val, hilt⟩ i_u hi
    rw [hrep]
    have hbe : (borderEquiv n).symm i = Sum.inl ⟨i.val, hilt⟩ := by
      apply (borderEquiv n).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [borderEquiv, finSumFinEquiv]
    dsimp only
    rw [hbe]
    rfl
  · have hieq : i.val = n := by omega
    have hslice : sliceAt (k_u ++ n_u) (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) t_u) i_u =
        padFalse (k_u ++ n_u) t_u := by
      unfold sliceAt
      rw [show i_u.length * (k_u ++ n_u).length = (internalIdxMap k_u n_u).length by rw [hint_len, hi, hieq],
        List.drop_left, List.take_of_length_le (le_of_eq (padFalse_length _ _))]
    rw [hslice, countTrue_padFalse_allTrue (k_u ++ n_u) t_u ht_true (by simp [hk, hn, ht]; omega), ht]
    have hbe : (borderEquiv n).symm i = Sum.inr () := by
      apply (borderEquiv n).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [borderEquiv, finSumFinEquiv, hieq]
    dsimp only
    rw [hbe]
    simp [finSumFinEquiv]

/-! ## 2. Helper: `signedBitsVal` magnitude bound from word length -/

private theorem binary_value_lt_pow (bs : List Bool) : Binary.value bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [Binary.value]
  | cons b tl ih =>
    have h2 : 2 ^ (b :: tl).length = 2 * 2 ^ tl.length := by rw [List.length_cons, pow_succ, mul_comm]
    rw [h2]
    cases b <;> simp only [Binary.value, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem signedBitsVal_natAbs_lt (s : List Bool) (W : ℕ) (h : s.length ≤ W + 1) :
    (signedBitsVal s).natAbs < 2 ^ W := by
  cases s with
  | nil => simp [signedBitsVal]
  | cons neg mag =>
    have hml : mag.length ≤ W := by simp at h; omega
    have hbv : Binary.value mag < 2 ^ mag.length := binary_value_lt_pow mag
    have hpow : 2 ^ mag.length ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hml
    cases neg <;> simp [signedBitsVal] <;> omega

private theorem birdDetBits_length_le (n_u w A : List Bool) :
    (birdDetBits n_u w A).length ≤ 2 * (w.length + 1) := by
  unfold birdDetBits
  cases n_u with
  | nil => rw [padDual_length]
  | cons _ t_u =>
    have hloop : ∀ (z cl : List Bool), z.length ≤ 2 * (w.length + 1) →
        (dualSignLoop w z cl).length ≤ 2 * (w.length + 1) := by
      intro z cl hz
      induction cl with
      | nil => exact hz
      | cons _ cs ih =>
        unfold dualSignLoop
        exact le_of_eq (padDual_length w _ _)
    apply hloop
    unfold matGet sliceAt
    calc (List.take ((true :: w) ++ (true :: w)).length _).length
        ≤ ((true :: w) ++ (true :: w)).length := List.length_take_le _ _
      _ = 2 * (w.length + 1) := by simp; omega

private theorem edgeListSignedEntry_eq {k n : ℕ} (G : EdgeListGraph k n) (u w : Vertex k n) :
    edgeListSignedEntry G u w =
      if G.adjacent u w = true then
        some (decide (((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).val <
                      ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) w).val), s(u, w))
      else none := by
  unfold edgeListSignedEntry
  by_cases h : G.adjacent u w = true
  · simp only [h, ite_true, Option.some.injEq, Prod.mk.injEq, and_true]; rfl
  · simp [h]

private theorem countTrue_allTrue_elems (s : List Bool) : ∀ b ∈ countTrue s, b = true := by
  induction s with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    cases x
    · exact ih
    · intro b hb
      simp only [countTrue, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · rfl
      · exact ih b hb'

/-! ## 3. `clearedNumeratorDetBits_val`: exact equality with `evaluateNumeratorFromBorders` -/

theorem clearedNumeratorDetBits_val {k n c j : ℕ} (G : EdgeListGraph k n)
    (P : CertificateProfile G) (w : EdgeLabel k n → ℕ) (wMax : ℕ)
    (hwMax : ∀ e, w e ≤ wMax)
    (k_u n_u r_u c_u j_u wWidth_u W_inner W_outer adj yTape wMat rowA rowB colA colB : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size)
    (hc : c_u.length = c) (hj : j_u.length = j)
    (hk_true : ∀ b ∈ k_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (hwMat : WeightMatRep w (k_u ++ n_u) wWidth_u wMat)
    (t : Seed (((k + n) * (k + n)) * c))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * c), yTape[idx.val]?.getD false = t idx)
    (hWin : birdEntryBits (n + 1) (c + j * wMax + 1) (n + 1) + 1 ≤ W_inner.length)
    (hWout : birdEntryBits P.size (2 * W_inner.length + 2) P.size + 1 ≤ W_outer.length) :
    let y : Sym2 (Vertex k n) → ℤ := drawEdges k n c t
    let x : EdgeLabel k n → ℤ := fun e => y e * ((2 : ℤ) ^ j) ^ w e
    signedBitsVal ((clearedNumeratorDetBits k_u n_u r_u c_u j_u wWidth_u W_inner W_outer
        adj yTape wMat rowA rowB colA colB).take (W_outer.length + 1)) =
      evaluateNumeratorFromBorders (certificateInternal G) (certificateBorder G ∘ P.rows)
        (orientedEdgeLabel ∘ P.cols) x := by
  intro y x
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hWin_n : birdEntryBits n (c + j * wMax + 1) n + 1 ≤ W_inner.length := by
    have hmono : birdEntryBits n (c + j * wMax + 1) n ≤ birdEntryBits (n + 1) (c + j * wMax + 1) (n + 1) := by
      unfold birdEntryBits
      have h1 : (1 + n + (c + j * wMax + 1)) * n ≤ (1 + (n + 1) + (c + j * wMax + 1)) * (n + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  have hint_rep := internalIdxMap_rep k n k_u n_u hk hn hk_true
  -- Define the exact r × r integer matrix of cleared numerator entries
  let A : Matrix (Fin P.size) (Fin P.size) ℤ :=
    Matrix.of fun a b =>
      evaluatedNumeratorEntry
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateInternal G))
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateBorder G (P.rows a)))
  -- Cell function inside clearedNumeratorDetBits
  let cell : List Bool → List Bool → List Bool := fun a_u b_u =>
    let ti_u := countTrue (sliceAt (k_u ++ n_u) rowA a_u)
    let tj_u := countTrue (sliceAt (k_u ++ n_u) rowB a_u)
    let rMap := internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) ti_u
    let cMap := internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) tj_u
    let ea_u := countTrue (sliceAt (k_u ++ n_u) colA b_u)
    let eb_u := countTrue (sliceAt (k_u ++ n_u) colB b_u)
    let dDual := weightedTutteDualDetBits (k_u ++ n_u) n_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
      (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)
    let hDual := weightedTutteDualDetBits (k_u ++ n_u) (true :: n_u) c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u rMap cMap
    let d0 := dDual.take (W_inner.length + 1)
    let d1 := dDual.drop (W_inner.length + 1)
    let h0 := hDual.take (W_inner.length + 1)
    let h1 := hDual.drop (W_inner.length + 1)
    let entry := signedAddBits (signedMulBits d0 h1) (signedNegBits (signedMulBits h0 d1))
    padDual W_outer entry []
  -- Prove per-entry bound and encoding
  have hcell_val : ∀ (a b : Fin P.size) (a_u b_u : List Bool), a_u.length = a.val → b_u.length = b.val →
      (A a b).natAbs ≤ 2 ^ (2 * W_inner.length + 2) ∧
      padDualVal W_outer (cell a_u b_u) = TrivSqZeroExt.inlHom ℤ ℤ (A a b) := by
    intro a b a_u b_u ha hb
    have hrow := hprof.2.2.2.2.2.2.1 a a_u ha
    have hcol := hprof.2.2.2.2.2.2.2 b b_u hb
    set ti_u := countTrue (sliceAt (k_u ++ n_u) rowA a_u)
    set tj_u := countTrue (sliceAt (k_u ++ n_u) rowB a_u)
    set ea_u := countTrue (sliceAt (k_u ++ n_u) colA b_u)
    set eb_u := countTrue (sliceAt (k_u ++ n_u) colB b_u)
    let dirA : Fin (k + n) := finSumFinEquiv (P.cols b).val.1
    let dirB : Fin (k + n) := finSumFinEquiv (P.cols b).val.2
    have hdir_lt : dirA.val < dirB.val := orientedEdge_lt (P.cols b)
    have hdirA_min : ea_u.length = min dirA.val dirB.val := by
      rw [hcol.1, Nat.min_eq_left (Nat.le_of_lt hdir_lt)]
    have hdirB_max : eb_u.length = max dirA.val dirB.val := by
      rw [hcol.2, Nat.max_eq_right (Nat.le_of_lt hdir_lt)]
    have hdirE : s((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm dirA,
        (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm dirB) = orientedEdgeLabel (P.cols b) := by
      simp [dirA, dirB, orientedEdgeLabel]
    -- Apply weightedTutteDualDetBits_val to dDual (internal) and hDual (bordered)
    have hdDual := weightedTutteDualDetBits_val (k := k) (n := n) (d := n) (c := c) (j := j)
      G Sum.inr Sum.inr w wMax hwMax
      (k_u ++ n_u) n_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
      (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)
      hv hn hc hj hadj hint_rep hint_rep hwMat t htape dirA dirB hdirA_min hdirB_max (Or.inl rfl) hWin_n
    have hrMap_rep := borderIdxMap_rep k n k_u n_u ti_u (P.rows a).val.1 hk hn hrow.1 hk_true (countTrue_allTrue_elems _)
    have hcMap_rep := borderIdxMap_rep k n k_u n_u tj_u (P.rows a).val.2 hk hn hrow.2 hk_true (countTrue_allTrue_elems _)
    have hhDual := weightedTutteDualDetBits_val (k := k) (n := n) (d := n + 1) (c := c) (j := j)
      G (fun i => Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.1) ((borderEquiv n).symm i))
      (fun i => Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.2) ((borderEquiv n).symm i))
      w wMax hwMax
      (k_u ++ n_u) (true :: n_u) c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
      (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) ti_u)
      (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) tj_u)
      hv (by simp [hn]) hc hj hadj hrMap_rep hcMap_rep hwMat t htape dirA dirB hdirA_min hdirB_max (Or.inl rfl) hWin
    simp only [ite_true, hdirE] at hdDual hhDual
    -- Connect matrix det to evaluatedDerivativeDet
    have hdDual' : padDualVal W_inner (weightedTutteDualDetBits (k_u ++ n_u) n_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
        (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)) =
        evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateInternal G) := by
      refine hdDual.trans ?_
      unfold evaluatedDerivativeDet
      refine Eq.trans ?_ (tabulatedDet_eq_det _).symm
      apply congrArg (Matrix.det : Matrix (Fin n) (Fin n) IntegerDual → IntegerDual)
      funext i' j'
      simp only [certificateInternal, edgeListSignedEntry_eq]
      by_cases had : G.adjacent (Sum.inr i') (Sum.inr j') = true
      · simp only [had, ite_true]
        by_cases hlt : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (Sum.inr i')).val <
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (Sum.inr j')).val <;>
          simp [hlt, dualVariable, x, y]
      · simp [had]
    have hhDual' : padDualVal W_inner (weightedTutteDualDetBits (k_u ++ n_u) (true :: n_u) c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
        (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) ti_u) (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) tj_u)) =
        evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateBorder G (P.rows a)) := by
      refine hhDual.trans ?_
      unfold evaluatedDerivativeDet
      refine Eq.trans ?_ (tabulatedDet_eq_det _).symm
      apply congrArg (Matrix.det : Matrix (Fin (n + 1)) (Fin (n + 1)) IntegerDual → IntegerDual)
      funext i' j'
      simp only [certificateBorder, edgeListSignedEntry_eq]
      by_cases had : G.adjacent
          (Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.1) ((borderEquiv n).symm i'))
          (Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.2) ((borderEquiv n).symm j')) = true
      · simp only [had, ite_true]
        by_cases hlt : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n))
              (Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.1) ((borderEquiv n).symm i'))).val <
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n))
              (Sum.elim Sum.inr (fun _ => Sum.inl (P.rows a).val.2) ((borderEquiv n).symm j'))).val <;>
          simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, dualVariable, x, y]; try (split_ifs <;> rfl)
      · simp [had]
    set dDualW := weightedTutteDualDetBits (k_u ++ n_u) n_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
      (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)
    set hDualW := weightedTutteDualDetBits (k_u ++ n_u) (true :: n_u) c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u
      (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) ti_u) (internalIdxMap k_u n_u ++ padFalse (k_u ++ n_u) tj_u)
    have hd0_val : signedBitsVal (dDualW.take (W_inner.length + 1)) =
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateInternal G)).fst := by
      have := congrArg TrivSqZeroExt.fst hdDual'; simpa [padDualVal] using this
    have hd1_val : signedBitsVal (dDualW.drop (W_inner.length + 1)) =
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateInternal G)).snd := by
      have := congrArg TrivSqZeroExt.snd hdDual'; simpa [padDualVal] using this
    have hh0_val : signedBitsVal (hDualW.take (W_inner.length + 1)) =
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateBorder G (P.rows a))).fst := by
      have := congrArg TrivSqZeroExt.fst hhDual'; simpa [padDualVal] using this
    have hh1_val : signedBitsVal (hDualW.drop (W_inner.length + 1)) =
        (evaluatedDerivativeDet x (orientedEdgeLabel (P.cols b)) (certificateBorder G (P.rows a))).snd := by
      have := congrArg TrivSqZeroExt.snd hhDual'; simpa [padDualVal] using this
    -- Magnitude bounds from word length of birdDetBits output (= 2*(W_inner+1))
    have hdDual_len : dDualW.length ≤ 2 * (W_inner.length + 1) := by
      unfold dDualW weightedTutteDualDetBits
      exact birdDetBits_length_le _ _ _
    have hhDual_len : hDualW.length ≤ 2 * (W_inner.length + 1) := by
      unfold hDualW weightedTutteDualDetBits
      exact birdDetBits_length_le _ _ _
    have hd0_lt : (signedBitsVal (dDualW.take (W_inner.length + 1))).natAbs < 2 ^ W_inner.length :=
      signedBitsVal_natAbs_lt _ _ (by simp)
    have hd1_lt : (signedBitsVal (dDualW.drop (W_inner.length + 1))).natAbs < 2 ^ W_inner.length :=
      signedBitsVal_natAbs_lt _ _ (by rw [List.length_drop]; omega)
    have hh0_lt : (signedBitsVal (hDualW.take (W_inner.length + 1))).natAbs < 2 ^ W_inner.length :=
      signedBitsVal_natAbs_lt _ _ (by simp)
    have hh1_lt : (signedBitsVal (hDualW.drop (W_inner.length + 1))).natAbs < 2 ^ W_inner.length :=
      signedBitsVal_natAbs_lt _ _ (by rw [List.length_drop]; omega)
    have hentry_val : signedBitsVal (signedAddBits (signedMulBits (dDualW.take (W_inner.length + 1)) (hDualW.drop (W_inner.length + 1)))
        (signedNegBits (signedMulBits (hDualW.take (W_inner.length + 1)) (dDualW.drop (W_inner.length + 1))))) = A a b := by
      rw [signedAddBits_val, signedNegBits_val, signedMulBits_val, signedMulBits_val,
        hd0_val, hh1_val, hh0_val, hd1_val]
      simp [A, evaluatedNumeratorEntry, sub_eq_add_neg]
    have hA_bound : (A a b).natAbs ≤ 2 ^ (2 * W_inner.length + 2) := by
      have h1 : (signedBitsVal (dDualW.take (W_inner.length + 1)) * signedBitsVal (hDualW.drop (W_inner.length + 1))).natAbs ≤
          2 ^ W_inner.length * 2 ^ W_inner.length := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_lt hd0_lt) (Nat.le_of_lt hh1_lt)
      have h2 : (signedBitsVal (hDualW.take (W_inner.length + 1)) * signedBitsVal (dDualW.drop (W_inner.length + 1))).natAbs ≤
          2 ^ W_inner.length * 2 ^ W_inner.length := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (Nat.le_of_lt hh0_lt) (Nat.le_of_lt hd1_lt)
      have hpow : 2 ^ W_inner.length * 2 ^ W_inner.length + 2 ^ W_inner.length * 2 ^ W_inner.length ≤
          2 ^ (2 * W_inner.length + 2) := by
        rw [← Nat.pow_add, show W_inner.length + W_inner.length = 2 * W_inner.length by omega,
          pow_add, pow_two]
        omega
      have htri : (A a b).natAbs ≤
          (signedBitsVal (dDualW.take (W_inner.length + 1)) * signedBitsVal (hDualW.drop (W_inner.length + 1))).natAbs +
          (signedBitsVal (hDualW.take (W_inner.length + 1)) * signedBitsVal (dDualW.drop (W_inner.length + 1))).natAbs := by
        have hEq : A a b = signedBitsVal (dDualW.take (W_inner.length + 1)) * signedBitsVal (hDualW.drop (W_inner.length + 1)) +
            -(signedBitsVal (hDualW.take (W_inner.length + 1)) * signedBitsVal (dDualW.drop (W_inner.length + 1))) := by
          rw [hd0_val, hh1_val, hh0_val, hd1_val]; simp [A, evaluatedNumeratorEntry, sub_eq_add_neg]
        rw [hEq]
        calc _ ≤ _ + (-(signedBitsVal (hDualW.take (W_inner.length + 1)) * signedBitsVal (dDualW.drop (W_inner.length + 1)))).natAbs :=
              Int.natAbs_add_le _ _
          _ = _ := by rw [Int.natAbs_neg]
      omega
    have hlt_Wout : (A a b).natAbs < 2 ^ W_outer.length := by
      have hlt_exp : 2 * W_inner.length + 2 < W_outer.length := by
        unfold birdEntryBits at hWout; omega
      exact lt_of_le_of_lt hA_bound (Nat.pow_lt_pow_right (by decide) hlt_exp)
    refine ⟨hA_bound, ?_⟩
    change padDualVal W_outer (padDual W_outer _ []) = _
    rw [padDual_val_of_lt W_outer _ [] (by rw [hentry_val]; exact hlt_Wout) (by simp [signedBitsVal]), hentry_val]
    ext <;> simp [signedBitsVal]
  -- Assemble MatEncodes for birdDetBits_int_val
  have hcell_len : ∀ a_u b_u, (cell a_u b_u).length = 2 * (W_outer.length + 1) :=
    fun _ _ => padDual_length _ _ _
  have hcell_congr : ∀ a1 a2 b1 b2, a1.length = a2.length → b1.length = b2.length →
      cell a1 b1 = cell a2 b2 := by
    intro a1 a2 b1 b2 ha hb
    have hsa1 : sliceAt (k_u ++ n_u) rowA a1 = sliceAt (k_u ++ n_u) rowA a2 := by unfold sliceAt; rw [ha]
    have hsb1 : sliceAt (k_u ++ n_u) rowB a1 = sliceAt (k_u ++ n_u) rowB a2 := by unfold sliceAt; rw [ha]
    have hsc1 : sliceAt (k_u ++ n_u) colA b1 = sliceAt (k_u ++ n_u) colA b2 := by unfold sliceAt; rw [hb]
    have hsd1 : sliceAt (k_u ++ n_u) colB b1 = sliceAt (k_u ++ n_u) colB b2 := by unfold sliceAt; rw [hb]
    dsimp only [cell]; rw [hsa1, hsb1, hsc1, hsd1]
  have hMA : MatEncodes P.size W_outer
      (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) r_u) r_u)
      (A.map (TrivSqZeroExt.inlHom ℤ ℤ)) := by
    intro r_u' a_u b_u ha hb hr'
    have hmg : matGet r_u' W_outer (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) r_u) r_u) a_u b_u =
        matGet r_u W_outer (concatRows (fun a_u => concatRows (fun b_u => cell a_u b_u) r_u) r_u) a_u b_u := by
      unfold matGet sliceAt; simp [hr', hr]
    rw [hmg, matGet_concatRows r_u W_outer cell hcell_len hcell_congr a_u b_u (by omega) (by omega)]
    exact (hcell_val ⟨a_u.length, ha⟩ ⟨b_u.length, hb⟩ a_u b_u rfl rfl).2
  have hA_ent : entriesBound A (2 ^ (2 * W_inner.length + 2)) :=
    fun a b => (hcell_val a b (List.replicate a.val true) (List.replicate b.val true) (by simp) (by simp)).1
  have hdet := birdDetBits_int_val r_u W_outer _ A hr hMA hA_ent hWout
  -- Match padDualVal.fst with clearedNumeratorDetBits.take (W_outer.length + 1)
  have hres : signedBitsVal ((clearedNumeratorDetBits k_u n_u r_u c_u j_u wWidth_u W_inner W_outer
      adj yTape wMat rowA rowB colA colB).take (W_outer.length + 1)) = A.det := by
    simpa [clearedNumeratorDetBits, cell, padDualVal] using hdet
  rw [hres]
  unfold evaluateNumeratorFromBorders
  rw [tabulatedDet_eq_det]
  apply congrArg Matrix.det
  ext a b
  simp [A, readMatrix, tabulateMatrix, Function.comp]

/-! ## 4. `queryCertWeightBits_spec`: exact equality with `profileWeightQuery` -/

theorem queryCertWeightBits_spec {k n c : ℕ} (G : EdgeListGraph k n)
    (P : CertificateProfile G) (w : EdgeLabel k n → ℕ) (wMax : ℕ)
    (hwMax : ∀ e, w e ≤ wMax)
    (k_u n_u r_u c_u wWidth_u adj yTape wMat rowA rowB colA colB : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size)
    (hc : c_u.length = c) (hwW : wMax + 1 ≤ wWidth_u.length) (hkn : 0 < k + n)
    (hk_true : ∀ b ∈ k_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (hwMat : WeightMatRep w (k_u ++ n_u) wWidth_u wMat)
    (t : Seed (((k + n) * (k + n)) * c))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * c), yTape[idx.val]?.getD false = t idx) :
    let y : Sym2 (Vertex k n) → ℤ := drawEdges k n c t
    let res := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wMat rowA rowB colA colB
    match profileWeightQuery G P w y (2 ^ c) with
    | none => unpackFst res = []
    | some val => unpackFst res = [true] ∧ (unpackSnd res).length = val := by
  intro y res
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hint_rep := internalIdxMap_rep k n k_u n_u hk hn hk_true
  set jP_u := evalBlockWidthNumUnary n_u r_u c_u
  set jD_u := evalBlockWidthDenUnary n_u c_u
  set bP_u := c_u ++ List.replicate (jP_u.length * wWidth_u.length) true
  set bD_u := c_u ++ List.replicate (jD_u.length * wWidth_u.length) true
  set W_inP := birdWidthUnary (true :: n_u) bP_u
  set W_outP := birdWidthUnary r_u (W_inP ++ W_inP ++ [true, true])
  set W_D := birdWidthUnary n_u bD_u
  have hjP_len : jP_u.length = evaluationBlockWidth (numeratorMassBound n P.size) (2 ^ c) (numeratorDegreeBound n P.size) := by
    have h := evalBlockWidthNumUnary_length n_u r_u c_u
    rwa [hn, hr, hc] at h
  have hjD_len : jD_u.length = evaluationBlockWidth n.factorial (2 ^ c) n := by
    have h := evalBlockWidthDenUnary_length n_u c_u
    rwa [hn, hc] at h
  have hjP_pos : 0 < jP_u.length := by simp [jP_u, evalBlockWidthNumUnary]
  have hjD_pos : 0 < jD_u.length := by simp [jD_u, evalBlockWidthDenUnary]
  -- Width bounds for birdDetBits
  have hbP_ge : c + jP_u.length * wMax + 1 ≤ bP_u.length := by
    simp only [bP_u, List.length_append, List.length_replicate, hc]
    have hmul : jP_u.length * (wMax + 1) ≤ jP_u.length * wWidth_u.length := Nat.mul_le_mul_left _ hwW
    rw [Nat.mul_succ] at hmul; omega
  have hbD_ge : c + jD_u.length * wMax + 1 ≤ bD_u.length := by
    simp only [bD_u, List.length_append, List.length_replicate, hc]
    have hmul : jD_u.length * (wMax + 1) ≤ jD_u.length * wWidth_u.length := Nat.mul_le_mul_left _ hwW
    rw [Nat.mul_succ] at hmul; omega
  have hWinP_ge : birdEntryBits (n + 1) (c + jP_u.length * wMax + 1) (n + 1) + 1 ≤ W_inP.length := by
    rw [birdWidthUnary_length]
    simp only [List.length_cons, hn, birdEntryBits]
    have hmul : (1 + (n + 1) + (c + jP_u.length * wMax + 1)) * (n + 1) ≤
        (1 + (n + 1) + bP_u.length) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hWoutP_ge : birdEntryBits P.size (2 * W_inP.length + 2) P.size + 1 ≤ W_outP.length := by
    have h := birdWidthUnary_length r_u (W_inP ++ W_inP ++ [true, true])
    have hlen : (W_inP ++ W_inP ++ [true, true]).length = 2 * W_inP.length + 2 := by simp; omega
    rw [hr, hlen] at h
    exact le_of_eq h.symm
  have hWD_ge : birdEntryBits n (c + jD_u.length * wMax + 1) n + 1 ≤ W_D.length := by
    rw [birdWidthUnary_length]
    simp only [hn, birdEntryBits]
    have hmul : (1 + n + (c + jD_u.length * wMax + 1)) * n ≤ (1 + n + bD_u.length) * n :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Evaluate numerator and denominator determinants
  have hnum_val := clearedNumeratorDetBits_val G P w wMax hwMax
    k_u n_u r_u c_u jP_u wWidth_u W_inP W_outP adj yTape wMat rowA rowB colA colB
    hk hn hr hc rfl hk_true hadj hprof hwMat t htape hWinP_ge hWoutP_ge
  have hden_dual := weightedTutteDualDetBits_val (k := k) (n := n) (d := n) (c := c) (j := jD_u.length)
    G Sum.inr Sum.inr w wMax hwMax
    (k_u ++ n_u) n_u c_u jD_u wWidth_u W_D adj yTape wMat [] [] []
    (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)
    hv hn hc rfl hadj hint_rep hint_rep hwMat t htape ⟨0, hkn⟩ ⟨0, hkn⟩
    (by simp) (by simp) (Or.inr rfl) hWD_ge
  have hden_val : signedBitsVal ((weightedTutteDualDetBits (k_u ++ n_u) n_u c_u jD_u wWidth_u W_D
      adj yTape wMat [] [] [] (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)).take (W_D.length + 1)) =
      evaluateSignedDet (certificateInternal G) (fun e => y e * ((2 : ℤ) ^ jD_u.length) ^ w e) := by
    have hfst := congrArg TrivSqZeroExt.fst hden_dual
    simp only [padDualVal, show ¬(([] : List Bool) = [true]) from by decide, ite_false] at hfst
    change signedBitsVal _ = _ at hfst
    rw [hfst]
    let M0 : Matrix (Fin n) (Fin n) ℤ := fun i' j' =>
      match certificateInternal G i' j' with
      | none => (0 : ℤ)
      | some (pos, e) => if pos then y e * ((2 : ℤ) ^ jD_u.length) ^ w e
                         else -(y e * ((2 : ℤ) ^ jD_u.length) ^ w e)
    trans TrivSqZeroExt.fst (((TrivSqZeroExt.inlHom ℤ ℤ).mapMatrix M0).det)
    · apply congrArg TrivSqZeroExt.fst
      apply congrArg (Matrix.det : Matrix (Fin n) (Fin n) IntegerDual → IntegerDual)
      funext i' j'
      change _ = (TrivSqZeroExt.inlHom ℤ ℤ) (M0 i' j')
      simp only [M0, certificateInternal, edgeListSignedEntry_eq, y]
      by_cases had : G.adjacent (Sum.inr i') (Sum.inr j') = true
      · simp only [had, ite_true]
        by_cases hlt : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (Sum.inr i')).val <
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (Sum.inr j')).val
        · simp only [hlt, decide_true, ite_true, TrivSqZeroExt.inlHom_apply]
        · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
          exact (map_neg (TrivSqZeroExt.inlHom ℤ ℤ) _).symm
      · simp [had]
    · rw [← RingHom.map_det, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
      unfold evaluateSignedDet
      refine Eq.trans ?_ (tabulatedDet_eq_det _).symm
      apply congrArg (Matrix.det : Matrix (Fin n) (Fin n) ℤ → ℤ); funext i' j'; dsimp only [M0]; cases certificateInternal G i' j' <;> rfl
  -- Match with decodeValuation_eq_decodeIntegerWeight
  set numRe := (clearedNumeratorDetBits k_u n_u r_u c_u jP_u wWidth_u W_inP W_outP adj yTape wMat rowA rowB colA colB).take (W_outP.length + 1)
  set denRe := (weightedTutteDualDetBits (k_u ++ n_u) n_u c_u jD_u wWidth_u W_D adj yTape wMat [] [] [] (internalIdxMap k_u n_u) (internalIdxMap k_u n_u)).take (W_D.length + 1)
  -- Connect to profileWeightQuery
  unfold profileWeightQuery queryCertificateWeight queryNumeratorWeight queryDetWeight
  dsimp only [res, y, queryCertWeightBits] at hnum_val hden_val ⊢
  simp only [← hjP_len, ← hjD_len]
  set numInt := evaluateNumeratorFromBorders (certificateInternal G) (certificateBorder G ∘ P.rows)
      (orientedEdgeLabel ∘ P.cols) (fun e => drawEdges k n c t e * ((2 : ℤ) ^ jP_u.length) ^ w e)
  set denInt := evaluateSignedDet (certificateInternal G) (fun e => drawEdges k n c t e * ((2 : ℤ) ^ jD_u.length) ^ w e)
  by_cases hnumZ : numInt = 0
  · have hiz : signedIsZeroBits numRe = [true] := by
      rw [signedIsZeroBits_eq, hnum_val, hnumZ]; simp
    have hnone : decodeIntegerWeight jP_u.length numInt = none := by simp [decodeIntegerWeight, hnumZ]
    dsimp only [numRe] at hiz
    rw [hnone, hiz]
    simp [Bind.bind, boolNot, boolAnd, iteBits, unpackFst_packPair]
  · have hiz : signedIsZeroBits numRe = [] := by
      rw [signedIsZeroBits_eq, hnum_val]; simp [hnumZ]
    have hpLen : (unaryDiv (leadingFalses numRe.tail) jP_u).length = padicValInt 2 numInt / jP_u.length := by
      have h := decodeValuation_eq_decodeIntegerWeight jP_u numRe hjP_pos (by rw [hnum_val]; exact hnumZ)
      rw [hnum_val] at h
      simpa [decodeIntegerWeight, hnumZ] using h
    have hsomeP : decodeIntegerWeight jP_u.length numInt = some (padicValInt 2 numInt / jP_u.length) := by
      simp [decodeIntegerWeight, hnumZ]
    rw [hsomeP]
    set pVal := padicValInt 2 numInt / jP_u.length
    by_cases hdenZ : denInt = 0
    · have hizD : signedIsZeroBits denRe = [true] := by
        rw [signedIsZeroBits_eq, hden_val, hdenZ]; simp
      have hnoneD : decodeIntegerWeight jD_u.length denInt = none := by simp [decodeIntegerWeight, hdenZ]
      dsimp only [numRe, denRe] at hiz hizD
      rw [hnoneD, hiz, hizD]
      simp [Bind.bind, boolNot, boolAnd, iteBits, unpackFst_packPair]
    · have hizD : signedIsZeroBits denRe = [] := by
        rw [signedIsZeroBits_eq, hden_val]; simp [hdenZ]
      have hdLen : (unaryDiv (leadingFalses denRe.tail) jD_u).length = padicValInt 2 denInt / jD_u.length := by
        have h := decodeValuation_eq_decodeIntegerWeight jD_u denRe hjD_pos (by rw [hden_val]; exact hdenZ)
        rw [hden_val] at h
        simpa [decodeIntegerWeight, hdenZ] using h
      have hsomeD : decodeIntegerWeight jD_u.length denInt = some (padicValInt 2 denInt / jD_u.length) := by
        simp [decodeIntegerWeight, hdenZ]
      rw [hsomeD]
      set dVal := padicValInt 2 denInt / jD_u.length
      dsimp only [numRe, denRe] at hiz hizD hpLen hdLen
      rw [hiz, hizD]
      simp only [Bind.bind, Option.bind_some, boolNot]
      have hs0 : k_u.tail.length = k - 1 := by rw [List.length_tail, hk]
      dsimp only [W_D, W_inP, W_outP, bP_u, bD_u, jP_u, jD_u] at hpLen hdLen
      have hlin : (pVal : ℤ) + (((k - 1 : ℕ) : ℤ) - 2 * (P.size : ℤ)) * (dVal : ℤ) =
          ((pVal + (k - 1) * dVal : ℕ) : ℤ) - ((2 * P.size * dVal : ℕ) : ℤ) := by
        push_cast; ring
      have hcorr_iff : (0 : ℤ) ≤ (pVal : ℤ) + (((k - 1 : ℕ) : ℤ) - 2 * (P.size : ℤ)) * (dVal : ℤ) ↔
          2 * P.size * dVal ≤ pVal + (k - 1) * dVal := by
        rw [hlin]; omega
      rw [unaryLe_eq]
      simp only [List.length_replicate, List.length_append, List.length_tail, hk, hr, hpLen, hdLen,
        show (P.size + P.size) * dVal = 2 * P.size * dVal by ring]
      by_cases hle : 2 * P.size * dVal ≤ pVal + (k - 1) * dVal
      · rw [if_pos (hcorr_iff.mpr hle), if_pos hle]
        simp only [boolAnd, iteBits_true, unpackFst_packPair, unpackSnd_packPair, true_and,
          List.length_drop, List.length_append, List.length_replicate, List.length_tail, hk, hr, hpLen, hdLen,
          show (P.size + P.size) * dVal = 2 * P.size * dVal by ring, hlin]
        omega
      · rw [if_neg (mt hcorr_iff.mp hle), if_neg hle]
        simp only [boolAnd, iteBits_false, unpackFst_packPair]

end CertificateProfileAlignment
end MMN.RandomizedQuartic
