/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyRankAndRecovery
import MMN.DualDeterminant
import MMN.NumeratorEvaluation
import MMN.DeterminantWeightQuery
import MMN.ValuationThreshold

/-! # Correctness of certificate evaluation and recovery

The dual-number determinant and integer valuation decoders agree with
the algebraic weight queries.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyRankAndRecovery

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching

/-! ## 1. Shift value and 2-adic valuation decoding -/

theorem binShiftLeft_value (shift_u mag : List Bool) :
    Binary.value (binShiftLeft shift_u mag) = Binary.value mag * 2 ^ shift_u.length := by
  unfold binShiftLeft
  induction shift_u with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, Binary.value, Bool.toNat_false, zero_add, ih, pow_succ]
    ring

theorem decodeValuation_eq_decodeIntegerWeight (j_u reWord : List Bool) (hj : 0 < j_u.length)
    (hre_nz : signedBitsVal reWord ≠ 0) :
    (unaryDiv (leadingFalses reWord.tail) j_u).length =
      (decodeIntegerWeight j_u.length (signedBitsVal reWord)).getD 0 := by
  cases reWord with
  | nil => simp [signedBitsVal] at hre_nz
  | cons neg mag =>
    have hmag_nz : Binary.value mag ≠ 0 := by
      intro hz; apply hre_nz; cases neg <;> simp [signedBitsVal, hz]
    have habs : (signedBitsVal (neg :: mag)).natAbs = Binary.value mag := by
      cases neg <;> simp [signedBitsVal]
    rw [List.tail_cons, unaryDiv_length, leadingFalses_padicVal mag hmag_nz]
    unfold decodeIntegerWeight
    simp only [hre_nz, ite_false, Option.getD_some]
    have hpv : padicValInt 2 (signedBitsVal (neg :: mag)) = padicValNat 2 (Binary.value mag) := by
      rw [padicValInt, habs]
    rw [hpv]

/-! ## 2. Representation predicates for vertex index maps and weight tables -/

def IdxMapRep {k n d : ℕ} (f : Fin d → Vertex k n) (v_u idxMap : List Bool) : Prop :=
  v_u.length = k + n ∧
  ∀ (i : Fin d) (i_u : List Bool), i_u.length = i.val →
    (countTrue (sliceAt v_u idxMap i_u)).length =
      ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (f i)).val

def WeightMatRep {k n : ℕ} (w : EdgeLabel k n → ℕ) (v_u wWidth_u wMat : List Bool) : Prop :=
  v_u.length = k + n ∧
  ∀ (a b : Fin (k + n)) (idx : List Bool),
    idx.length = (min a.val b.val) * (k + n) + max a.val b.val →
    (countTrue (sliceAt wWidth_u wMat idx)).length =
      w s(finSumFinEquiv.symm a, finSumFinEquiv.symm b)

/-! ## 3. Exact semantic refinement of `weightedTutteDualDetBits` -/

/-- Exact semantic bridge: on any submatrix `(rowF, colF)` of a graph `G`,
`weightedTutteDualDetBits` computes the exact `evaluatedDerivativeDet` (when `hasDir = [true]`)
or `(evaluateSignedDet, 0)` (when `hasDir = []`), provided `W_u` satisfies the Bird width bound. -/
theorem weightedTutteDualDetBits_val {k n d c j : ℕ}
    (G : EdgeListGraph k n)
    (rowF colF : Fin d → Vertex k n)
    (w : EdgeLabel k n → ℕ) (wMax : ℕ) (hwMax : ∀ e, w e ≤ wMax)
    (v_u d_u c_u j_u wWidth_u W_u adj yTape wMat hasDir dirA_u dirB_u rowMap colMap : List Bool)
    (hv : v_u.length = k + n) (hd : d_u.length = d) (hc : c_u.length = c) (hj : j_u.length = j)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hrow : IdxMapRep rowF v_u rowMap) (hcol : IdxMapRep colF v_u colMap)
    (hwMat : WeightMatRep w v_u wWidth_u wMat)
    (t : Seed (((k + n) * (k + n)) * c))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * c), yTape[idx.val]?.getD false = t idx)
    (dirA dirB : Fin (k + n)) (hdirA : dirA_u.length = min dirA.val dirB.val)
    (hdirB : dirB_u.length = max dirA.val dirB.val)
    (hhasDir : hasDir = [true] ∨ hasDir = [])
    (hW : birdEntryBits d (c + j * wMax + 1) d + 1 ≤ W_u.length) :
    let y := drawEdges k n c t
    let x : EdgeLabel k n → ℤ := fun e => y e * ((2 : ℤ) ^ j) ^ w e
    let dirE : EdgeLabel k n := s(finSumFinEquiv.symm dirA, finSumFinEquiv.symm dirB)
    let B : Matrix (Fin d) (Fin d) (Option (Bool × EdgeLabel k n)) := fun a b =>
      if G.adjacent (rowF a) (colF b) then
        some (decide (((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (rowF a)).val <
                      ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (colF b)).val),
              s(rowF a, colF b))
      else none
    let A : Matrix (Fin d) (Fin d) IntegerDual := fun a b =>
      match B a b with
      | none => 0
      | some (pos, e) =>
        let dv : IntegerDual :=
          if hasDir = [true] then dualVariable x dirE e else TrivSqZeroExt.inl (x e)
        if pos then dv else -dv
    padDualVal W_u (weightedTutteDualDetBits v_u d_u c_u j_u wWidth_u W_u adj yTape wMat
        hasDir dirA_u dirB_u rowMap colMap) = A.det := by
  intro y x dirE B A
  have hA_bound : dualEntriesBound A (2 ^ (c + j * wMax + 1)) := by
    intro a b; dsimp only [A, B]
    cases hadj_ab : G.adjacent (rowF a) (colF b)
    · simp [dualNorm]
    · simp only [ite_true]
      have hy_le : (y s(rowF a, colF b)).natAbs ≤ 2 ^ c := drawEdges_abs_le k n c t _
      have hx_le : (x s(rowF a, colF b)).natAbs ≤ 2 ^ (c + j * wMax) := by
        dsimp only [x]
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        rw [h2, ← pow_mul, pow_add]
        exact Nat.mul_le_mul hy_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left j (hwMax _)))
      have hdv : dualNorm (if hasDir = [true] then dualVariable x dirE s(rowF a, colF b)
            else TrivSqZeroExt.inl (x s(rowF a, colF b))) ≤ 2 ^ (c + j * wMax + 1) := by
        split_ifs
        · unfold dualVariable dualNorm; split_ifs <;>
            simp [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, pow_succ] <;> omega
        · unfold dualNorm; simp [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, pow_succ]; omega
      have hneg : ∀ d : IntegerDual, dualNorm (-d) = dualNorm d := fun d => by
        unfold dualNorm; simp [TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
      cases decide (((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (rowF a)).val <
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (colF b)).val)
      · simp only [Bool.false_eq_true, ite_false, hneg]; exact hdv
      · simp only [ite_true]; exact hdv
  let E : List Bool → List Bool → List Bool := fun i_u j_u' =>
    let u_u := countTrue (sliceAt v_u rowMap i_u)
    let wv_u := countTrue (sliceAt v_u colMap j_u')
    weightedTutteEntry v_u c_u j_u wWidth_u W_u adj yTape wMat hasDir dirA_u dirB_u u_u wv_u
  have hElen : ∀ i_u j_u', (E i_u j_u').length = 2 * (W_u.length + 1) := by
    intro i_u j_u'; dsimp only [E, weightedTutteEntry]
    cases nthBit adj (List.replicate ((countTrue (sliceAt v_u rowMap i_u)).length * v_u.length) true ++ countTrue (sliceAt v_u colMap j_u')) with
    | nil => simp only [iteBits]; exact padDual_length W_u _ _
    | cons b _ =>
      cases b with
      | false => simp only [iteBits]; exact padDual_length W_u _ _
      | true => simp only [iteBits]; exact padDual_length W_u _ _
  have hEdep : ∀ i₁ i₂ j₁ j₂, i₁.length = i₂.length → j₁.length = j₂.length → E i₁ j₁ = E i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi hj'; unfold E sliceAt; rw [hi, hj']
  have hMA : MatEncodes d W_u (concatRows (fun r => concatRows (fun c' => E r c') d_u) d_u) A := by
    intro n_u i_u j_u' hi hj' hn
    have hget : matGet n_u W_u (concatRows (fun r => concatRows (fun c' => E r c') d_u) d_u) i_u j_u' = E i_u j_u' := by
      have hm_eq : matGet n_u W_u (concatRows (fun r => concatRows (fun c' => E r c') d_u) d_u) i_u j_u' =
          matGet d_u W_u (concatRows (fun r => concatRows (fun c' => E r c') d_u) d_u) i_u j_u' := by
        unfold matGet; rw [hd, hn]
      rw [hm_eq]; exact matGet_concatRows d_u W_u E hElen hEdep i_u j_u' (by omega) (by omega)
    rw [hget]; dsimp only [E, A, B, weightedTutteEntry]
    let u_fin : Fin (k + n) := finSumFinEquiv (rowF ⟨i_u.length, hi⟩)
    let w_fin : Fin (k + n) := finSumFinEquiv (colF ⟨j_u'.length, hj'⟩)
    have hu_len := hrow.2 ⟨i_u.length, hi⟩ i_u rfl
    have hw_len := hcol.2 ⟨j_u'.length, hj'⟩ j_u' rfl
    rw [hadj.2 u_fin w_fin _ (by simp [hu_len, hw_len, hv, u_fin, w_fin]), Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases hadj_ab : G.adjacent (rowF ⟨i_u.length, hi⟩) (colF ⟨j_u'.length, hj'⟩) with
    | false =>
      simp only [Bool.false_eq_true, ite_false, iteBits_false]
      exact padDualZero_val W_u
    | true =>
      simp only [ite_true, iteBits_true]
      let wIdx := List.replicate ((unaryMin (countTrue (sliceAt v_u rowMap i_u))
            (countTrue (sliceAt v_u colMap j_u'))).length * v_u.length) true ++
            unaryMax (countTrue (sliceAt v_u rowMap i_u)) (countTrue (sliceAt v_u colMap j_u'))
      have hwt_eq : (countTrue (sliceAt wWidth_u wMat wIdx)).length =
          w s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) := by
        have h1 := hwMat.2 u_fin w_fin wIdx
          (by simp [wIdx, unaryMin_length, unaryMax_length, hu_len, hw_len, hv, u_fin, w_fin])
        simpa [u_fin, w_fin] using h1
      let magWord := binShiftLeft
          (List.replicate (j_u.length * (countTrue (sliceAt wWidth_u wMat wIdx)).length) true)
          (drawEdgeWord v_u c_u yTape (countTrue (sliceAt v_u rowMap i_u))
            (countTrue (sliceAt v_u colMap j_u')))
      have hmag_val : (Binary.value magWord : ℤ) =
          x s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) := by
        dsimp only [magWord]
        rw [binShiftLeft_value, List.length_replicate, hj, hwt_eq]
        push_cast
        rw [drawEdgeWord_value v_u c_u yTape _ _ hv hc u_fin w_fin hu_len hw_len t htape]
        simp only [u_fin, w_fin, Equiv.symm_apply_apply, x, y, ← pow_mul]
      have hmag_lt : Binary.value magWord < 2 ^ W_u.length := by
        have h1 : Binary.value magWord ≤ 2 ^ (c + j * wMax) := by
          have hy_le : (y s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩)).natAbs ≤ 2 ^ c := drawEdges_abs_le k n c t _
          have hna : Binary.value magWord = (x s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩)).natAbs := by
            rw [← hmag_val, Int.natAbs_natCast]
          rw [hna]; dsimp only [x]
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
          have h2 : (2 : ℤ).natAbs = 2 := rfl
          rw [h2, ← pow_mul, pow_add]
          exact Nat.mul_le_mul hy_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left j (hwMax _)))
        have h2 : 2 ^ (c + j * wMax) < 2 ^ W_u.length :=
          Nat.pow_lt_pow_right (by decide) (by unfold birdEntryBits at hW; omega)
        exact Nat.lt_of_le_of_lt h1 h2
      dsimp only [magWord, wIdx] at hmag_val hmag_lt
      simp only [unaryMin_length, unaryMax_length, hu_len, hw_len] at hmag_val hmag_lt
      have hdir_iff : s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) = dirE ↔
          min u_fin.val w_fin.val = min dirA.val dirB.val ∧ max u_fin.val w_fin.val = max dirA.val dirB.val := by
        have hsym : s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) = dirE ↔
            (rowF ⟨i_u.length, hi⟩ = finSumFinEquiv.symm dirA ∧ colF ⟨j_u'.length, hj'⟩ = finSumFinEquiv.symm dirB) ∨
            (rowF ⟨i_u.length, hi⟩ = finSumFinEquiv.symm dirB ∧ colF ⟨j_u'.length, hj'⟩ = finSumFinEquiv.symm dirA) :=
          Sym2.eq_iff
        rw [hsym]
        have e1 : rowF ⟨i_u.length, hi⟩ = finSumFinEquiv.symm dirA ↔ u_fin.val = dirA.val :=
          ⟨fun h => by simp [u_fin, h], fun h => by apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h⟩
        have e2 : colF ⟨j_u'.length, hj'⟩ = finSumFinEquiv.symm dirB ↔ w_fin.val = dirB.val :=
          ⟨fun h => by simp [w_fin, h], fun h => by apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h⟩
        have e3 : rowF ⟨i_u.length, hi⟩ = finSumFinEquiv.symm dirB ↔ u_fin.val = dirB.val :=
          ⟨fun h => by simp [u_fin, h], fun h => by apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h⟩
        have e4 : colF ⟨j_u'.length, hj'⟩ = finSumFinEquiv.symm dirA ↔ w_fin.val = dirA.val :=
          ⟨fun h => by simp [w_fin, h], fun h => by apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h⟩
        rw [e1, e2, e3, e4]; omega
      rw [unaryLt_eq, hu_len, hw_len, unaryEq_eq, unaryEq_eq, unaryMin_length, unaryMax_length,
        hu_len, hw_len, hdirA, hdirB]
      by_cases hpos : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (rowF ⟨i_u.length, hi⟩)).val <
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (colF ⟨j_u'.length, hj'⟩)).val <;>
      by_cases hhd : hasDir = [true] <;>
      by_cases hdm : min u_fin.val w_fin.val = min dirA.val dirB.val ∧ max u_fin.val w_fin.val = max dirA.val dirB.val
      · have hba : boolAnd [true] (boolAnd (if min u_fin.val w_fin.val = min dirA.val dirB.val then [true] else [])
            (if max u_fin.val w_fin.val = max dirA.val dirB.val then [true] else [])) = [true] := by
          rw [if_pos hdm.1, if_pos hdm.2]; rfl
        simp only [hpos, hhd, ite_true, iteBits_true, decide_true, hdir_iff.mpr hdm, dualVariable]
        rw [hba, iteBits_true, padDual_val_of_lt W_u _ _
          (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt)
          (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt)]
        ext <;> simp [signedBitsVal, hmag_val, hdir_iff.mpr hdm]
      · simp only [hpos, hhd, ite_true, iteBits_true, decide_true, ite_true, show ¬(s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) = dirE) from fun h => hdm (hdir_iff.mp h), dualVariable]
        have hba : boolAnd [true] (boolAnd (if min u_fin.val w_fin.val = min dirA.val dirB.val then [true] else [])
            (if max u_fin.val w_fin.val = max dirA.val dirB.val then [true] else [])) = [] := by
          by_cases h1 : min u_fin.val w_fin.val = min dirA.val dirB.val
          · have h2 : max u_fin.val w_fin.val ≠ max dirA.val dirB.val := fun h => hdm ⟨h1, h⟩
            simp [h1, h2, boolAnd]
          · simp [h1, boolAnd]
        rw [hba, iteBits_false, padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
        ext <;> simp [signedBitsVal, Binary.value, hmag_val, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
      · rcases hhasDir with rfl | rfl
        · exact absurd rfl hhd
        · simp only [hpos, ite_true, ite_false, iteBits_true, iteBits_false, boolAnd, decide_true]
          rw [padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
          ext <;> simp [signedBitsVal, Binary.value, hmag_val, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
      · rcases hhasDir with rfl | rfl
        · exact absurd rfl hhd
        · simp only [hpos, ite_true, ite_false, iteBits_true, iteBits_false, boolAnd, decide_true]
          rw [padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
          ext <;> simp [signedBitsVal, Binary.value, hmag_val, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
      · have hba : boolAnd [true] (boolAnd (if min u_fin.val w_fin.val = min dirA.val dirB.val then [true] else [])
            (if max u_fin.val w_fin.val = max dirA.val dirB.val then [true] else [])) = [true] := by
          rw [if_pos hdm.1, if_pos hdm.2]; rfl
        simp only [hpos, hhd, ite_true, ite_false, iteBits_true, iteBits_false, decide_false, hdir_iff.mpr hdm, dualVariable]
        rw [hba, iteBits_true, padDual_val_of_lt W_u _ _
          (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt)
          (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt)]
        ext <;> simp [signedBitsVal, hmag_val, hdir_iff.mpr hdm] <;> rfl
      · simp only [hpos, hhd, ite_false, iteBits_false, decide_false,
          ite_true, show ¬(s(rowF ⟨i_u.length, hi⟩, colF ⟨j_u'.length, hj'⟩) = dirE) from fun h => hdm (hdir_iff.mp h), dualVariable]
        have hba : boolAnd [true] (boolAnd (if min u_fin.val w_fin.val = min dirA.val dirB.val then [true] else [])
            (if max u_fin.val w_fin.val = max dirA.val dirB.val then [true] else [])) = [] := by
          by_cases h1 : min u_fin.val w_fin.val = min dirA.val dirB.val
          · have h2 : max u_fin.val w_fin.val ≠ max dirA.val dirB.val := fun h => hdm ⟨h1, h⟩
            simp [h1, h2, boolAnd]
          · simp [h1, boolAnd]
        rw [hba, iteBits_false, padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
        ext <;> simp [signedBitsVal, hmag_val] <;> rfl
      · rcases hhasDir with rfl | rfl
        · exact absurd rfl hhd
        · simp only [hpos, ite_false, iteBits_false, boolAnd, decide_false]
          rw [padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
          ext <;> simp [signedBitsVal, Binary.value, hmag_val, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
      · rcases hhasDir with rfl | rfl
        · exact absurd rfl hhd
        · simp only [hpos, ite_false, iteBits_false, boolAnd, decide_false]
          rw [padDual_val_of_lt W_u _ _ (by simp only [signedBitsVal, Int.natAbs_natCast, Int.natAbs_neg]; exact hmag_lt) (by simp only [signedBitsVal, Int.natAbs_zero]; exact Nat.two_pow_pos _)]
          ext <;> simp [signedBitsVal, Binary.value, hmag_val, TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg]
  exact birdDetBits_dual_val d_u W_u _ A hd hMA hA_bound hW

end BitPolyRankAndRecovery
end MMN.RandomizedQuartic
