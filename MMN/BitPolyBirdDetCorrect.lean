/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyBirdDet
import MMN.TabulatedDeterminant
import MMN.ArithmeticBounds

namespace MMN.RandomizedQuartic
namespace BitPolyBird

open BitPolyAlgebra BitPolyArith

private theorem dualNorm_neg' (z : IntegerDual) : dualNorm (-z) = dualNorm z := by
  simp [dualNorm]

private theorem dualNorm_add' (a b : IntegerDual) : dualNorm (a + b) ≤ dualNorm a + dualNorm b := by
  simp only [dualNorm, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  have h1 := Int.natAbs_add_le a.fst b.fst
  have h2 := Int.natAbs_add_le a.snd b.snd
  omega

private theorem dualNorm_mul' (a b : IntegerDual) : dualNorm (a * b) ≤ dualNorm a * dualNorm b := by
  simp only [dualNorm, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]
  have h1 : (a.fst * b.fst).natAbs = a.fst.natAbs * b.fst.natAbs := Int.natAbs_mul _ _
  have h2 : (a.fst * b.snd + a.snd * b.fst).natAbs ≤ a.fst.natAbs * b.snd.natAbs + a.snd.natAbs * b.fst.natAbs := by
    calc (a.fst * b.snd + a.snd * b.fst).natAbs
        ≤ (a.fst * b.snd).natAbs + (a.snd * b.fst).natAbs := Int.natAbs_add_le _ _
      _ = a.fst.natAbs * b.snd.natAbs + a.snd.natAbs * b.fst.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
  rw [h1]
  have h3 : (a.fst.natAbs + a.snd.natAbs) * (b.fst.natAbs + b.snd.natAbs) =
      a.fst.natAbs * b.fst.natAbs + a.fst.natAbs * b.snd.natAbs +
      a.snd.natAbs * b.fst.natAbs + a.snd.natAbs * b.snd.natAbs := by ring
  omega

private theorem dualNorm_sum_le' {ι : Type*} (s : Finset ι) (f : ι → IntegerDual) :
    dualNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dualNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dualNorm_add' _ _).trans (Nat.add_le_add_left ih _)

private theorem dualNorm_tail' {n : ℕ} (f : Fin n → IntegerDual) (M : ℕ)
    (hM : ∀ k, dualNorm (f k) ≤ M) (i : Fin n) :
    dualNorm (∑ k ∈ Finset.Ioi i, f k) ≤ n * M := by
  calc dualNorm (∑ k ∈ Finset.Ioi i, f k)
      ≤ ∑ k ∈ Finset.Ioi i, dualNorm (f k) := dualNorm_sum_le' _ _
    _ ≤ ∑ _k ∈ Finset.Ioi i, M := Finset.sum_le_sum (fun k _ => hM k)
    _ = (Finset.Ioi i).card * M := by simp
    _ ≤ n * M := Nat.mul_le_mul_right M ((Finset.card_le_univ _).trans (by simp))

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-! ## Semantic Correctness of `birdDetBits` -/

/-- A flat bitstring `M` encodes the `n × n` `IntegerDual` matrix `A` at cell width `w.length`
when `matGet` recovers `A i j` for every `i j : Fin n` (for any unary index strings of lengths `i, j`). -/
def MatEncodes (n : ℕ) (w M : List Bool) (A : Matrix (Fin n) (Fin n) IntegerDual) : Prop :=
  ∀ (n_u i_u j_u : List Bool) (hi : i_u.length < n) (hj : j_u.length < n),
    n_u.length = n →
    padDualVal w (matGet n_u w M i_u j_u) = A ⟨i_u.length, hi⟩ ⟨j_u.length, hj⟩

theorem dualNorm_fst_le (z : IntegerDual) : z.fst.natAbs ≤ dualNorm z :=
  Nat.le_add_right _ _

theorem dualNorm_snd_le (z : IntegerDual) : z.snd.natAbs ≤ dualNorm z :=
  Nat.le_add_left _ _

theorem padDualAdd_val_of_norm (w a b : List Bool)
    (h : dualNorm (padDualVal w a + padDualVal w b) < 2 ^ w.length) :
    padDualVal w (padDualAdd w a b) = padDualVal w a + padDualVal w b :=
  padDualAdd_val_of_lt w a b
    ((dualNorm_fst_le _).trans_lt h)
    ((dualNorm_snd_le _).trans_lt h)

theorem padDualMul_val_of_norm (w a b : List Bool)
    (h : dualNorm (padDualVal w a * padDualVal w b) < 2 ^ w.length) :
    padDualVal w (padDualMul w a b) = padDualVal w a * padDualVal w b :=
  padDualMul_val_of_lt w a b
    ((dualNorm_fst_le _).trans_lt h)
    ((dualNorm_snd_le _).trans_lt h)

theorem padDualNeg_val_of_norm (w a : List Bool)
    (h : dualNorm (padDualVal w a) < 2 ^ w.length) :
    padDualVal w (padDualNeg w a) = -padDualVal w a :=
  padDualNeg_val_of_lt w a
    ((dualNorm_fst_le _).trans_lt h)
    ((dualNorm_snd_le _).trans_lt h)

theorem dualSignLoop_val (w z cl : List Bool)
    (h : dualNorm (padDualVal w z) < 2 ^ w.length) :
    padDualVal w (dualSignLoop w z cl) = (-1 : IntegerDual) ^ cl.length * padDualVal w z := by
  induction cl with
  | nil => simp [dualSignLoop]
  | cons _ cs ih =>
    have hnorm : dualNorm (padDualVal w (dualSignLoop w z cs)) < 2 ^ w.length := by
      rw [ih]
      have hpow : ∀ k, dualNorm ((-1 : IntegerDual) ^ k * padDualVal w z) = dualNorm (padDualVal w z) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, mul_assoc, neg_one_mul, mul_neg, dualNorm_neg']
          exact ihk
      rw [hpow]; exact h
    rw [dualSignLoop, padDualNeg_val_of_norm w _ hnorm, ih, List.length_cons, pow_succ]
    ring

/-! ## Indexing into `concatRows` -/

theorem concatRows_length_eq (f : List Bool → List Bool) (rows : List Bool) (B : ℕ)
    (hB : ∀ c, (f c).length = B) :
    (concatRows f rows).length = rows.length * B := by
  induction rows with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    rw [concatRows, List.length_append, ih, hB, List.length_cons, Nat.succ_mul]

theorem sliceAt_concatRows (wB : List Bool) (f : List Bool → List Bool) (rows idx : List Bool)
    (hB : ∀ c, (f c).length = wB.length)
    (hdep : ∀ c₁ c₂, c₁.length = c₂.length → f c₁ = f c₂)
    (hlt : idx.length < rows.length) :
    sliceAt wB (concatRows f rows) idx = f idx := by
  induction rows with
  | nil => simp at hlt
  | cons _ cs ih =>
    rw [concatRows]
    by_cases heq : idx.length = cs.length
    · rw [sliceAt, heq, ← concatRows_length_eq f cs wB.length hB]
      rw [List.drop_left, List.take_of_length_le (by rw [hB])]
      exact hdep cs idx heq.symm
    · have hlt' : idx.length < cs.length := by
        simp only [List.length_cons] at hlt; omega
      have hlen : (concatRows f cs).length = cs.length * wB.length :=
        concatRows_length_eq f cs wB.length hB
      have hsub : idx.length * wB.length + wB.length ≤ (concatRows f cs).length := by
        rw [hlen]
        have h1 : idx.length + 1 ≤ cs.length := hlt'
        calc idx.length * wB.length + wB.length = (idx.length + 1) * wB.length := by ring
          _ ≤ cs.length * wB.length := Nat.mul_le_mul_right _ h1
      have hslice : sliceAt wB (concatRows f cs ++ f cs) idx = sliceAt wB (concatRows f cs) idx := by
        unfold sliceAt
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
        rw [List.length_drop]; omega
      rw [hslice]
      exact ih hlt'

theorem matGet_concatRows (n_u w : List Bool) (E : List Bool → List Bool → List Bool)
    (hElen : ∀ i_u j_u, (E i_u j_u).length = 2 * (w.length + 1))
    (hEdep : ∀ i₁ i₂ j₁ j₂, i₁.length = i₂.length → j₁.length = j₂.length → E i₁ j₁ = E i₂ j₂)
    (i_u j_u : List Bool) (hi : i_u.length < n_u.length) (hj : j_u.length < n_u.length) :
    matGet n_u w (concatRows (fun r => concatRows (fun c => E r c) n_u) n_u) i_u j_u = E i_u j_u := by
  unfold matGet
  set B := 2 * (w.length + 1)
  have hcell : ((true :: w) ++ (true :: w)).length = B := by
    simp [B]; omega
  have hrowLen : ∀ r, (concatRows (fun c => E r c) n_u).length = n_u.length * B :=
    fun r => concatRows_length_eq (fun c => E r c) n_u B (fun c => hElen r c)
  have houter := sliceAt_concatRows (List.replicate (n_u.length * B) true)
    (fun r => concatRows (fun c => E r c) n_u) n_u i_u
    (fun r => by rw [List.length_replicate]; exact hrowLen r)
    (fun r₁ r₂ hr => by
      have haux : ∀ cs, concatRows (fun c => E r₁ c) cs = concatRows (fun c => E r₂ c) cs := by
        intro cs; induction cs with
        | nil => rfl
        | cons _ ts ih => simp only [concatRows, ih, hEdep r₁ r₂ ts ts hr rfl]
      exact haux n_u)
    hi
  have hinner := sliceAt_concatRows ((true :: w) ++ (true :: w))
    (fun c => E i_u c) n_u j_u
    (fun c => by rw [hcell]; exact hElen i_u c)
    (fun c₁ c₂ hc => hEdep i_u i_u c₁ c₂ rfl hc)
    hj
  rw [← hinner, ← houter]
  unfold sliceAt
  simp only [List.length_append, List.length_replicate, hcell]
  rw [List.drop_take, List.take_take, List.drop_drop]
  have hidx_eq : i_u.length * (n_u.length * B) + j_u.length * B = (i_u.length * n_u.length + j_u.length) * B := by ring
  rw [hidx_eq]
  have hmin : min B (n_u.length * B - j_u.length * B) = B := by
    apply Nat.min_eq_left
    apply Nat.le_sub_of_add_le'
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right B hj
  rw [hmin]

/-! ## Correctness of `dualSumLoop` and `birdStepEntryBits` -/

theorem dualSumLoop_val (w : List Bool) (f : List Bool → List Bool) (g : ℕ → IntegerDual)
    (cl : List Bool)
    (hfg : ∀ k_u, k_u.length < cl.length → padDualVal w (f k_u) = g k_u.length)
    (hbound : ∑ k ∈ Finset.range cl.length, dualNorm (g k) < 2 ^ w.length) :
    padDualVal w (dualSumLoop w f cl) = ∑ k ∈ Finset.range cl.length, g k := by
  induction cl with
  | nil =>
    simp [dualSumLoop, padDualZero_val]
  | cons _ cs ih =>
    rw [dualSumLoop]
    have hlt_cs : ∑ k ∈ Finset.range cs.length, dualNorm (g k) < 2 ^ w.length := by
      rw [List.length_cons, Finset.sum_range_succ] at hbound
      omega
    have ih' := ih (fun k_u hk => hfg k_u (by simp; omega)) hlt_cs
    have hnorm_sum : dualNorm (∑ k ∈ Finset.range cs.length, g k) ≤
        ∑ k ∈ Finset.range cs.length, dualNorm (g k) := by
      induction cs.length with
      | zero => simp [dualNorm]
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (dualNorm_add' _ _).trans (Nat.add_le_add_right ihm _)
    have hnorm_add : dualNorm (padDualVal w (dualSumLoop w f cs) + padDualVal w (f cs)) < 2 ^ w.length := by
      rw [ih', hfg cs (by simp)]
      rw [List.length_cons, Finset.sum_range_succ] at hbound
      exact (dualNorm_add' _ _).trans_lt (by omega)
    rw [padDualAdd_val_of_norm w _ _ hnorm_add, ih', hfg cs (by simp), List.length_cons, Finset.sum_range_succ]

theorem sum_range_ite_gt_eq_Ioi {n : ℕ} (i : Fin n) (h : Fin n → IntegerDual) :
    (∑ k ∈ Finset.range n, if i.val < k then (if hkn : k < n then h ⟨k, hkn⟩ else 0) else 0) =
      ∑ k ∈ Finset.Ioi i, h k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioi, Fin.lt_def]
    exact (Finset.mem_filter.mp hk).2
  · intro k₁ _ k₂ _ heq
    exact congrArg Fin.val heq
  · intro k hk
    refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, ?_⟩, rfl⟩
    exact Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
  · intro k hk
    have hkn : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    simp [hkn]

theorem sum_range_ite_gt_norm_le {n : ℕ} (i : Fin n) (h : Fin n → IntegerDual) (M : ℕ)
    (hM : ∀ k, dualNorm (h k) ≤ M) :
    (∑ k ∈ Finset.range n, dualNorm (if i.val < k then (if hkn : k < n then h ⟨k, hkn⟩ else 0) else 0)) ≤ n * M := by
  calc
    (∑ k ∈ Finset.range n, dualNorm (if i.val < k then (if hkn : k < n then h ⟨k, hkn⟩ else 0) else 0))
        ≤ ∑ _k ∈ Finset.range n, M := by
          apply Finset.sum_le_sum
          intro k _
          split_ifs with h1 h2
          · exact hM ⟨k, h2⟩
          · simp [dualNorm]
          · simp [dualNorm]
    _ = n * M := by simp

theorem birdStepEntryBits_val {n : ℕ} (n_u w M_A M_F : List Bool)
    (A F : Matrix (Fin n) (Fin n) IntegerDual) (B C : ℕ)
    (hn : n_u.length = n)
    (hMA : MatEncodes n w M_A A) (hMF : MatEncodes n w M_F F)
    (hA : dualEntriesBound A B) (hF : dualEntriesBound F C)
    (hBpos : 1 ≤ B)
    (hW : 2 * n * C * B < 2 ^ w.length)
    (i_u j_u : List Bool) (hi : i_u.length < n) (hj : j_u.length < n) :
    padDualVal w (birdStepEntryBits n_u w M_A M_F i_u j_u) =
      BirdDet.Spec.stepEntry A F ⟨i_u.length, hi⟩ ⟨j_u.length, hj⟩ := by
  set i : Fin n := ⟨i_u.length, hi⟩
  set j : Fin n := ⟨j_u.length, hj⟩
  have hnC_lt : n * C < 2 ^ w.length := by
    have h1 : n * C ≤ 2 * n * C * B := by
      calc n * C = 1 * (n * C) * 1 := by ring
        _ ≤ 2 * (n * C) * B := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hBpos
        _ = 2 * n * C * B := by ring
    omega
  have hnCB_lt : n * (C * B) < 2 ^ w.length := by
    have : n * (C * B) ≤ 2 * n * C * B := by
      have h1 : 2 * n * C * B = n * (C * B) + n * (C * B) := by ring
      omega
    omega
  -- Evaluate diagSum
  let gDiag : ℕ → IntegerDual := fun k =>
    if i.val < k then (if hkn : k < n then F ⟨k, hkn⟩ ⟨k, hkn⟩ else 0) else 0
  have hdiag : padDualVal w (dualSumLoop w (fun k_u =>
      match unaryLt i_u k_u with
      | true :: _ => matGet n_u w M_F k_u k_u
      | _ => padDualZero w) n_u) = ∑ k ∈ Finset.Ioi i, F k k := by
    have hfg : ∀ k_u, k_u.length < n_u.length →
        padDualVal w (match unaryLt i_u k_u with
          | true :: _ => matGet n_u w M_F k_u k_u
          | _ => padDualZero w) = gDiag k_u.length := by
      intro k_u hk
      have hkn : k_u.length < n := by omega
      rw [unaryLt_eq]
      by_cases hlt : i_u.length < k_u.length
      · simp only [hlt, decide_true, gDiag, i, hkn, ↓reduceDIte, ↓reduceIte]
        exact hMF n_u k_u k_u hkn hkn hn
      · simp only [hlt, decide_false, gDiag, i, ↓reduceIte]
        exact padDualZero_val w
    have hbound : ∑ k ∈ Finset.range n_u.length, dualNorm (gDiag k) < 2 ^ w.length := by
      rw [hn]
      exact (sum_range_ite_gt_norm_le i (fun k => F k k) C (fun k => hF k k)).trans_lt hnC_lt
    rw [dualSumLoop_val w _ gDiag n_u hfg hbound, hn]
    exact sum_range_ite_gt_eq_Ioi i (fun k => F k k)
  -- Evaluate prodSum
  let gProd : ℕ → IntegerDual := fun k =>
    if i.val < k then (if hkn : k < n then F i ⟨k, hkn⟩ * A ⟨k, hkn⟩ j else 0) else 0
  have hprod : padDualVal w (dualSumLoop w (fun k_u =>
      match unaryLt i_u k_u with
      | true :: _ => padDualMul w (matGet n_u w M_F i_u k_u) (matGet n_u w M_A k_u j_u)
      | _ => padDualZero w) n_u) = ∑ k ∈ Finset.Ioi i, F i k * A k j := by
    have hfg : ∀ k_u, k_u.length < n_u.length →
        padDualVal w (match unaryLt i_u k_u with
          | true :: _ => padDualMul w (matGet n_u w M_F i_u k_u) (matGet n_u w M_A k_u j_u)
          | _ => padDualZero w) = gProd k_u.length := by
      intro k_u hk
      have hkn : k_u.length < n := by omega
      rw [unaryLt_eq]
      by_cases hlt : i_u.length < k_u.length
      · simp only [hlt, decide_true, gProd, i, hkn, ↓reduceDIte, ↓reduceIte]
        have hFik := hMF n_u i_u k_u hi hkn hn
        have hAkj := hMA n_u k_u j_u hkn hj hn
        have hmul_norm : dualNorm (padDualVal w (matGet n_u w M_F i_u k_u) *
            padDualVal w (matGet n_u w M_A k_u j_u)) < 2 ^ w.length := by
          rw [hFik, hAkj]
          have hCB : C * B ≤ n * (C * B) := by
            have hn1 : 1 ≤ n := by omega
            calc C * B = 1 * (C * B) := by ring
              _ ≤ n * (C * B) := Nat.mul_le_mul_right _ hn1
          exact ((dualNorm_mul' _ _).trans (Nat.mul_le_mul (hF _ _) (hA _ _))).trans_lt (hCB.trans_lt hnCB_lt)
        rw [padDualMul_val_of_norm w _ _ hmul_norm, hFik, hAkj]
      · simp only [hlt, decide_false, gProd, i, ↓reduceIte]
        exact padDualZero_val w
    have hbound : ∑ k ∈ Finset.range n_u.length, dualNorm (gProd k) < 2 ^ w.length := by
      rw [hn]
      exact (sum_range_ite_gt_norm_le i (fun k => F i k * A k j) (C * B)
        (fun k => (dualNorm_mul' _ _).trans (Nat.mul_le_mul (hF i k) (hA k j)))).trans_lt hnCB_lt
    rw [dualSumLoop_val w _ gProd n_u hfg hbound, hn]
    exact sum_range_ite_gt_eq_Ioi i (fun k => F i k * A k j)
  -- Combine diagSum and prodSum
  unfold birdStepEntryBits
  dsimp only
  have hdiagNorm : dualNorm (∑ k ∈ Finset.Ioi i, F k k) ≤ n * C :=
    dualNorm_tail' (fun k => F k k) C (fun k => hF k k) i
  have hprodNorm : dualNorm (∑ k ∈ Finset.Ioi i, F i k * A k j) ≤ n * (C * B) :=
    dualNorm_tail' (fun k => F i k * A k j) (C * B)
      (fun k => (dualNorm_mul' _ _).trans (Nat.mul_le_mul (hF i k) (hA k j))) i
  have hneg : padDualVal w (padDualNeg w (dualSumLoop w (fun k_u =>
      match unaryLt i_u k_u with
      | true :: _ => matGet n_u w M_F k_u k_u
      | _ => padDualZero w) n_u)) = -(∑ k ∈ Finset.Ioi i, F k k) := by
    rw [padDualNeg_val_of_norm w _ (by rw [hdiag]; exact hdiagNorm.trans_lt hnC_lt), hdiag]
  have hAij := hMA n_u i_u j_u hi hj hn
  have hterm1_norm : dualNorm (-(∑ k ∈ Finset.Ioi i, F k k) * A i j) ≤ n * C * B := by
    exact (dualNorm_mul' _ _).trans (Nat.mul_le_mul (by rwa [dualNorm_neg']) (hA i j))
  have hterm1_lt : n * C * B < 2 ^ w.length := by
    have h2 : 2 * n * C * B = (n * C * B) + (n * C * B) := by ring
    rw [h2] at hW; omega
  have hterm1 : padDualVal w (padDualMul w (padDualNeg w (dualSumLoop w (fun k_u =>
      match unaryLt i_u k_u with
      | true :: _ => matGet n_u w M_F k_u k_u
      | _ => padDualZero w) n_u)) (matGet n_u w M_A i_u j_u)) = -(∑ k ∈ Finset.Ioi i, F k k) * A i j := by
    rw [padDualMul_val_of_norm w _ _ (by rw [hneg, hAij]; exact hterm1_norm.trans_lt hterm1_lt), hneg, hAij]
  have htotal_norm : dualNorm (-(∑ k ∈ Finset.Ioi i, F k k) * A i j + ∑ k ∈ Finset.Ioi i, F i k * A k j) < 2 ^ w.length := by
    refine (dualNorm_add' _ _).trans_lt ?_
    have : n * C * B + n * (C * B) = 2 * n * C * B := by ring
    omega
  have hgoal : padDualVal w (padDualAdd w
      (padDualMul w (padDualNeg w (dualSumLoop w (fun k_u =>
        match unaryLt i_u k_u with
        | true :: _ => matGet n_u w M_F k_u k_u
        | _ => padDualZero w) n_u)) (matGet n_u w M_A i_u j_u))
      (dualSumLoop w (fun k_u =>
        match unaryLt i_u k_u with
        | true :: _ => padDualMul w (matGet n_u w M_F i_u k_u) (matGet n_u w M_A k_u j_u)
        | _ => padDualZero w) n_u)) =
      -(∑ k ∈ Finset.Ioi i, F k k) * A i j + ∑ k ∈ Finset.Ioi i, F i k * A k j := by
    rw [padDualAdd_val_of_norm w _ _ (by rw [hterm1, hprod]; exact htotal_norm), hterm1, hprod]
  rw [BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
  exact hgoal

theorem birdStepEntryBits_dep (n_u w M_A M_F : List Bool)
    (i₁ i₂ j₁ j₂ : List Bool) (hi : i₁.length = i₂.length) (hj : j₁.length = j₂.length) :
    birdStepEntryBits n_u w M_A M_F i₁ j₁ = birdStepEntryBits n_u w M_A M_F i₂ j₂ := by
  have hmat : ∀ M a₁ a₂ b₁ b₂, a₁.length = a₂.length → b₁.length = b₂.length →
      matGet n_u w M a₁ b₁ = matGet n_u w M a₂ b₂ := by
    intro M a₁ a₂ b₁ b₂ ha hb
    unfold matGet sliceAt
    simp only [List.length_append, List.length_replicate, ha, hb]
  have hult : ∀ a₁ a₂ k, a₁.length = a₂.length → unaryLt a₁ k = unaryLt a₂ k := by
    intro a₁ a₂ k ha; rw [unaryLt_eq, unaryLt_eq, ha]
  have hsum : ∀ (f₁ f₂ : List Bool → List Bool) cl,
      (∀ k, f₁ k = f₂ k) → dualSumLoop w f₁ cl = dualSumLoop w f₂ cl := by
    intro f₁ f₂ cl hf; induction cl with
    | nil => rfl
    | cons _ cs ih => simp only [dualSumLoop, ih, hf]
  unfold birdStepEntryBits
  dsimp only
  congr 1
  · congr 1
    · congr 1
      apply hsum
      intro k
      rw [hult i₁ i₂ k hi]
    · exact hmat M_A i₁ i₂ j₁ j₂ hi hj
  · apply hsum
    intro k
    rw [hult i₁ i₂ k hi]
    cases unaryLt i₂ k with
    | nil => rfl
    | cons b _ =>
      cases b
      · rfl
      · dsimp only
        rw [hmat M_F i₁ i₂ k k hi rfl, hmat M_A k k j₁ j₂ rfl hj]

theorem birdStepMatBits_encodes {n : ℕ} (n_u w M_A M_F : List Bool)
    (A F : Matrix (Fin n) (Fin n) IntegerDual) (B C : ℕ)
    (hn : n_u.length = n)
    (hMA : MatEncodes n w M_A A) (hMF : MatEncodes n w M_F F)
    (hA : dualEntriesBound A B) (hF : dualEntriesBound F C)
    (hBpos : 1 ≤ B)
    (hW : 2 * n * C * B < 2 ^ w.length) :
    MatEncodes n w (birdStepMatBits n_u w M_A M_F) (BirdDet.Spec.stepEntry A F) := by
  intro n_u' i_u j_u hi hj hn'
  have hmat_eq : matGet n_u' w (birdStepMatBits n_u w M_A M_F) i_u j_u =
      matGet n_u w (birdStepMatBits n_u w M_A M_F) i_u j_u := by
    unfold matGet sliceAt
    simp only [List.length_append, List.length_replicate, hn, hn']
  rw [hmat_eq]
  unfold birdStepMatBits
  rw [matGet_concatRows n_u w (birdStepEntryBits n_u w M_A M_F)
    (fun r c => birdStepEntryBits_length n_u w M_A M_F r c)
    (fun r₁ r₂ c₁ c₂ hr hc => birdStepEntryBits_dep n_u w M_A M_F r₁ r₂ c₁ c₂ hr hc)
    i_u j_u (by omega) (by omega)]
  exact birdStepEntryBits_val n_u w M_A M_F A F B C hn hMA hMF hA hF hBpos hW i_u j_u hi hj

/-! ## Correctness of `birdTableBits` and `birdDetBits` -/

theorem birdTableBits_encodes {n b : ℕ} (n_u w M_A cl : List Bool)
    (A : Matrix (Fin n) (Fin n) IntegerDual)
    (hn : n_u.length = n)
    (hMA : MatEncodes n w M_A A)
    (hA : dualEntriesBound A (2 ^ b))
    (hcl : cl.length ≤ n)
    (hW : birdEntryBits n b n + 1 ≤ w.length) :
    MatEncodes n w (birdTableBits n_u w M_A cl) (readMatrix (birdTable A cl.length)) := by
  induction cl with
  | nil =>
    simp only [birdTableBits, List.length_nil, readMatrix_birdTable, Function.iterate_zero, id_eq]
    exact hMA
  | cons _ cs ih =>
    have hcs_le : cs.length ≤ n := by simp at hcl; omega
    have ih' := ih hcs_le
    rw [birdTableBits, List.length_cons, readMatrix_birdTable, Function.iterate_succ_apply',
      ← readMatrix_birdTable A cs.length]
    have hFbound : dualEntriesBound (readMatrix (birdTable A cs.length)) (2 ^ birdEntryBits n b cs.length) :=
      dualBirdTable_binary A b cs.length hA
    have hWstep : 2 * n * 2 ^ birdEntryBits n b cs.length * 2 ^ b < 2 ^ w.length := by
      have h1 : 2 * n * 2 ^ b ≤ 2 ^ (1 + n + b) := by
        rw [pow_add, pow_add, pow_one]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (nat_le_two_pow n))
      have h2 : 2 * n * 2 ^ birdEntryBits n b cs.length * 2 ^ b ≤ 2 ^ birdEntryBits n b (cs.length + 1) := by
        have heq : 2 * n * 2 ^ birdEntryBits n b cs.length * 2 ^ b =
            2 ^ birdEntryBits n b cs.length * (2 * n * 2 ^ b) := by ring
        rw [heq]
        have hbits : birdEntryBits n b (cs.length + 1) = birdEntryBits n b cs.length + (1 + n + b) := by
          unfold birdEntryBits; ring
        rw [hbits, pow_add]
        exact Nat.mul_le_mul_left _ h1
      have h3 : birdEntryBits n b (cs.length + 1) < w.length := by
        have hmono : birdEntryBits n b (cs.length + 1) ≤ birdEntryBits n b n := by
          unfold birdEntryBits
          have : cs.length + 1 ≤ n := by simpa using hcl
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) b
        omega
      exact h2.trans_lt (Nat.pow_lt_pow_right (by decide) h3)
    exact birdStepMatBits_encodes n_u w M_A (birdTableBits n_u w M_A cs) A
      (readMatrix (birdTable A cs.length)) (2 ^ b) (2 ^ birdEntryBits n b cs.length)
      hn hMA ih' hA hFbound (Nat.one_le_pow b 2 (by decide)) hWstep

/-- Main semantic correctness theorem: `birdDetBits` computes `A.det` exactly over `IntegerDual`. -/
theorem birdDetBits_dual_val {n b : ℕ} (n_u w M_A : List Bool)
    (A : Matrix (Fin n) (Fin n) IntegerDual)
    (hn : n_u.length = n)
    (hMA : MatEncodes n w M_A A)
    (hA : dualEntriesBound A (2 ^ b))
    (hW : birdEntryBits n b n + 1 ≤ w.length) :
    padDualVal w (birdDetBits n_u w M_A) = A.det := by
  cases n_u with
  | nil =>
    subst hn
    simp only [birdDetBits]
    have h1 : padDualVal w (padDual w [false, true] []) = 1 := by
      have hw1 : 1 ≤ w.length := by omega
      have hlt1 : (signedBitsVal [false, true]).natAbs < 2 ^ w.length := by
        have : (signedBitsVal [false, true]).natAbs = 1 := by
          simp [signedBitsVal, Binary.value]
        rw [this]
        exact Nat.one_lt_two_pow (by omega)
      have hlt0 : (signedBitsVal []).natAbs < 2 ^ w.length := by
        simp [signedBitsVal]
      rw [padDual_val_of_lt w _ _ hlt1 hlt0]
      ext
      · simp [signedBitsVal, Binary.value]
      · simp [signedBitsVal, Binary.value]
    rw [h1, Matrix.det_fin_zero]
  | cons hd tl =>
    simp only [birdDetBits]
    have htl_len : tl.length + 1 = n := by simpa using hn
    have henc := birdTableBits_encodes (hd :: tl) w M_A tl A hn hMA hA (by omega) hW
    have h0 : (0 : ℕ) < n := by omega
    have hz := henc (hd :: tl) [] [] h0 h0 hn
    have hz_norm : dualNorm (padDualVal w (matGet (hd :: tl) w (birdTableBits (hd :: tl) w M_A tl) [] [])) < 2 ^ w.length := by
      rw [hz]
      have hbound := dualBirdTable_binary A b tl.length hA ⟨0, h0⟩ ⟨0, h0⟩
      have hlt : birdEntryBits n b tl.length < w.length := by
        unfold birdEntryBits at hW ⊢
        have : tl.length ≤ n := by omega
        have := Nat.mul_le_mul_left (1 + n + b) this
        omega
      exact hbound.trans_lt (Nat.pow_lt_pow_right (by decide) hlt)
    rw [dualSignLoop_val w _ tl hz_norm, hz]
    rw [← tabulatedDet_eq_det A]
    cases n with
    | zero => omega
    | succ m =>
      have hm : tl.length = m := by omega
      subst hm
      simp [tabulatedDet, BirdDet.Spec.stepEntry]

/-- Corollary for integer matrices `A : Matrix (Fin n) (Fin n) ℤ`:
embedding `A` into `IntegerDual` via `TrivSqZeroExt.inlHom ℤ ℤ` recovers `A.det` in the `.fst` slot. -/
theorem birdDetBits_int_val {n b : ℕ} (n_u w M_A : List Bool)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hn : n_u.length = n)
    (hMA : MatEncodes n w M_A (A.map (TrivSqZeroExt.inlHom ℤ ℤ)))
    (hA : entriesBound A (2 ^ b))
    (hW : birdEntryBits n b n + 1 ≤ w.length) :
    (padDualVal w (birdDetBits n_u w M_A)).fst = A.det := by
  have hdualA : dualEntriesBound (A.map (TrivSqZeroExt.inlHom ℤ ℤ)) (2 ^ b) := by
    intro i j
    simp only [Matrix.map_apply, dualNorm, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, Int.natAbs_zero, add_zero]
    exact hA i j
  have hdet := birdDetBits_dual_val n_u w M_A (A.map (TrivSqZeroExt.inlHom ℤ ℤ)) hn hMA hdualA hW
  rw [hdet, show A.map (TrivSqZeroExt.inlHom ℤ ℤ) = (TrivSqZeroExt.inlHom ℤ ℤ).mapMatrix A from rfl, ← RingHom.map_det]
  simp

/-- Unary width `birdEntryBits n b n + 1` computed in `BitPoly` from unary `n_u` and `b_u`. -/
def birdWidthUnary (n_u b_u : List Bool) : List Bool :=
  true :: (b_u ++ List.replicate ((true :: (n_u ++ b_u)).length * n_u.length) true)

theorem birdWidthUnary_length (n_u b_u : List Bool) :
    (birdWidthUnary n_u b_u).length = birdEntryBits n_u.length b_u.length n_u.length + 1 := by
  simp [birdWidthUnary, birdEntryBits]; omega

theorem birdWidthUnary_bitPoly {m : ℕ} {fn fb : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hb : BitPoly fb) :
    BitPoly (fun v => birdWidthUnary (fn v) (fb v)) := by
  unfold birdWidthUnary
  exact BitPoly.cons true (BitPoly.append hb
    (BitPoly.unaryMul (BitPoly.cons true (BitPoly.append hn hb)) hn))

end BitPolyBird
end MMN.RandomizedQuartic
