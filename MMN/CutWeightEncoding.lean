/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyStepEngines
import MMN.BitPolyAlignKit

/-! # Bitstring integral flow and cut weights
-/

namespace MMN.RandomizedQuartic
namespace CutWeightEncoding

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyCutSolver BitPolyStepEngines BitPolyAlignKit

/-! ## Helper lemmas for `concatRows` and `sMatGet` -/

theorem sMatGet_concatRows_eq {d : ℕ} (w_u d_u : List Bool) (hd : d_u.length = d)
    (cell : List Bool → List Bool → List Bool)
    (hcell_len : ∀ u v, u.length < d → v.length < d → (cell u v).length = w_u.length + 1)
    (hcell_congr : ∀ u1 u2 v1 v2, u1.length = u2.length → v1.length = v2.length →
      u1.length < d → v1.length < d → cell u1 v1 = cell u2 v2)
    (u v : Fin d) (u_u v_u : List Bool) (hu : u_u.length = u.val) (hv : v_u.length = v.val) :
    sMatGet d_u w_u (concatRows (fun a => concatRows (fun b => cell a b) d_u) d_u) u_u v_u =
      cell u_u v_u := by
  let B := w_u.length + 1
  let rowFn : List Bool → List Bool := fun a => concatRows (fun b => cell a b) d_u
  have hrow_len : ∀ a, a.length < d → (rowFn a).length = d * B := by
    intro a ha
    have h := concatRows_length_of_lt (fun b => cell a b) d_u (fun b hb => hcell_len a b ha (by omega))
    rw [h, hd]
  have hmat_flat : concatRows rowFn d_u =
      (List.finRange d).flatMap (fun i =>
        (List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true))) := by
    rw [RandomizedRestoration.concatRows_eq_flatMap rowFn
      (fun i => if hi : i < d then
        (List.finRange d).flatMap (fun j => cell (List.replicate i true) (List.replicate j.val true))
        else []) d_u]
    · rw [hd]; congr 1; funext i; rw [dif_pos i.isLt]
    · intro a ha; have had : a.length < d := by omega
      rw [dif_pos had]
      dsimp only [rowFn]
      rw [RandomizedRestoration.concatRows_eq_flatMap (fun b => cell a b)
        (fun j => if hj : j < d then cell (List.replicate a.length true) (List.replicate j true) else []) d_u]
      · rw [hd]; congr 1; funext j; rw [dif_pos j.isLt]
      · intro b hb; have hbd : b.length < d := by omega
        rw [dif_pos hbd]
        exact hcell_congr a (List.replicate a.length true) b (List.replicate b.length true)
          (by simp) (by simp) had hbd
  have hsplit_fin : ∀ x : Fin d, List.finRange d = (List.finRange d).take x.val ++ x :: (List.finRange d).drop (x.val + 1) := by
    intro x
    have hmin : min x.val d = x.val := Nat.min_eq_left (Nat.le_of_lt x.isLt)
    apply List.ext_getElem
    · simp [hmin]; omega
    · intro idx h1 h2
      simp only [List.getElem_finRange]
      by_cases hlt' : idx < x.val
      · rw [List.getElem_append_left (by simp [hmin, hlt'])]; simp
      · rw [List.getElem_append_right (by simp [hmin]; omega)]
        by_cases heq : idx = x.val
        · subst heq; simp [hmin]
        · rw [List.getElem_cons]
          split_ifs with h0
          · exfalso; simp only [List.length_take, List.length_finRange, hmin] at h0; omega
          · simp only [List.getElem_drop, List.getElem_finRange, List.length_take, List.length_finRange, hmin] at h0 ⊢
            apply Fin.ext; dsimp; omega
  have hrow_flat_len : ∀ idx < d,
      ((List.finRange d).flatMap (fun j => cell (List.replicate idx true) (List.replicate j.val true))).length = d * B := by
    intro idx hidx
    rw [List.length_flatMap]
    have hm2 : ((List.finRange d).map (fun j => (cell (List.replicate idx true) (List.replicate j.val true)).length)) =
        List.replicate d B := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.length_replicate] at hj2
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
        exact hcell_len _ _ (by simp [hidx]) (by simp [hj2])
    rw [hm2, List.sum_replicate, smul_eq_mul]
  have hlen_u : (((List.finRange d).take u.val).flatMap (fun i =>
      (List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true)))).length =
      u.val * (d * B) := by
    rw [List.length_flatMap]
    have hm : (((List.finRange d).take u.val).map (fun i =>
        ((List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true))).length)) =
        List.replicate u.val (d * B) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt u.isLt)]
      · intro idx h1 h2
        simp only [List.length_replicate] at h2
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_replicate]
        exact hrow_flat_len idx (Nat.lt_trans h2 u.isLt)
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hlen_v : (((List.finRange d).take v.val).flatMap
      (fun j => cell (List.replicate u.val true) (List.replicate j.val true))).length = v.val * B := by
    rw [List.length_flatMap]
    have hm : (((List.finRange d).take v.val).map (fun j =>
        (cell (List.replicate u.val true) (List.replicate j.val true)).length)) = List.replicate v.val B := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt v.isLt)]
      · intro j hj1 hj2
        simp only [List.length_replicate] at hj2
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_replicate]
        exact hcell_len _ _ (by simp [u.isLt]) (by simp [Nat.lt_trans hj2 v.isLt])
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hrow_slice : sliceAt (List.replicate (d_u.length * (w_u.length + 1)) true)
      (concatRows rowFn d_u) u_u =
      (List.finRange d).flatMap (fun j => cell (List.replicate u.val true) (List.replicate j.val true)) := by
    unfold sliceAt
    rw [hmat_flat]
    simp only [List.length_replicate, hu, hd]
    have houter : (List.finRange d).flatMap (fun i =>
        (List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true))) =
        ((List.finRange d).take u.val).flatMap (fun i =>
          (List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true))) ++
        ((List.finRange d).flatMap (fun j => cell (List.replicate u.val true) (List.replicate j.val true)) ++
         ((List.finRange d).drop (u.val + 1)).flatMap (fun i =>
          (List.finRange d).flatMap (fun j => cell (List.replicate i.val true) (List.replicate j.val true)))) := by
      conv_lhs => arg 2; rw [hsplit_fin u]
      rw [List.flatMap_append, List.flatMap_cons]
    rw [houter]
    rw [show u.val * (d * (w_u.length + 1)) = u.val * (d * B) from rfl, ← hlen_u, List.drop_left]
    have hrl : ((List.finRange d).flatMap (fun j => cell (List.replicate u.val true) (List.replicate j.val true))).length =
        d * (w_u.length + 1) := hrow_flat_len u.val u.isLt
    exact List.take_left' hrl
  unfold sMatGet
  change sliceAt (true :: w_u) (sliceAt (List.replicate (d_u.length * (w_u.length + 1)) true) (concatRows rowFn d_u) u_u) v_u = _
  rw [hrow_slice]
  unfold sliceAt
  simp only [List.length_cons, hv]
  conv_lhs => rw [hsplit_fin v, List.flatMap_append, List.flatMap_cons]
  rw [show v.val * (w_u.length + 1) = v.val * B from rfl, ← hlen_v, List.drop_left]
  have hcl : (cell (List.replicate u.val true) (List.replicate v.val true)).length = w_u.length + 1 :=
    hcell_len _ _ (by simp [u.isLt]) (by simp [v.isLt])
  rw [List.take_left' hcl]
  exact hcell_congr _ _ _ _ (by simp [hu]) (by simp [hv]) (by simp [u.isLt]) (by simp [v.isLt])

/-! ## 1. `augmentFlowBits` preserves `SMatRep` with `CutSearch.pathIncrement` -/

theorem augmentFlowBits_rep {d : ℕ} (f : Fin d → Fin d → ℤ) (p : List (Fin d))
    (d_u w_u flowMat arcMat : List Bool)
    (hd : d_u.length = d) (hw : 2 ≤ w_u.length)
    (hfl : SMatRep f d_u w_u flowMat)
    (harc : ∀ (u v : Fin d) (idx : List Bool), idx.length = u.val * d + v.val →
      nthBit arcMat idx = if (v, u) ∈ CutSearch.pathArcs p then [true] else [])
    (hbound : ∀ u v : Fin d, (f u v).natAbs + 2 < 2 ^ w_u.length) :
    SMatRep (fun u v => f u v + CutSearch.pathIncrement p u v) d_u w_u
      (augmentFlowBits d_u w_u flowMat arcMat) := by
  have hone_val : signedBitsVal (padSigned w_u [false, true]) = 1 := by
    rw [padSigned_val w_u [false, true] (by simp; omega)]
    simp [signedBitsVal, Binary.value]
  have hneg_val : signedBitsVal (padSigned w_u [true, true]) = -1 := by
    rw [padSigned_val w_u [true, true] (by simp; omega)]
    simp [signedBitsVal, Binary.value]
  let cell : List Bool → List Bool → List Bool := fun u_u v_u =>
    let cur := sMatGet d_u w_u flowMat u_u v_u
    let fwd := nthBit arcMat (List.replicate (u_u.length * d_u.length) true ++ v_u)
    let bwd := nthBit arcMat (List.replicate (v_u.length * d_u.length) true ++ u_u)
    let d1 := iteBits fwd (padSignedAdd w_u cur (padSigned w_u [false, true])) cur
    iteBits bwd (padSignedAdd w_u d1 (padSigned w_u [true, true])) d1
  have hsMat_len : ∀ u_u v_u, u_u.length < d → v_u.length < d →
      (sMatGet d_u w_u flowMat u_u v_u).length = w_u.length + 1 := by
    intro u_u v_u hu hv
    unfold sMatGet sliceAt
    simp only [List.length_take, List.length_drop, List.length_replicate, List.length_cons, hd, hfl.2.1]
    have h1 : u_u.length * (d * (w_u.length + 1)) + d * (w_u.length + 1) ≤ d * d * (w_u.length + 1) := by
      have hmul : (u_u.length + 1) * (d * (w_u.length + 1)) ≤ d * (d * (w_u.length + 1)) :=
        Nat.mul_le_mul_right _ hu
      have hassoc : d * (d * (w_u.length + 1)) = d * d * (w_u.length + 1) := (mul_assoc _ _ _).symm
      rw [Nat.succ_mul, hassoc] at hmul
      exact hmul
    have hrow : min (d * (w_u.length + 1)) (d * d * (w_u.length + 1) - u_u.length * (d * (w_u.length + 1))) =
        d * (w_u.length + 1) := Nat.min_eq_left (by omega)
    rw [hrow]
    have h2 : v_u.length * (w_u.length + 1) + (w_u.length + 1) ≤ d * (w_u.length + 1) := by
      have hmul : (v_u.length + 1) * (w_u.length + 1) ≤ d * (w_u.length + 1) :=
        Nat.mul_le_mul_right _ hv
      rw [Nat.succ_mul] at hmul
      exact hmul
    exact Nat.min_eq_left (by omega)
  have hcell_len : ∀ u_u v_u, u_u.length < d → v_u.length < d → (cell u_u v_u).length = w_u.length + 1 := by
    intro u_u v_u hu hv
    dsimp only [cell]
    have hc := hsMat_len u_u v_u hu hv
    unfold iteBits; split <;> (try exact padSignedAdd_length _ _ _); split <;> first | exact padSignedAdd_length _ _ _ | exact hc
  have hcell_congr : ∀ u1 u2 v1 v2, u1.length = u2.length → v1.length = v2.length →
      u1.length < d → v1.length < d → cell u1 v1 = cell u2 v2 := by
    intro u1 u2 v1 v2 hu hv _ _
    dsimp only [cell]
    have hsm : sMatGet d_u w_u flowMat u1 v1 = sMatGet d_u w_u flowMat u2 v2 := by
      unfold sMatGet sliceAt; simp [hu, hv]
    have hfwd : nthBit arcMat (List.replicate (u1.length * d_u.length) true ++ v1) =
        nthBit arcMat (List.replicate (u2.length * d_u.length) true ++ v2) := by
      unfold nthBit; simp [hu, hv]
    have hbwd : nthBit arcMat (List.replicate (v1.length * d_u.length) true ++ u1) =
        nthBit arcMat (List.replicate (v2.length * d_u.length) true ++ u2) := by
      unfold nthBit; simp [hu, hv]
    rw [hsm, hfwd, hbwd]
  refine ⟨hd, ?_, ?_⟩
  · change (concatRows (fun u_u => concatRows (fun v_u => cell u_u v_u) d_u) d_u).length =
      d * d * (w_u.length + 1)
    rw [concatRows_length_of_lt _ d_u (fun u hu => by
      rw [concatRows_length_of_lt _ d_u (fun v hv => hcell_len u v (by omega) (by omega)), hd]), hd, mul_assoc]
  · intro u v u_u v_u hu hv
    change signedBitsVal (sMatGet d_u w_u (concatRows (fun a => concatRows (fun b => cell a b) d_u) d_u) u_u v_u) = _
    rw [sMatGet_concatRows_eq w_u d_u hd cell hcell_len hcell_congr u v u_u v_u hu hv]
    dsimp only [cell]
    have hcur := hfl.2.2 u v u_u v_u hu hv
    have hfwd := harc u v (List.replicate (u_u.length * d_u.length) true ++ v_u) (by simp [hu, hv, hd])
    have hbwd := harc v u (List.replicate (v_u.length * d_u.length) true ++ u_u) (by simp [hu, hv, hd])
    rw [hfwd, hbwd]
    have hb := hbound u v
    unfold CutSearch.pathIncrement
    by_cases hf1 : (v, u) ∈ CutSearch.pathArcs p <;> by_cases hb1 : (u, v) ∈ CutSearch.pathArcs p
    · simp only [hf1, hb1, ite_true, iteBits_true]
      have hd1 : signedBitsVal (padSignedAdd w_u (sMatGet d_u w_u flowMat u_u v_u) (padSigned w_u [false, true])) = f u v + 1 := by
        rw [padSignedAdd_val, hcur, hone_val]; rw [hcur, hone_val]; omega
      rw [padSignedAdd_val, hd1, hneg_val]; omega
      rw [hd1, hneg_val]; omega
    · simp only [hf1, hb1, ite_true, ite_false, iteBits_true, iteBits_false]
      rw [padSignedAdd_val, hcur, hone_val]; omega
      rw [hcur, hone_val]; omega
    · simp only [hf1, hb1, ite_true, ite_false, iteBits_true, iteBits_false]
      rw [padSignedAdd_val, hcur, hneg_val]; omega
      rw [hcur, hneg_val]; omega
    · simp only [hf1, hb1, ite_false, iteBits_false, hcur]; omega

/-! ## 2. `cutWeightBits` equals `CutSearch.cutWeight` -/

theorem cutWeightBits_val {d : ℕ} (c : Fin d → Fin d → ℕ) (A : Fin d → Bool)
    (d_u w_u capMat reach : List Bool)
    (hd : d_u.length = d)
    (hcap : SMatRep (fun u v => (c u v : ℤ)) d_u w_u capMat)
    (hreach : ∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val → nthBit reach v_u = if A v then [true] else [])
    (hbound : ∑ u : Fin d, ∑ v : Fin d, c u v < 2 ^ w_u.length) :
    signedBitsVal (cutWeightBits d_u w_u capMat reach) = (CutSearch.cutWeight c A : ℤ) := by
  have hzero_val : signedBitsVal (padSignedZero w_u) = 0 := by
    unfold padSignedZero
    rw [padSigned_val w_u [] (by simp)]
    rfl
  have hinner : ∀ (u : Fin d) (u_u : List Bool), u_u.length = u.val →
      signedBitsVal (signedSumLoop w_u (fun y_u =>
        iteBits (boolNot (nthBit reach y_u)) (sMatGet d_u w_u capMat u_u y_u) (padSignedZero w_u)) d_u) =
      ∑ v : Fin d, if !A v then (c u v : ℤ) else 0 := by
    intro u u_u hu
    let g : ℕ → ℤ := fun vi => if hv : vi < d then (if !A ⟨vi, hv⟩ then (c u ⟨vi, hv⟩ : ℤ) else 0) else 0
    have hfg : ∀ y_u, y_u.length < d_u.length →
        signedBitsVal (iteBits (boolNot (nthBit reach y_u)) (sMatGet d_u w_u capMat u_u y_u) (padSignedZero w_u)) = g y_u.length := by
      intro y_u hy; have hyd : y_u.length < d := by omega
      dsimp only [g]; rw [dif_pos hyd, hreach ⟨y_u.length, hyd⟩ y_u rfl]
      cases hAv : A ⟨y_u.length, hyd⟩
      · simp only [Bool.not_false, ite_false, boolNot, iteBits_true, ite_true]
        exact hcap.2.2 u ⟨y_u.length, hyd⟩ u_u y_u hu rfl
      · simp [boolNot, iteBits, hzero_val]
    have hsum_fin : ∑ vi ∈ Finset.range d_u.length, g vi = ∑ v : Fin d, if !A v then (c u v : ℤ) else 0 := by
      rw [hd, ← Fin.sum_univ_eq_sum_range g d]
      apply Finset.sum_congr rfl; intro v _; simp [g, v.isLt]
    have hsum_abs : ∑ vi ∈ Finset.range d_u.length, (g vi).natAbs < 2 ^ w_u.length := by
      have hle : ∑ vi ∈ Finset.range d_u.length, (g vi).natAbs ≤ ∑ v : Fin d, c u v := by
        rw [hd, ← Fin.sum_univ_eq_sum_range (fun vi => (g vi).natAbs) d]
        apply Finset.sum_le_sum; intro v _
        simp only [g, dif_pos v.isLt]; cases A v <;> simp
      have hle2 : ∑ v : Fin d, c u v ≤ ∑ x : Fin d, ∑ v : Fin d, c x v :=
        Finset.single_le_sum (f := fun x : Fin d => ∑ v : Fin d, c x v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    rw [signedSumLoop_val w_u _ g d_u hfg hsum_abs, hsum_fin]
  let G : ℕ → ℤ := fun ui => if hu : ui < d then
    (if A ⟨ui, hu⟩ then ∑ v : Fin d, if !A v then (c ⟨ui, hu⟩ v : ℤ) else 0 else 0) else 0
  have hG : ∀ x_u, x_u.length < d_u.length →
      signedBitsVal (iteBits (nthBit reach x_u)
        (signedSumLoop w_u (fun y_u =>
          iteBits (boolNot (nthBit reach y_u)) (sMatGet d_u w_u capMat x_u y_u) (padSignedZero w_u)) d_u)
        (padSignedZero w_u)) = G x_u.length := by
    intro x_u hx; have hxd : x_u.length < d := by omega
    dsimp only [G]; rw [dif_pos hxd, hreach ⟨x_u.length, hxd⟩ x_u rfl]
    cases hAu : A ⟨x_u.length, hxd⟩
    · simp [iteBits, hzero_val]
    · simp only [ite_true, iteBits_true]
      exact hinner ⟨x_u.length, hxd⟩ x_u rfl
  have hG_abs : ∑ ui ∈ Finset.range d_u.length, (G ui).natAbs < 2 ^ w_u.length := by
    have hle : ∑ ui ∈ Finset.range d_u.length, (G ui).natAbs ≤ ∑ u : Fin d, ∑ v : Fin d, c u v := by
      rw [hd, ← Fin.sum_univ_eq_sum_range (fun ui => (G ui).natAbs) d]
      apply Finset.sum_le_sum; intro u _
      simp only [G, dif_pos u.isLt]
      cases A u
      · simp
      · simp only [ite_true]
        have hnn : (∑ v : Fin d, if !A v then (c u v : ℤ) else 0) =
            ((∑ v : Fin d, if !A v then c u v else 0 : ℕ) : ℤ) := by
          push_cast; apply Finset.sum_congr rfl; intro v _; cases A v <;> simp
        rw [hnn, Int.natAbs_natCast]
        apply Finset.sum_le_sum; intro v _; cases A v <;> simp
    omega
  unfold cutWeightBits
  rw [signedSumLoop_val w_u _ G d_u hG hG_abs, hd, ← Fin.sum_univ_eq_sum_range G d]
  unfold CutSearch.cutWeight
  push_cast
  apply Finset.sum_congr rfl; intro u _
  simp only [G, dif_pos u.isLt]
  cases hAu : A u
  · simp
  · simp only [Bool.true_and, ite_true]

end CutWeightEncoding
end MMN.RandomizedQuartic
