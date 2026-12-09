/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyStepEngines
import MMN.BitPolyAlignKit

/-! # Semantic alignment: Internal pairing and certificate profile search

Proves semantic equivalence between the `BitPoly` engines and the corresponding
graph-level definitions:
1. `extractPairingDataBits_spec`: exact match with `extractInternalPairing G x`.
2. `clearedNumeratorDetBits_val`: exact match with `evaluatedNumeratorEntry` / `profileMinor`.
3. `selectCertificateProfileBits_spec`: exact match with `selectCertificateProfile G x`.
-/

namespace MMN.RandomizedQuartic
namespace BitProgramSemanticAlignment

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyRankAndRecovery BitPolyStepCore BitPolyStepEngines BitPolyAlignKit

/-! ## Shared helper lemmas for all-true unary words -/

theorem countTrue_padFalse_allTrue (w u : List Bool) (hu : ∀ b ∈ u, b = true) (hle : u.length ≤ w.length) :
    (countTrue (padFalse w u)).length = u.length := by
  unfold padFalse
  rw [List.take_append, List.take_of_length_le hle, List.take_replicate]
  have hcnt_app : ∀ a b : List Bool, (countTrue (a ++ b)).length = (countTrue a).length + (countTrue b).length := by
    intro a b; induction a with
    | nil => simp [countTrue]
    | cons x xs ih => cases x <;> simp [countTrue, ih] <;> omega
  have hcnt_false : ∀ k : ℕ, (countTrue (List.replicate k false)).length = 0 := by
    intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, countTrue, ih]
  rw [hcnt_app, countTrue_allTrue u hu, hcnt_false]; omega

theorem readPaddedIdx_concatRows {w rows i_u : List Bool} {f : List Bool → List Bool}
    (hlt : i_u.length < rows.length)
    (hcongr : ∀ u v, u.length = v.length → f u = f v)
    (hall : ∀ b ∈ f i_u, b = true) (hle : (f i_u).length ≤ w.length) :
    (readPaddedIdx w (concatRows (fun x => padFalse w (f x)) rows) i_u).length = (f i_u).length := by
  unfold readPaddedIdx
  have hslice : sliceAt w (concatRows (fun x => padFalse w (f x)) rows) i_u = padFalse w (f i_u) := by
    have h1 := RandomizedRestoration.concatRows_eq_flatMap (fun x => padFalse w (f x))
      (fun idx => padFalse w (f (List.replicate idx true))) rows
      (fun u _ => by rw [hcongr u (List.replicate u.length true) (by simp)])
    rw [h1]
    unfold sliceAt
    have hdrop : ((List.finRange rows.length).flatMap (fun j => padFalse w (f (List.replicate j.val true)))).drop
        (i_u.length * w.length) =
        padFalse w (f (List.replicate i_u.length true)) ++
          ((List.finRange rows.length).drop (i_u.length + 1)).flatMap (fun j => padFalse w (f (List.replicate j.val true))) := by
      have hsplit : List.finRange rows.length =
          (List.finRange rows.length).take i_u.length ++
          ⟨i_u.length, hlt⟩ :: (List.finRange rows.length).drop (i_u.length + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.getElem_finRange]
          by_cases hlt' : idx < i_u.length
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            by_cases heq : idx = i_u.length
            · subst heq; simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
            · have hmin : min i_u.length rows.length = i_u.length := Nat.min_eq_left (Nat.le_of_lt hlt)
              rw [List.getElem_cons]
              split_ifs with h0
              · exfalso; simp only [List.length_take, List.length_finRange, hmin] at h0; omega
              · simp only [List.getElem_drop, List.getElem_finRange, List.length_take, List.length_finRange, hmin]
                simp only [List.length_take, List.length_finRange, hmin] at h0
                apply Fin.ext; dsimp; omega
      conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_cons]
      have hlen_pre : (((List.finRange rows.length).take i_u.length).flatMap
          (fun j => padFalse w (f (List.replicate j.val true)))).length = i_u.length * w.length := by
        rw [List.length_flatMap]
        have hmap : ((List.finRange rows.length).take i_u.length).map
            (fun j => (padFalse w (f (List.replicate j.val true))).length) =
            List.replicate i_u.length w.length := by
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2; simp [padFalse_length]
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [← hlen_pre, List.drop_left]
    rw [hdrop, List.take_append_of_le_length (by rw [padFalse_length]),
      List.take_of_length_le (by rw [padFalse_length])]
    rw [hcongr (List.replicate i_u.length true) i_u (by simp)]
  rw [hslice]
  exact countTrue_padFalse_allTrue w (f i_u) hall hle

/-! ## 1. Internal pairing alignment (`extractPairingDataBits_spec`) -/

/-- Representation invariant for an `InternalPairing n` encoded as `(p_u, pairF, pairT)`. -/
def PairingRep {n : ℕ} (M : InternalPairing n) (n_u p_u pairF pairT : List Bool) : Prop :=
  n_u.length = n ∧ p_u.length = M.1 ∧
  ∀ (j : Fin M.1) (j_u : List Bool), j_u.length = j.val →
    (readPaddedIdx n_u pairF j_u).length = (M.2 (j, false)).val ∧
    (readPaddedIdx n_u pairT j_u).length = (M.2 (j, true)).val

theorem internalMaskBits_rep (k n : ℕ) (k_u n_u : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) :
    MaskRep (k := k) (n := n) (retainedVertices ∅) (internalMaskBits k_u n_u) := by
  refine ⟨by simp [internalMaskBits, hk, hn], ?_⟩
  intro a idx hidx
  unfold internalMaskBits
  have hlt : idx.length < (List.replicate k_u.length false ++ List.replicate n_u.length true).length := by
    simp [hk, hn]; omega
  rw [nthBit_eq_of_getElem _ _ hlt]
  by_cases ha : a.val < k
  · have hget : (List.replicate k_u.length false ++ List.replicate n_u.length true)[idx.length]'hlt = false := by
      rw [List.getElem_append_left (by simp [hk, hidx, ha]), List.getElem_replicate]
    rw [hget]
    have hnot : (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm a ∉ retainedVertices (∅ : Finset (Fin k)) := by
      have hcast : a = Fin.castAdd n ⟨a.val, ha⟩ := Fin.ext rfl
      rw [hcast, finSumFinEquiv_symm_apply_castAdd]
      simp [retainedVertices, retainedBool]
    simp [hnot]
  · have hget : (List.replicate k_u.length false ++ List.replicate n_u.length true)[idx.length]'hlt = true := by
      rw [List.getElem_append_right (by simp [hk, hidx]; omega), List.getElem_replicate]
    rw [hget]
    have hmem : (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm a ∈ retainedVertices (∅ : Finset (Fin k)) := by
      have hnat : a = Fin.natAdd k ⟨a.val - k, by omega⟩ := Fin.ext (by simp; omega)
      rw [hnat, finSumFinEquiv_symm_apply_natAdd]
      simp [retainedVertices, retainedBool]
    simp [hmem]

theorem internalPartnerBits_allTrue (k_u n_u pmat i_u : List Bool)
    (hn_true : ∀ b ∈ n_u, b = true) (hi_true : ∀ b ∈ i_u, b = true) :
    ∀ b ∈ internalPartnerBits k_u n_u pmat i_u, b = true := by
  unfold internalPartnerBits iteBits
  dsimp only
  cases unpackFst (firstIdxAux (fun j_u => nthBit pmat (List.replicate ((k_u.length + i_u.length) * (k_u ++ n_u).length) true ++ k_u ++ j_u)) n_u) with
  | nil => exact hi_true
  | cons b bs =>
    cases b with
    | false => exact hi_true
    | true => exact firstIdxAux_snd_allTrue _ n_u hn_true

theorem internalPartnerBits_spec {k n : ℕ} (f : Vertex k n → Vertex k n)
    (k_u n_u pmat : List Bool) (hk : k_u.length = k) (hn : n_u.length = n)
    (hpmat : PartnerMatRep (retainedVertices ∅) ∅ f pmat)
    (i : Fin n) (i_u : List Bool) (hi : i_u.length = i.val) :
    (internalPartnerBits k_u n_u pmat i_u).length = (internalPartnerOf f i).val := by
  unfold internalPartnerBits
  let pred_b : ℕ → Bool := fun j =>
    if hj : j < n then decide (f (.inr i) = .inr ⟨j, hj⟩) else false
  have hsp := firstIdxAux_spec
    (fun j_u => nthBit pmat (List.replicate ((k_u.length + i_u.length) * (k_u ++ n_u).length) true ++ k_u ++ j_u))
    pred_b n_u (fun j_u hj => by
      have hjn : j_u.length < n := by omega
      let a : Fin (k + n) := Fin.natAdd k i
      let b : Fin (k + n) := Fin.natAdd k ⟨j_u.length, hjn⟩
      have hidx : (List.replicate ((k_u.length + i_u.length) * (k_u ++ n_u).length) true ++ k_u ++ j_u).length =
          a.val * (k + n) + b.val := by
        simp only [List.length_append, List.length_replicate, hk, hn, hi, a, b, Fin.val_natAdd]; ring
      rw [hpmat.2 a b _ hidx, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
      have hmem : (Sum.inr i : Vertex k n) ∈ retainedVertices (∅ : Finset (Fin k)) \ ∅ := by
        simp [retainedVertices, retainedBool]
      simp only [hmem, true_and, pred_b, dif_pos hjn]
      by_cases heq : f (Sum.inr i) = Sum.inr ⟨j_u.length, hjn⟩
      · simp [heq]
      · simp [heq])
  cases hfi : f (.inr i) with
  | inl t =>
    have hnone : (List.finRange n_u.length).find? (fun j => pred_b j.val) = none := by
      rw [List.find?_eq_none]
      intro j _
      have hjn : j.val < n := by omega
      simp [pred_b, hjn, hfi]
    rw [hnone] at hsp
    dsimp only at hsp ⊢
    rw [hsp, iteBits_false, hi]
    simp [internalPartnerOf, hfi]
  | inr j0 =>
    have hsome : (List.finRange n_u.length).find? (fun j => pred_b j.val) = some ⟨j0.val, by omega⟩ := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨?_, List.ofFn (fun x : Fin j0.val => ⟨x.val, by omega⟩),
        List.ofFn (fun x : Fin (n_u.length - j0.val - 1) => ⟨j0.val + 1 + x.val, by omega⟩), ?_, ?_⟩
      · simp [pred_b, j0.isLt, hfi]
      · apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.getElem_finRange]
          by_cases hlt : idx < j0.val
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            by_cases heq : idx = j0.val
            · subst heq; simp
            · rw [List.getElem_cons]
              split_ifs with h0
              · exfalso; simp only [List.length_ofFn] at h0; omega
              · simp only [List.getElem_ofFn, List.length_ofFn]
                apply Fin.ext; dsimp; omega
      · intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨y, rfl⟩
        have hyn : y.val < n := by omega
        have hne : (⟨y.val, hyn⟩ : Fin n) ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [pred_b, hyn, hfi, hne.symm]
    rw [hsome] at hsp
    dsimp only at hsp ⊢
    rcases hsp with ⟨h1, h2⟩
    rw [h1, iteBits_true, h2]
    simp [internalPartnerOf, hfi]

/-- Exact semantic alignment of `extractPairingDataBits` with `extractInternalPairing G x`. -/
theorem extractPairingDataBits_spec {k n w : ℕ} (G : EdgeListGraph k n)
    (k_u n_u w_u adj tape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hw : w_u.length = w)
    (hn_true : ∀ b ∈ n_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ j : Fin (((k + n) * (k + n)) * w), tape[j.val]?.getD false = t j) :
    let x := drawEdges k n w t
    let res := extractPairingDataBits k_u n_u w_u adj tape
    match extractInternalPairing G x with
    | none => unpackFst res = []
    | some M =>
      unpackFst res = [true] ∧
      PairingRep M n_u (unpackFst (unpackSnd res))
        (unpackFst (unpackSnd (unpackSnd res))) (unpackSnd (unpackSnd (unpackSnd res))) := by
  intro x res
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hmask := internalMaskBits_rep k n k_u n_u hk hn
  have hm := extractMatchingBits_spec G (retainedVertices ∅) (k_u ++ n_u) w_u adj tape
    (internalMaskBits k_u n_u) hv hw hadj hmask t htape
  unfold extractInternalPairing
  dsimp only [res, x, extractPairingDataBits, extractInternalPairingBits] at hm ⊢
  cases hpart : (extractMatching (fun _ => edgeListPrincipalDecision G (drawEdges k n w t)) G
      (EdgeListGraph.vertices k n) (retainedVertices ∅)).partner with
  | none =>
    rw [hpart] at hm
    dsimp only at hm
    simp only [Option.bind_none, unpackFst_packPair, hm, boolAnd]
  | some f =>
    rw [hpart] at hm
    dsimp only at hm
    rcases hm with ⟨hokM, hpmat⟩
    simp only [Option.bind_some]
    let g := internalPartnerOf f
    let pmat := unpackSnd (unpackSnd (extractMatchingBits (k_u ++ n_u) w_u adj tape (internalMaskBits k_u n_u)))
    let p_bad : ℕ → Bool := fun i =>
      if hi : i < n then decide (g (g ⟨i, hi⟩) ≠ ⟨i, hi⟩ ∨ ⟨i, hi⟩ = g ⟨i, hi⟩) else false
    have hinv_sp := firstIdxAux_spec
      (fun i_u =>
        let gi := internalPartnerBits k_u n_u pmat i_u
        let ggi := internalPartnerBits k_u n_u pmat gi
        boolOr (boolNot (unaryEq ggi i_u)) (unaryEq i_u gi))
      p_bad n_u (fun i_u hi => by
        have hin : i_u.length < n := by omega
        have hgi := internalPartnerBits_spec f k_u n_u pmat hk hn hpmat ⟨i_u.length, hin⟩ i_u rfl
        have hggi := internalPartnerBits_spec f k_u n_u pmat hk hn hpmat (g ⟨i_u.length, hin⟩) _ hgi
        dsimp only
        rw [unaryEq_eq, unaryEq_eq, hggi, hgi]
        simp only [p_bad, dif_pos hin]
        have h1 : (g (g ⟨i_u.length, hin⟩)).val = i_u.length ↔ g (g ⟨i_u.length, hin⟩) = ⟨i_u.length, hin⟩ :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        have h2 : i_u.length = (g ⟨i_u.length, hin⟩).val ↔ ⟨i_u.length, hin⟩ = g ⟨i_u.length, hin⟩ :=
          ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        by_cases ha : g (g ⟨i_u.length, hin⟩) = ⟨i_u.length, hin⟩
        · by_cases hb : ⟨i_u.length, hin⟩ = g ⟨i_u.length, hin⟩
          · rw [if_pos (h1.mpr ha), if_pos (h2.mpr hb)]; simp [boolNot, boolOr, decide_eq_true (Or.inr hb)]
          · have hff : decide (g (g ⟨i_u.length, hin⟩) ≠ ⟨i_u.length, hin⟩ ∨ ⟨i_u.length, hin⟩ = g ⟨i_u.length, hin⟩) = false :=
              decide_eq_false (fun h => h.elim (fun h1 => h1 ha) hb)
            rw [if_pos (h1.mpr ha), if_neg (mt h2.mp hb), hff]; rfl
        · by_cases hb : ⟨i_u.length, hin⟩ = g ⟨i_u.length, hin⟩
          · rw [if_neg (mt h1.mp ha), if_pos (h2.mpr hb)]; simp [boolNot, boolOr, decide_eq_true (Or.inl ha)]
          · rw [if_neg (mt h1.mp ha), if_neg (mt h2.mp hb)]; simp [boolNot, boolOr, decide_eq_true (Or.inl ha)])
    unfold pairingFromPartner
    by_cases hinv : ∀ i, g (g i) = i
    · by_cases hne : ∀ i, i ≠ g i
      · rw [dif_pos hinv, dif_pos hne]
        have hnone : (List.finRange n_u.length).find? (fun i => p_bad i.val) = none := by
          rw [List.find?_eq_none]
          intro i _
          have hin : i.val < n := by omega
          simp [p_bad, hin, hinv ⟨i.val, hin⟩, hne ⟨i.val, hin⟩]
        rw [hnone] at hinv_sp
        dsimp only [pmat] at hinv_sp
        simp only [unpackFst_packPair, unpackSnd_packPair]
        rw [hokM, hinv_sp]
        simp only [boolNot, boolAnd, true_and]
        let repMask := buildRow (fun i_u =>
          match unaryLt i_u (internalPartnerBits k_u n_u pmat i_u) with
          | true :: _ => true | _ => false) n_u
        have hrep_mask : MaskRep (k := 0) (n := n)
            ((pairRepresentatives g).map ⟨Sum.inr, Sum.inr_injective⟩) repMask := by
          refine ⟨by simp [repMask, buildRow_length, hn], ?_⟩
          intro a idx hidx
          have hlt : idx.length < repMask.length := by simp [repMask, buildRow_length, hn]; omega
          rw [nthBit_eq_of_getElem _ _ hlt]
          have hrow := RandomizedRestoration.buildRow_eq_ofFn
            (fun i_u => match unaryLt i_u (internalPartnerBits k_u n_u pmat i_u) with
              | true :: _ => true | _ => false)
            (fun i => if hi : i < n then decide (⟨i, hi⟩ < g ⟨i, hi⟩) else false)
            n_u (fun i_u hi => by
              have hin : i_u.length < n := by omega
              have hgi := internalPartnerBits_spec f k_u n_u pmat hk hn hpmat ⟨i_u.length, hin⟩ i_u rfl
              rw [dif_pos hin, unaryLt_eq, hgi]
              have hiff : (⟨i_u.length, hin⟩ : Fin n) < g ⟨i_u.length, hin⟩ ↔ i_u.length < (g ⟨i_u.length, hin⟩).val := Iff.rfl
              by_cases hlt' : i_u.length < (g ⟨i_u.length, hin⟩).val
              · rw [if_pos hlt']; simp [decide_eq_true (hiff.mpr hlt')]
              · rw [if_neg hlt']; simp [decide_eq_false (mt hiff.mp hlt')])
          have hget : repMask[idx.length]'hlt = decide (⟨idx.length, by omega⟩ < g ⟨idx.length, by omega⟩) := by
            have hq := congrArg (fun l => l[idx.length]?) hrow
            have hlt' : idx.length < (buildRow (fun i_u =>
                match unaryLt i_u (internalPartnerBits k_u n_u pmat i_u) with
                | true :: _ => true | _ => false) n_u).length := hlt
            simp only [List.getElem?_eq_getElem hlt',
              List.getElem?_eq_getElem (by simp; omega : idx.length < (List.ofFn (fun i : Fin n_u.length =>
                if hi : i.val < n then decide (⟨i.val, hi⟩ < g ⟨i.val, hi⟩) else false)).length),
              List.getElem_ofFn, Option.some.injEq] at hq
            exact hq.trans (dif_pos (by omega))
          rw [hget]
          have ha_eq : (finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)).symm a = Sum.inr ⟨a.val, by omega⟩ := by
            have hnat : a = Fin.natAdd 0 ⟨a.val, by omega⟩ := Fin.ext (by simp [Fin.val_natAdd])
            conv_lhs => rw [hnat]
            exact finSumFinEquiv_symm_apply_natAdd _
          rw [ha_eq]
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right,
            pairRepresentatives, Finset.mem_filter, Finset.mem_univ, true_and, hidx]
          by_cases hlt' : (⟨a.val, by omega⟩ : Fin n) < g ⟨a.val, by omega⟩ <;> simp [hlt']
        have hcnt_len : (countTrue repMask).length = (pairRepresentatives g).card := by
          have h1 := MaskRep_countTrue hrep_mask
          rw [Finset.card_map] at h1
          exact h1
        refine ⟨hn, hcnt_len, ?_⟩
        intro j j_u hj
        let Smap : Finset (Vertex 0 n) := (pairRepresentatives g).map ⟨Sum.inr, Sum.inr_injective⟩
        have hcard : Smap.card = (pairRepresentatives g).card := Finset.card_map _
        have hnth := maskNthActive_eq (k := 0) (n := n) (S := Smap)
          (v_u := n_u) (mask := repMask) (i_u := j_u) (by simp [hn]) hrep_mask
          ⟨j.val, by rw [hcard]; exact j.isLt⟩ hj
        have hnth_val : (maskNthActive n_u repMask j_u).length = (representativeEquiv g j).val.val := by
          letI : LinearOrder (Vertex 0 n) := vertexOrder 0 n
          have hmem_iso : activeEmbedding Smap ⟨j.val, by rw [hcard]; exact j.isLt⟩ =
              Sum.inr (representativeEquiv g j).val := by
            let f_fn : Fin Smap.card → Vertex 0 n :=
              fun i => Sum.inr (representativeEquiv g ⟨i.val, by rw [← hcard]; exact i.isLt⟩).val
            have hmem_f : ∀ i, f_fn i ∈ Smap := fun i => by
              simp only [f_fn, Smap, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (representativeEquiv g ⟨i.val, by rw [← hcard]; exact i.isLt⟩).property⟩
            have hmono_f : @StrictMono (Fin Smap.card) (Vertex 0 n) _ (vertexOrder 0 n).toPreorder f_fn := fun a b hab => by
              have hlt_rep : (representativeEquiv g ⟨a.val, by rw [← hcard]; exact a.isLt⟩).val <
                  (representativeEquiv g ⟨b.val, by rw [← hcard]; exact b.isLt⟩).val :=
                ((pairRepresentatives g).orderIsoOfFin rfl).strictMono (show (⟨a.val, _⟩ : Fin _) < ⟨b.val, _⟩ from hab)
              change (finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)) (f_fn a) <
                (finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)) (f_fn b)
              simpa [f_fn, Fin.lt_iff_val_lt_val] using hlt_rep
            have huniq := @Finset.orderEmbOfFin_unique (Vertex 0 n) (vertexOrder 0 n) Smap Smap.card rfl
              f_fn hmem_f hmono_f
            have h2 := congrFun huniq ⟨j.val, by rw [hcard]; exact j.isLt⟩
            exact h2.symm
          rw [hnth, hmem_iso]
          simp [finSumFinEquiv]
        have hnth_allTrue : ∀ b ∈ maskNthActive n_u repMask j_u, b = true :=
          firstIdxAux_snd_allTrue _ n_u hn_true
        have hnth_congr : ∀ u v : List Bool, u.length = v.length →
            maskNthActive n_u repMask u = maskNthActive n_u repMask v := by
          intro u v huv; unfold maskNthActive
          congr 1; apply congrFun (congrArg firstIdxAux ?_) n_u
          funext pos_u; simp [unaryEq_eq, huv]
        have hpf_len : (readPaddedIdx n_u (concatRows (fun x => padFalse n_u (maskNthActive n_u repMask x)) (countTrue repMask)) j_u).length =
            (representativeEquiv g j).val.val := by
          rw [readPaddedIdx_concatRows (by rw [hcnt_len, hj]; exact j.isLt) hnth_congr hnth_allTrue
            (by rw [hnth_val, hn]; exact Nat.le_of_lt (representativeEquiv g j).val.isLt), hnth_val]
        have hpt_congr : ∀ u v : List Bool, u.length = v.length →
            internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask u) =
            internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask v) := by
          intro u v huv; rw [hnth_congr u v huv]
        have hpt_val : (internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask j_u)).length =
            (g (representativeEquiv g j).val).val :=
          internalPartnerBits_spec f k_u n_u pmat hk hn hpmat (representativeEquiv g j).val _ hnth_val
        have hpt_allTrue : ∀ b ∈ internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask j_u), b = true :=
          internalPartnerBits_allTrue k_u n_u pmat _ hn_true hnth_allTrue
        have hpt_len : (readPaddedIdx n_u (concatRows (fun x => padFalse n_u (internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask x))) (countTrue repMask)) j_u).length =
            (g (representativeEquiv g j).val).val := by
          rw [readPaddedIdx_concatRows (by rw [hcnt_len, hj]; exact j.isLt) hpt_congr hpt_allTrue
            (by rw [hpt_val, hn]; exact Nat.le_of_lt (g (representativeEquiv g j).val).isLt), hpt_val]
        exact ⟨hpf_len, hpt_len⟩
      · rw [dif_pos hinv, dif_neg hne]
        push_neg at hne
        rcases hne with ⟨i0, hi0⟩
        cases hf : (List.finRange n_u.length).find? (fun i => p_bad i.val) with
        | none =>
          have hfalse := List.find?_eq_none.mp hf ⟨i0.val, by omega⟩ (List.mem_finRange _)
          have hneg : g (g i0) = i0 ∧ ¬i0 = g i0 := by simpa [p_bad, i0.isLt] using hfalse
          exact False.elim (hneg.2 hi0)
        | some j =>
          rw [hf] at hinv_sp
          dsimp only [pmat] at hinv_sp
          rw [unpackFst_packPair, hokM, hinv_sp.1]
          rfl
    · rw [dif_neg hinv]
      push_neg at hinv
      rcases hinv with ⟨i0, hi0⟩
      cases hf : (List.finRange n_u.length).find? (fun i => p_bad i.val) with
      | none =>
        have hfalse := List.find?_eq_none.mp hf ⟨i0.val, by omega⟩ (List.mem_finRange _)
        simp only [p_bad, dif_pos i0.isLt] at hfalse
        exact absurd (decide_eq_true (Or.inl hi0)) (by simpa using hfalse)
      | some j =>
        rw [hf] at hinv_sp
        dsimp only [pmat] at hinv_sp
        rw [unpackFst_packPair, hokM, hinv_sp.1]
        rfl

end BitProgramSemanticAlignment
end MMN.RandomizedQuartic
