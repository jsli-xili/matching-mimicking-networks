/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyUtils
import MMN.PrincipalMatchingQueries
import MMN.RandomizedInput
import MMN.MatchingExtraction
import MMN.BitPolyTactic

/-! # Shared `BitPoly` dyadic sampling, principal determinant decisions, and matching extraction -/

namespace MMN.RandomizedQuartic
namespace BitPolyMatching

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils

def drawDyadicWord (w_u tape idx_u : List Bool) : List Bool :=
  binSucc (sliceAt w_u tape idx_u)

@[bitpoly] theorem drawDyadicWord_bitPoly {m : ℕ} {fw ft fi : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ht : BitPoly ft) (hi : BitPoly fi) :
    BitPoly (fun v => drawDyadicWord (fw v) (ft v) (fi v)) := by bitpoly

private theorem seedIndex_positional (w : ℕ) (t : Seed w) :
    (seedIndex w t).val = ∑ i : Fin w, (t i).toNat * 2 ^ i.val := by
  change (finFunctionFinEquiv (fun i : Fin w => finTwoEquiv.symm (t i))).val = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> decide
  rw [h]

theorem drawDyadicWord_value {n w : ℕ} (w_u tape idx_u : List Bool)
    (hw : w_u.length = w) (i : Fin n) (hi : idx_u.length = i.val)
    (t : Seed (n * w))
    (htape : ∀ j : Fin (n * w), tape[j.val]?.getD false = t j) :
    (Binary.value (drawDyadicWord w_u tape idx_u) : ℤ) = drawDyadic n w t i := by
  have hslice_val : Binary.value (sliceAt w_u tape idx_u) = (seedIndex w (roundSeeds n w t i)).val := by
    rw [seedIndex_positional]
    have hval_take : ∀ (m : ℕ) (xs : List Bool),
        Binary.value (xs.take m) = ∑ j : Fin m, (xs[j.val]?.getD false).toNat * 2 ^ j.val := by
      intro m xs
      induction m generalizing xs with
      | zero => simp [Binary.value]
      | succ m ih =>
        rw [Fin.sum_univ_succ]
        cases xs with
        | nil =>
          simp only [List.take_nil, Binary.value, List.getElem?_nil, Option.getD_none,
            Bool.toNat_false, zero_mul, zero_add]
          rw [Finset.sum_eq_zero]; intro j _; simp
        | cons x xs =>
          simp only [List.take_succ_cons, Binary.value, List.getElem?_cons_zero, Option.getD_some,
            Fin.val_zero, pow_zero, mul_one, List.getElem?_cons_succ, Fin.val_succ]
          rw [ih xs, Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring
    unfold sliceAt; rw [hw, hi, hval_take]
    apply Finset.sum_congr rfl; intro j _
    rw [List.getElem?_drop]
    have hfp : (finProdFinEquiv (i, j) : Fin (n * w)).val = i.val * w + j.val := by
      simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    have ht' := htape (finProdFinEquiv (i, j)); rw [hfp] at ht'; rw [ht']; rfl
  unfold drawDyadicWord drawDyadic; rw [binSucc_value, hslice_val]; push_cast; rfl

def drawEdgeWord (v_u w_u tape a_u b_u : List Bool) : List Bool :=
  let lo := unaryMin a_u b_u
  let hi := unaryMax a_u b_u
  drawDyadicWord w_u tape (List.replicate (lo.length * v_u.length) true ++ hi)

@[bitpoly] theorem drawEdgeWord_bitPoly {m : ℕ} {fv fw ft fa fb : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hw : BitPoly fw) (ht : BitPoly ft) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => drawEdgeWord (fv v) (fw v) (ft v) (fa v) (fb v)) := by bitpoly

theorem drawEdgeWord_value {k n w : ℕ} (v_u w_u tape a_u b_u : List Bool)
    (hv : v_u.length = k + n) (hw : w_u.length = w)
    (a b : Fin (k + n)) (ha : a_u.length = a.val) (hb : b_u.length = b.val)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ j : Fin (((k + n) * (k + n)) * w), tape[j.val]?.getD false = t j) :
    (Binary.value (drawEdgeWord v_u w_u tape a_u b_u) : ℤ) =
      drawEdges k n w t s(finSumFinEquiv.symm a, finSumFinEquiv.symm b) := by
  unfold drawEdgeWord drawEdges drawIndexed edgeLabelIndex unorderedIndex
  let idx : Fin ((k + n) * (k + n)) := finProdFinEquiv (min a b, max a b)
  have hmin : (min a b).val = min a.val b.val := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Fin.le_def.mp h)]
    · rw [min_eq_right h, min_eq_right (Fin.le_def.mp h)]
  have hmax : (max a b).val = max a.val b.val := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
    · rw [max_eq_left h, max_eq_left (Fin.le_def.mp h)]
  have hidx_len : (List.replicate ((unaryMin a_u b_u).length * v_u.length) true ++ unaryMax a_u b_u).length = idx.val := by
    simp only [List.length_append, List.length_replicate, unaryMin_length, unaryMax_length, ha, hb, hv,
      idx, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hmin, hmax]
    ring
  have hval := drawDyadicWord_value w_u tape _ hw idx hidx_len t htape
  rw [hval]
  congr 1
  simp only [Function.Embedding.coeFn_mk, Sym2.lift_mk, idx, Equiv.apply_symm_apply]
  rfl

def maskNthActive (v_u mask i_u : List Bool) : List Bool :=
  unpackSnd (firstIdxAux (fun pos_u =>
    boolAnd (nthBit mask pos_u) (unaryEq (countTrue (mask.take pos_u.length)) i_u)) v_u)

@[bitpoly] theorem maskNthActive_bitPoly {m : ℕ} {fv fm fi : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hm : BitPoly fm) (hi : BitPoly fi) :
    BitPoly (fun v => maskNthActive (fv v) (fm v) (fi v)) := by bitpoly

def MaskRep {k n : ℕ} (S : Finset (Vertex k n)) (mask : List Bool) : Prop :=
  mask.length = k + n ∧
  ∀ (x : Fin (k + n)) (u : List Bool), u.length = x.val →
    nthBit mask u = if finSumFinEquiv.symm x ∈ S then [true] else []

theorem MaskRep_countTrue {k n : ℕ} {S : Finset (Vertex k n)} {mask : List Bool}
    (h : MaskRep S mask) : (countTrue mask).length = S.card := by
  rw [countTrue_length]
  have hcard : S.card = ((List.finRange (k + n)).filter (fun x => decide (finSumFinEquiv.symm x ∈ S))).length := by
    have he : S = (Finset.univ.filter (fun x : Fin (k + n) => finSumFinEquiv.symm x ∈ S)).map
        (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm.toEmbedding := by ext v; simp
    rw [he, Finset.card_map, ← Finset.length_toList]
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((List.nodup_finRange _).filter _)]
    intro x; simp [List.mem_finRange]
  rw [hcard]
  have hmask : mask = List.ofFn (fun x : Fin (k + n) => decide (finSumFinEquiv.symm x ∈ S)) := by
    apply List.ext_getElem
    · simp [h.1]
    · intro i hi1 hi2
      have hi_lt : i < k + n := by rw [List.length_ofFn] at hi2; exact hi2
      have hnb1 : nthBit mask (List.replicate i true) = if mask[i]'hi1 then [true] else [] := by
        rw [nthBit_eq]; simp [List.getElem?_eq_getElem hi1]
      have hnb2 := h.2 ⟨i, hi_lt⟩ (List.replicate i true) (by simp)
      rw [hnb1] at hnb2; simp only [List.getElem_ofFn]
      cases h1 : mask[i]'hi1 <;> by_cases h2 : finSumFinEquiv.symm ⟨i, hi_lt⟩ ∈ S <;> simp [h1, h2] at hnb2 ⊢
  rw [hmask, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro x _; simp

theorem MaskRep_countTrue_take {k n : ℕ} {S : Finset (Vertex k n)} {mask : List Bool}
    (h : MaskRep S mask) (p : ℕ) (hp : p ≤ k + n) :
    (countTrue (mask.take p)).length =
      (S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < p)).card := by
  rw [countTrue_length]
  have hmask : mask.take p = List.ofFn (fun x : Fin p => decide (finSumFinEquiv.symm ⟨x.val, by omega⟩ ∈ S)) := by
    apply List.ext_getElem
    · simp [h.1, hp]
    · intro i hi1 hi2
      have hip : i < p := by rw [List.length_ofFn] at hi2; exact hi2
      have hi_lt : i < k + n := by omega
      have hilt : i < mask.length := by rw [h.1]; exact hi_lt
      rw [List.getElem_take]
      have hnb1 : nthBit mask (List.replicate i true) = if mask[i]'hilt then [true] else [] := by
        rw [nthBit_eq]; simp [List.getElem?_eq_getElem hilt]
      have hnb2 := h.2 ⟨i, hi_lt⟩ (List.replicate i true) (by simp)
      rw [hnb1] at hnb2; simp only [List.getElem_ofFn]
      cases h1 : mask[i]'hilt <;> by_cases h2 : finSumFinEquiv.symm ⟨i, hi_lt⟩ ∈ S <;> simp [h1, h2] at hnb2 ⊢
  rw [hmask, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  let T := (Finset.univ.filter (fun x : Fin p => finSumFinEquiv.symm ⟨x.val, by omega⟩ ∈ S))
  have hT : ((List.finRange p).filter ((fun x => x == true) ∘ fun x : Fin p => decide (finSumFinEquiv.symm ⟨x.val, by omega⟩ ∈ S))).length = T.card := by
    rw [← Finset.length_toList]; apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (Finset.nodup_toList _)]
    intro x; simp [T, List.mem_finRange]
  rw [hT]; apply Finset.card_bij (fun x _ => finSumFinEquiv.symm ⟨x.val, by omega⟩)
  · intro x hx; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [hx, x.isLt]
  · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin (k + n) → ℕ) (finSumFinEquiv.symm.injective hab))
  · intro v hv; simp only [Finset.mem_filter] at hv
    exact ⟨⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val, hv.2⟩, by simp [T, hv.1], by simp⟩

theorem maskNthActive_eq {k n : ℕ} {S : Finset (Vertex k n)} {v_u mask i_u : List Bool}
    (hv : v_u.length = k + n) (hm : MaskRep S mask)
    (i : Fin S.card) (hi : i_u.length = i.val) :
    letI := vertexOrder k n
    (maskNthActive v_u mask i_u).length =
      ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (activeEmbedding S i)).val := by
  let iso := @Finset.orderIsoOfFin _ (vertexOrder k n) S _ rfl
  let target : Fin (k + n) := (finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (@activeEmbedding _ (vertexOrder k n) S i)
  have hmem_target : finSumFinEquiv.symm target ∈ S := by
    simp only [target, Equiv.symm_apply_apply]; exact (iso i).prop
  have hrank_target : (S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < target.val)).card = i.val := by
    have hset : S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < target.val) =
        (Finset.univ.filter (fun j : Fin S.card => j < i)).image (fun j => @activeEmbedding _ (vertexOrder k n) S j) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; constructor
      · rintro ⟨hvS, hvlt⟩
        obtain ⟨j, hj⟩ := iso.toEquiv.surjective ⟨v, hvS⟩
        have hvj : @activeEmbedding _ (vertexOrder k n) S j = v := congrArg Subtype.val hj
        refine ⟨j, ?_, hvj⟩
        have hle_iff : ∀ x y : Fin S.card, x ≤ y ↔
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso x).val).val ≤
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso y).val).val := fun x y =>
          (iso.map_rel_iff).symm
        have hlt_val : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso j).val).val <
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso i).val).val := by
          change ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (@activeEmbedding _ (vertexOrder k n) S j)).val < target.val
          rw [hvj]; exact hvlt
        by_contra hnot
        have hij : i ≤ j := le_of_not_gt hnot
        have := (hle_iff i j).mp hij
        omega
      · rintro ⟨j, hji, rfl⟩
        have hle_iff : ∀ x y : Fin S.card, x ≤ y ↔
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso x).val).val ≤
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso y).val).val := fun x y =>
          (iso.map_rel_iff).symm
        have hle := (hle_iff j i).mp (le_of_lt hji)
        have hne : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso j).val).val ≠
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (iso i).val).val := by
          intro heq
          have hsub : iso j = iso i := Subtype.ext (finSumFinEquiv.injective (Fin.ext heq))
          exact (ne_of_lt hji) (iso.toEquiv.injective hsub)
        exact ⟨(iso j).prop, Nat.lt_of_le_of_ne hle hne⟩
    rw [hset, Finset.card_image_of_injective _ (@activeEmbedding _ (vertexOrder k n) S).injective]
    rw [← Fin.card_Iio i]; congr 1; ext j; simp [Finset.mem_Iio]
  let p : ℕ → Bool := fun pos =>
    if hpos : pos < k + n then
      decide (finSumFinEquiv.symm ⟨pos, hpos⟩ ∈ S) &&
      decide ((S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < pos)).card = i.val)
    else false
  have hp_match : ∀ u, u.length < v_u.length →
      (match boolAnd (nthBit mask u) (unaryEq (countTrue (mask.take u.length)) i_u) with
        | true :: _ => true | _ => false) = p u.length := by
    intro u hu; have hlt : u.length < k + n := by omega
    rw [hm.2 ⟨u.length, hlt⟩ u rfl, unaryEq_eq, MaskRep_countTrue_take hm u.length (Nat.le_of_lt hlt), hi]
    dsimp only [p]; rw [dif_pos hlt]
    by_cases h1 : finSumFinEquiv.symm ⟨u.length, hlt⟩ ∈ S <;>
    by_cases h2 : (S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < u.length)).card = i.val <;>
      simp [h1, h2, boolAnd]
  have huniq : ∀ x : Fin v_u.length, p x.val = true ↔ x.val = target.val := by
    intro x; have hlt : x.val < k + n := by omega
    dsimp only [p]; rw [dif_pos hlt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; constructor
    · rintro ⟨hxS, hcard⟩; by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hsub : S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < x.val) ⊂
            S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < target.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.trans hlt'⟩, fun heq => ?_⟩
          have hmem : finSumFinEquiv.symm ⟨x.val, hlt⟩ ∈ S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < target.val) := by
            simp only [Finset.mem_filter, Equiv.apply_symm_apply]; exact ⟨hxS, hlt'⟩
          rw [← heq] at hmem; simp only [Finset.mem_filter, Equiv.apply_symm_apply] at hmem; omega
        have := Finset.card_lt_card hsub; omega
      · have hsub : S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < target.val) ⊂
            S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < x.val) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.trans hgt'⟩, fun heq => ?_⟩
          have hmem : finSumFinEquiv.symm target ∈ S.filter (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val < x.val) := by
            simp only [Finset.mem_filter, Equiv.apply_symm_apply]; exact ⟨hmem_target, hgt'⟩
          rw [← heq] at hmem; simp only [Finset.mem_filter, Equiv.apply_symm_apply] at hmem; omega
        have := Finset.card_lt_card hsub; omega
    · intro heq; rw [show (⟨x.val, hlt⟩ : Fin (k + n)) = target from Fin.ext heq, heq]; exact ⟨hmem_target, hrank_target⟩
  have hfind : (List.finRange v_u.length).find? (fun x => p x.val) = some ⟨target.val, by omega⟩ := by
    cases hf : (List.finRange v_u.length).find? (fun x => p x.val) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf ⟨target.val, by omega⟩ (List.mem_finRange _)
      exact absurd ((huniq ⟨target.val, by omega⟩).mpr rfl) hfalse
    | some y =>
      congr 1
      have hy : p y.val = true := List.find?_some (p := fun x : Fin v_u.length => p x.val) hf
      exact Fin.ext ((huniq y).mp hy)
  have hspec := firstIdxAux_spec _ p v_u hp_match; rw [hfind] at hspec; exact hspec.2

def principalDecisionBits (v_u w_u adj tape mask : List Bool) : List Bool :=
  let s_u := countTrue mask
  let W := birdWidthUnary s_u w_u
  let actMap := concatRows (fun i_u => padFalse v_u (maskNthActive v_u mask i_u)) s_u
  let M := concatRows (fun i_u =>
    let u_u := countTrue (sliceAt v_u actMap i_u)
    concatRows (fun j_u =>
      let wv_u := countTrue (sliceAt v_u actMap j_u)
      let hasEdge := nthBit adj (List.replicate (u_u.length * v_u.length) true ++ wv_u)
      let mag := drawEdgeWord v_u w_u tape u_u wv_u
      iteBits hasEdge
        (iteBits (unaryLt u_u wv_u) (padDual W (false :: mag) []) (padDual W (true :: mag) []))
        (padDualZero W)) s_u) s_u
  let detDual := birdDetBits s_u W M
  boolNot (signedIsZeroBits (detDual.take (W.length + 1)))

@[bitpoly] theorem principalDecisionBits_bitPoly {m : ℕ}
    {fv fw fadj ft fm : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hw : BitPoly fw) (hadj : BitPoly fadj) (ht : BitPoly ft) (hm : BitPoly fm) :
    BitPoly (fun v => principalDecisionBits (fv v) (fw v) (fadj v) (ft v) (fm v)) := by bitpoly

private theorem countTrue_padFalse_replicate (v_u u : List Bool)
    (hu : u = List.replicate u.length true) (hle : u.length ≤ v_u.length) :
    (countTrue (padFalse v_u u)).length = u.length := by
  rw [countTrue_length]; unfold padFalse
  rw [List.take_append, List.take_of_length_le hle, List.take_replicate, List.count_append, hu,
    List.count_replicate, List.count_replicate]; simp

theorem principalDecisionBits_eq {k n w : ℕ} (G : EdgeListGraph k n)
    (S : Finset (Vertex k n)) (v_u w_u adj tape mask : List Bool)
    (hv : v_u.length = k + n) (hw : w_u.length = w)
    (hadj : RandomizedRestoration.AdjRep G adj) (hm : MaskRep S mask)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ j : Fin (((k + n) * (k + n)) * w), tape[j.val]?.getD false = t j) :
    principalDecisionBits v_u w_u adj tape mask =
      if edgeListPrincipalDecision G (drawEdges k n w t) S then [true] else [] := by
  letI := vertexOrder k n; letI := edgeListAdjDecidable G
  let x := drawEdges k n w t
  let A : Matrix (Fin S.card) (Fin S.card) ℤ := fun i j =>
    match principalSignedLabels G.toGraph S i j with
    | none => 0
    | some (pos, e) => if pos then x e else -x e
  have hs_len : (countTrue mask).length = S.card := MaskRep_countTrue hm
  let s_u := countTrue mask; let W := birdWidthUnary s_u w_u
  have hW_len : birdEntryBits S.card w S.card + 1 ≤ W.length := by simp [W, birdWidthUnary_length, s_u, hs_len, hw]
  have hA_bound : entriesBound A (2 ^ w) := by
    intro i j; dsimp only [A]; cases h : principalSignedLabels G.toGraph S i j with
    | none => simp | some pe => rcases pe with ⟨pos, e⟩; cases pos <;> simpa using drawEdges_abs_le k n w t e
  let actMap := concatRows (fun i_u => padFalse v_u (maskNthActive v_u mask i_u)) s_u
  have hact_lookup : ∀ (i_u : List Bool) (hi : i_u.length < S.card),
      (countTrue (sliceAt v_u actMap i_u)).length =
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) (activeEmbedding S ⟨i_u.length, hi⟩)).val := by
    intro i_u hi
    rw [BitPolyBird.sliceAt_concatRows v_u _ s_u i_u (fun _ => padFalse_length v_u _)
      (fun c₁ c₂ hc => by
        congr 1; unfold maskNthActive; congr 1
        have hfn : (fun pos_u => boolAnd (nthBit mask pos_u) (unaryEq (countTrue (mask.take pos_u.length)) c₁)) =
            (fun pos_u => boolAnd (nthBit mask pos_u) (unaryEq (countTrue (mask.take pos_u.length)) c₂)) := by
          funext pos_u; congr 1; rw [unaryEq_eq, unaryEq_eq, hc]
        rw [hfn]) (by rw [hs_len]; exact hi)]
    have hrep_true : ∀ u : List Bool, maskNthActive v_u mask u = List.replicate (maskNthActive v_u mask u).length true := by
      intro u; unfold maskNthActive
      have haux : ∀ (pred : List Bool → List Bool) (cl : List Bool),
          unpackSnd (firstIdxAux pred cl) = List.replicate (unpackSnd (firstIdxAux pred cl)).length true := by
        intro pred cl; induction cl with
        | nil => simp [firstIdxAux]
        | cons _ cs ih =>
          unfold firstIdxAux; dsimp only
          cases unpackFst (firstIdxAux pred cs) with
          | nil =>
            simp only [iteBits]
            cases pred cs with
            | nil => simp [iteBits]
            | cons b _ => cases b <;> simp [iteBits]
          | cons b _ =>
            cases b with
            | true => simp only [iteBits]; exact ih
            | false =>
              simp only [iteBits]
              cases pred cs with
              | nil => simp [iteBits]
              | cons c _ => cases c <;> simp [iteBits]
      exact haux _ v_u
    have hlt_v : (maskNthActive v_u mask i_u).length ≤ v_u.length := by
      rw [maskNthActive_eq hv hm ⟨i_u.length, hi⟩ rfl, hv]
      exact Nat.le_of_lt ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) _).isLt
    rw [countTrue_padFalse_replicate v_u _ (hrep_true i_u) hlt_v]
    exact maskNthActive_eq hv hm ⟨i_u.length, hi⟩ rfl
  let E : List Bool → List Bool → List Bool := fun i_u j_u =>
    let u_u := countTrue (sliceAt v_u actMap i_u); let wv_u := countTrue (sliceAt v_u actMap j_u)
    iteBits (nthBit adj (List.replicate (u_u.length * v_u.length) true ++ wv_u))
      (iteBits (unaryLt u_u wv_u) (padDual W (false :: drawEdgeWord v_u w_u tape u_u wv_u) [])
        (padDual W (true :: drawEdgeWord v_u w_u tape u_u wv_u) [])) (padDualZero W)
  have hElen : ∀ i_u j_u, (E i_u j_u).length = 2 * (W.length + 1) := by
    intro i_u j_u; dsimp only [E]
    cases nthBit adj (List.replicate ((countTrue (sliceAt v_u actMap i_u)).length * v_u.length) true ++ countTrue (sliceAt v_u actMap j_u)) with
    | nil => simp only [iteBits]; exact padDual_length W _ _
    | cons b _ =>
      cases b with
      | false => simp only [iteBits]; exact padDual_length W _ _
      | true =>
        simp only [iteBits]
        cases unaryLt (countTrue (sliceAt v_u actMap i_u)) (countTrue (sliceAt v_u actMap j_u)) with
        | nil => simp only [iteBits]; exact padDual_length W _ _
        | cons c _ => cases c <;> simp [iteBits, padDual_length]
  have hEdep : ∀ i₁ i₂ j₁ j₂, i₁.length = i₂.length → j₁.length = j₂.length → E i₁ j₁ = E i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi hj; unfold E sliceAt; rw [hi, hj]
  have hMA : MatEncodes S.card W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u)
      (A.map (TrivSqZeroExt.inlHom ℤ ℤ)) := by
    intro n_u i_u j_u hi hj hn
    have hget : matGet n_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u) i_u j_u = E i_u j_u := by
      have hm_eq : matGet n_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u) i_u j_u =
          matGet s_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u) i_u j_u := by unfold matGet; rw [hs_len, hn]
      rw [hm_eq]; exact matGet_concatRows s_u W E hElen hEdep i_u j_u (by rw [hs_len]; exact hi) (by rw [hs_len]; exact hj)
    rw [hget, Matrix.map_apply]; dsimp only [E, A, principalSignedLabels, TrivSqZeroExt.inlHom_apply]
    let u_fin : Fin (k + n) := finSumFinEquiv (activeEmbedding S ⟨i_u.length, hi⟩)
    let w_fin : Fin (k + n) := finSumFinEquiv (activeEmbedding S ⟨j_u.length, hj⟩)
    have hu_len := hact_lookup i_u hi; have hw_len := hact_lookup j_u hj
    rw [hadj.2 u_fin w_fin _ (by simp [hu_len, hw_len, hv, u_fin, w_fin]), Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases he : G.toGraph.Adj (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩)
    · have hadj_true := (EdgeListGraph.adjacent_eq_true G _ _).mpr he
      rw [if_pos hadj_true, iteBits_true, if_pos he]
      dsimp only
      rw [unaryLt_eq, hu_len, hw_len]
      have hmag_val := drawEdgeWord_value v_u w_u tape _ _ hv hw u_fin w_fin hu_len hw_len t htape
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hmag_val
      have hmag_lt : Binary.value (drawEdgeWord v_u w_u tape (countTrue (sliceAt v_u actMap i_u))
          (countTrue (sliceAt v_u actMap j_u))) < 2 ^ W.length := by
        have h1 : Binary.value (drawEdgeWord v_u w_u tape (countTrue (sliceAt v_u actMap i_u))
            (countTrue (sliceAt v_u actMap j_u))) ≤ 2 ^ w := by
          have hna := drawEdges_abs_le k n w t s(activeEmbedding S ⟨i_u.length, hi⟩, activeEmbedding S ⟨j_u.length, hj⟩)
          rw [← hmag_val, Int.natAbs_natCast] at hna; exact hna
        have h2 : 2 ^ w < 2 ^ W.length := Nat.pow_lt_pow_right (by decide) (by
          simp only [W, birdWidthUnary, List.length_cons, List.length_append, hw]; omega)
        exact Nat.lt_of_le_of_lt h1 h2
      by_cases hlt : u_fin.val < w_fin.val
      · have hlt_v : @LT.lt _ (vertexOrder k n).toLT (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩) := hlt
        rw [if_pos hlt, iteBits_true]
        have hd_true : decide (@LT.lt _ (vertexOrder k n).toLT (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩)) = true :=
          decide_eq_true hlt_v
        rw [hd_true]
        rw [padDual_val_of_lt W _ _ (by simp [signedBitsVal, hmag_lt]) (by simp [signedBitsVal])]
        ext <;> simp [signedBitsVal, hmag_val, x]
      · have hlt_v : ¬ @LT.lt _ (vertexOrder k n).toLT (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩) := hlt
        rw [if_neg hlt, iteBits_false]
        have hd_false : decide (@LT.lt _ (vertexOrder k n).toLT (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩)) = false :=
          decide_eq_false hlt_v
        rw [hd_false]
        rw [padDual_val_of_lt W _ _ (by simp [signedBitsVal, hmag_lt]) (by simp [signedBitsVal])]
        ext <;> simp [signedBitsVal, hmag_val, x]
    · have hadj_false : G.adjacent (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩) = false := by
        cases h : G.adjacent (activeEmbedding S ⟨i_u.length, hi⟩) (activeEmbedding S ⟨j_u.length, hj⟩) with
        | false => rfl
        | true => exact absurd ((EdgeListGraph.adjacent_eq_true G _ _).mp h) he
      rw [if_neg (by simp [hadj_false]), iteBits_false, if_neg he]
      dsimp only; rw [padDualZero_val W]; rfl
  have hdet := birdDetBits_int_val s_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u) A hs_len hMA hA_bound hW_len
  unfold principalDecisionBits; dsimp only
  change boolNot (signedIsZeroBits ((birdDetBits s_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u)).take (W.length + 1))) = _
  rw [signedIsZeroBits_eq]
  change boolNot (if (padDualVal W (birdDetBits s_u W (concatRows (fun r => concatRows (fun c => E r c) s_u) s_u))).fst = 0 then [true] else []) = _
  rw [hdet]
  have heval : edgeListPrincipalDecision G x S = decide (A.det ≠ 0) := by
    unfold edgeListPrincipalDecision principalDecision evaluateSignedDet
    apply congrArg (fun z : ℤ => decide (z ≠ 0))
    rw [tabulatedDet_eq_det (A := fun i j => _)]
    apply congrArg Matrix.det
    funext i j
    dsimp only [A, principalSignedLabels]
    by_cases h : G.toGraph.Adj (@activeEmbedding _ (vertexOrder k n) S i) (@activeEmbedding _ (vertexOrder k n) S j) <;>
      simp [h]
  rw [heval]; by_cases h0 : A.det = 0 <;> simp [h0, boolNot]

def clearTwoBits (v_u mask u_u w_u : List Bool) : List Bool :=
  buildRow (fun pos_u =>
    match boolAnd (nthBit mask pos_u) (boolAnd (boolNot (unaryEq pos_u u_u)) (boolNot (unaryEq pos_u w_u))) with
    | true :: _ => true | _ => false) v_u

@[bitpoly] theorem clearTwoBits_bitPoly {m : ℕ} {fv fm fu fw : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hm : BitPoly fm) (hu : BitPoly fu) (hw : BitPoly fw) :
    BitPoly (fun v => clearTwoBits (fv v) (fm v) (fu v) (fw v)) := by bitpoly

theorem clearTwoBits_rep {k n : ℕ} {S : Finset (Vertex k n)} {v_u mask u_u w_u : List Bool}
    (hv : v_u.length = k + n) (hm : MaskRep S mask)
    (u w : Fin (k + n)) (hu : u_u.length = u.val) (hw : w_u.length = w.val) :
    MaskRep (removePair S (finSumFinEquiv.symm u) (finSumFinEquiv.symm w)) (clearTwoBits v_u mask u_u w_u) := by
  let f_clr : ℕ → Bool := fun p =>
    if hpos : p < k + n then
      decide (finSumFinEquiv.symm ⟨p, hpos⟩ ∈ removePair S (finSumFinEquiv.symm u) (finSumFinEquiv.symm w))
    else false
  have hbuild : clearTwoBits v_u mask u_u w_u = List.ofFn (fun pos : Fin v_u.length => f_clr pos.val) := by
    unfold clearTwoBits; apply RandomizedRestoration.buildRow_eq_ofFn; intro pos hpos
    have hlt : pos.length < k + n := by omega
    rw [hm.2 ⟨pos.length, hlt⟩ pos rfl, unaryEq_eq, unaryEq_eq, hu, hw]
    have heu : finSumFinEquiv.symm ⟨pos.length, hlt⟩ = finSumFinEquiv.symm u ↔ pos.length = u.val :=
      ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
    have hew : finSumFinEquiv.symm ⟨pos.length, hlt⟩ = finSumFinEquiv.symm w ↔ pos.length = w.val :=
      ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
    simp only [f_clr, dif_pos hlt, mem_removePair]
    split_ifs <;> simp_all [heu, hew, boolNot, boolAnd]
  refine ⟨by rw [clearTwoBits, buildRow_length, hv], fun x idx hidx => ?_⟩
  rw [nthBit_eq, hidx, hbuild, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_ofFn]; simp only [f_clr, dif_pos x.isLt]
  by_cases hx : finSumFinEquiv.symm x ∈ removePair S (finSumFinEquiv.symm u) (finSumFinEquiv.symm w) <;> simp [hx]

def setPartnerPair (v_u pmat u_u w_u : List Bool) : List Bool :=
  concatRows (fun a_u =>
    buildRow (fun b_u =>
      let old := nthBit pmat (List.replicate (a_u.length * v_u.length) true ++ b_u)
      match boolOr old (boolOr (boolAnd (unaryEq a_u u_u) (unaryEq b_u w_u))
                               (boolAnd (unaryEq a_u w_u) (unaryEq b_u u_u))) with
      | true :: _ => true | _ => false) v_u) v_u

theorem setPartnerPair_length (v_u pmat u_u w_u : List Bool) :
    (setPartnerPair v_u pmat u_u w_u).length = v_u.length * v_u.length :=
  BitPolyBird.concatRows_length_eq _ v_u v_u.length (fun _ => buildRow_length _ _)

private theorem setPartnerPair_nthBit (v_u pmat u_u w_u idx : List Bool)
    (a b : ℕ) (ha : a < v_u.length) (hb : b < v_u.length) (hidx : idx.length = a * v_u.length + b) :
    nthBit (setPartnerPair v_u pmat u_u w_u) idx =
      if (match boolOr (nthBit pmat (List.replicate (a * v_u.length) true ++ List.replicate b true))
          (boolOr (boolAnd (unaryEq (List.replicate a true) u_u) (unaryEq (List.replicate b true) w_u))
                  (boolAnd (unaryEq (List.replicate a true) w_u) (unaryEq (List.replicate b true) u_u))) with
        | true :: _ => true | _ => false) then [true] else [] := by
  unfold setPartnerPair
  let rowFn : List Bool → List Bool := fun a_u =>
    buildRow (fun b_u =>
      let old := nthBit pmat (List.replicate (a_u.length * v_u.length) true ++ b_u)
      match boolOr old (boolOr (boolAnd (unaryEq a_u u_u) (unaryEq b_u w_u))
                               (boolAnd (unaryEq a_u w_u) (unaryEq b_u u_u))) with
      | true :: _ => true | _ => false) v_u
  have hslice := BitPolyBird.sliceAt_concatRows v_u rowFn v_u (List.replicate a true)
    (fun _ => buildRow_length _ _)
    (fun a₁ a₂ hlen => by
      dsimp only [rowFn]; congr 1; funext b_u
      have heq : ∀ z : List Bool, unaryEq a₁ z = unaryEq a₂ z := fun z => by rw [unaryEq_eq, unaryEq_eq, hlen]
      rw [hlen, heq u_u, heq w_u]) (by simp [ha])
  rw [nthBit_eq, hidx]
  have hrow_idx : (concatRows rowFn v_u)[a * v_u.length + b]? =
      (sliceAt v_u (concatRows rowFn v_u) (List.replicate a true))[b]? := by
    unfold sliceAt; rw [List.getElem?_take_of_lt hb, List.getElem?_drop, List.length_replicate]
  rw [hrow_idx, hslice]
  let cellFn : ℕ → Bool := fun c =>
    match boolOr (nthBit pmat (List.replicate (a * v_u.length) true ++ List.replicate c true))
      (boolOr (boolAnd (unaryEq (List.replicate a true) u_u) (unaryEq (List.replicate c true) w_u))
              (boolAnd (unaryEq (List.replicate a true) w_u) (unaryEq (List.replicate c true) u_u))) with
    | true :: _ => true | _ => false
  have hbr : rowFn (List.replicate a true) = List.ofFn (fun c : Fin v_u.length => cellFn c.val) := by
    dsimp only [rowFn]; apply RandomizedRestoration.buildRow_eq_ofFn; intro c_u _
    dsimp only [cellFn]; rw [List.length_replicate]
    have hnb : nthBit pmat (List.replicate (a * v_u.length) true ++ c_u) =
        nthBit pmat (List.replicate (a * v_u.length) true ++ List.replicate c_u.length true) := by
      rw [nthBit_eq, nthBit_eq]; simp
    have heq : ∀ z : List Bool, unaryEq c_u z = unaryEq (List.replicate c_u.length true) z := fun z => by
      rw [unaryEq_eq, unaryEq_eq, List.length_replicate]
    rw [hnb, heq w_u, heq u_u]
  rw [hbr, List.getElem?_eq_getElem (by simp [hb]), Option.getD_some, List.getElem_ofFn]

@[bitpoly] theorem setPartnerPair_bitPoly {m : ℕ} {fv fp fu fw : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hp : BitPoly fp) (hu : BitPoly fu) (hw : BitPoly fw) :
    BitPoly (fun v => setPartnerPair (fv v) (fp v) (fu v) (fw v)) := by bitpoly

def extractMatchingStep (v_u w_u adj tape u_u st : List Bool) : List Bool :=
  let ok := unpackFst st; let r := unpackSnd st; let mask := unpackFst r; let pmat := unpackSnd r
  iteBits ok
    (iteBits (nthBit mask u_u)
      (let mateRes := firstIdxAux (fun wv_u =>
        boolAnd (boolAnd (nthBit mask wv_u) (nthBit adj (List.replicate (u_u.length * v_u.length) true ++ wv_u)))
          (principalDecisionBits v_u w_u adj tape (clearTwoBits v_u mask u_u wv_u))) v_u
      iteBits (unpackFst mateRes)
        (let wv_u := unpackSnd mateRes
         packPair [true] (packPair (clearTwoBits v_u mask u_u wv_u) (setPartnerPair v_u pmat u_u wv_u)))
        (packPair [] (packPair [] [])))
      st)
    st

@[bitpoly] theorem extractMatchingStep_bitPoly {m : ℕ}
    {fv fw fadj ft fu fst : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hw : BitPoly fw) (hadj : BitPoly fadj) (ht : BitPoly ft) (hu : BitPoly fu) (hst : BitPoly fst) :
    BitPoly (fun v => extractMatchingStep (fv v) (fw v) (fadj v) (ft v) (fu v) (fst v)) := by bitpoly

def extractMatchingBits (v_u w_u adj tape initMask : List Bool) : List Bool :=
  let v2 := List.replicate (v_u.length * v_u.length) true
  let cap := List.replicate (2 * v_u.length + v2.length + 10) true
  let initSt := packPair [true] (packPair initMask (List.replicate (v_u.length * v_u.length) false))
  fixedLoop cap initSt (fun u_u st => extractMatchingStep v_u w_u adj tape u_u st) v_u

@[bitpoly] theorem extractMatchingBits_bitPoly {m : ℕ}
    {fv fw fadj ft fm : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hw : BitPoly fw) (hadj : BitPoly fadj) (ht : BitPoly ft) (hm : BitPoly fm) :
    BitPoly (fun v => extractMatchingBits (fv v) (fw v) (fadj v) (ft v) (fm v)) := by bitpoly

def PartnerMatRep {k n : ℕ} (S0 S : Finset (Vertex k n)) (f : Vertex k n → Vertex k n) (pmat : List Bool) : Prop :=
  pmat.length = (k + n) * (k + n) ∧
  ∀ (a b : Fin (k + n)) (idx : List Bool), idx.length = a.val * (k + n) + b.val →
    nthBit pmat idx = if finSumFinEquiv.symm a ∈ S0 \ S ∧ f (finSumFinEquiv.symm a) = finSumFinEquiv.symm b then [true] else []

private def fwdExec {k n : ℕ} (oracle : MatchingOracle k n) (G : EdgeListGraph k n)
    (S0 : Finset (Vertex k n)) : (cl : List Bool) → cl.length ≤ k + n → Option (Finset (Vertex k n) × (Vertex k n → Vertex k n))
  | [], _ => some (S0, id)
  | _ :: cs, hcl =>
    match fwdExec oracle G S0 cs (Nat.le_of_lt (by simp only [List.length_cons] at hcl; omega)) with
    | none => none
    | some (S, f) =>
      let u : Vertex k n := finSumFinEquiv.symm ⟨cs.length, by simp only [List.length_cons] at hcl; omega⟩
      if u ∈ S then
        match (firstSuccess (mateTest oracle G S u) (EdgeListGraph.vertices k n)).value with
        | none => none
        | some wv => some (removePair S u wv, extendPartners u wv f)
      else some (S, f)

private theorem match_boolOr_pair (p1 p2 p3 p4 p5 : Prop)
    [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5] :
    (if (match boolOr (if p1 then [true] else [])
        (boolOr (boolAnd (if p2 then [true] else []) (if p3 then [true] else []))
                (boolAnd (if p4 then [true] else []) (if p5 then [true] else []))) with
      | true :: _ => true | _ => false) then [true] else []) =
    if (p1 ∨ (p2 ∧ p3) ∨ (p4 ∧ p5)) then [true] else [] := by
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;> by_cases h5 : p5 <;>
    simp only [h1, h2, h3, h4, h5, ite_true, ite_false, true_and, false_and, and_true, and_false,
      true_or, false_or, or_true, or_false] <;> rfl

theorem extractMatchingBits_spec {k n w : ℕ} (G : EdgeListGraph k n)
    (S0 : Finset (Vertex k n)) (v_u w_u adj tape initMask : List Bool)
    (hv : v_u.length = k + n) (hw : w_u.length = w)
    (hadj : RandomizedRestoration.AdjRep G adj) (hm0 : MaskRep S0 initMask)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ j : Fin (((k + n) * (k + n)) * w), tape[j.val]?.getD false = t j) :
    let x := drawEdges k n w t
    let R := extractMatching (fun _ => edgeListPrincipalDecision G x) G (EdgeListGraph.vertices k n) S0
    let res := extractMatchingBits v_u w_u adj tape initMask
    match R.partner with
    | none => unpackFst res = []
    | some f => unpackFst res = [true] ∧ PartnerMatRep S0 ∅ f (unpackSnd (unpackSnd res)) := by
  let x := drawEdges k n w t
  let oracle : MatchingOracle k n := fun _ => edgeListPrincipalDecision G x
  let cap := List.replicate (2 * v_u.length + (List.replicate (v_u.length * v_u.length) true).length + 10) true
  let initSt := packPair [true] (packPair initMask (List.replicate (v_u.length * v_u.length) false))
  let step := fun u_u st => extractMatchingStep v_u w_u adj tape u_u st
  have hvis : EdgeListGraph.vertices k n =
      (List.finRange (k + n)).map (fun i => (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm i) := by
    rw [← List.ofFn_eq_map]; apply List.ext_getElem
    · simp [EdgeListGraph.vertices]
    · intro i hi1 hi2; simp only [EdgeListGraph.vertices, List.getElem_ofFn]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]; exact (finSumFinEquiv_symm_apply_castAdd ⟨i, hik⟩).symm
      · have hi_lt : i < k + n := by rw [List.length_ofFn] at hi2; exact hi2
        rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]
        rw [show (⟨i, hi_lt⟩ : Fin (k + n)) = Fin.natAdd k ⟨i - k, by omega⟩ from Fin.ext (by simp; omega), finSumFinEquiv_symm_apply_natAdd]
  have hfwd_to_extract : ∀ (cl : List Bool) (hcl : cl.length ≤ k + n),
      match fwdExec oracle G S0 cl hcl with
      | none => (extractMatching oracle G (EdgeListGraph.vertices k n) S0).partner = none
      | some (S, f) =>
        (∀ v ∈ S, cl.length ≤ ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val) ∧ S ⊆ S0 ∧ (∀ v ∈ S, f v = v) ∧
        ((extractMatching oracle G (EdgeListGraph.vertices k n) S0).partner =
          (extractMatching oracle G ((EdgeListGraph.vertices k n).drop cl.length) S).partner.map (fun g v => if v ∈ S then g v else f v)) := by
    intro cl hcl; induction cl with
    | nil =>
      simp only [fwdExec, List.length_nil, List.drop_zero]
      refine ⟨fun _ _ => Nat.zero_le _, Finset.Subset.refl _, fun _ _ => rfl, ?_⟩
      cases hR : (extractMatching oracle G (EdgeListGraph.vertices k n) S0).partner with
      | none => rfl
      | some g =>
        simp only [Option.map_some]; congr 1; funext v
        by_cases hv : v ∈ S0
        · simp [hv]
        · simp only [hv, ite_false, id_eq]
          have hfix : ∀ (vs : List (Vertex k n)) (T : Finset (Vertex k n)) (h : Vertex k n → Vertex k n),
              (extractMatching oracle G vs T).partner = some h → ∀ z, z ∉ T → h z = z := by
            intro vs; induction vs with
            | nil => intro T h hE z _; simp only [extractMatching] at hE; split_ifs at hE <;> cases hE; rfl
            | cons a as iha =>
              intro T h hE z hz; simp only [extractMatching] at hE
              by_cases ha : a ∈ T
              · rw [if_pos ha] at hE
                cases hm : (firstSuccess (mateTest oracle G T a) (EdgeListGraph.vertices k n)).value with
                | none => simp [hm] at hE
                | some b =>
                  simp only [hm] at hE
                  cases hR' : (extractMatching oracle G as (removePair T a b)).partner with
                  | none => simp [hR'] at hE
                  | some h' =>
                    rw [hR'] at hE; simp only [Option.map_some, Option.some.injEq] at hE; subst h
                    have hbS : b ∈ T := by
                      have hs := (firstSuccess_sound _ _ b hm).2
                      simp only [mateTest, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1
                    have hza : z ≠ a := fun h => hz (h ▸ ha); have hzb : z ≠ b := fun h => hz (h ▸ hbS)
                    simp [extendPartners, hza, hzb, iha _ _ hR' z (fun h => hz ((mem_removePair T a b z).mp h).1)]
              · rw [if_neg ha] at hE; exact iha T h hE z hz
          exact hfix _ S0 g hR v hv
    | cons _ cs ih =>
      have hcs : cs.length < k + n := by simp only [List.length_cons] at hcl; omega
      have ih' := ih (Nat.le_of_lt hcs); dsimp only [fwdExec]
      cases hf : fwdExec oracle G S0 cs (Nat.le_of_lt hcs) with
      | none => rw [hf] at ih'; exact ih'
      | some p =>
        rcases p with ⟨S, f⟩; rw [hf] at ih'; rcases ih' with ⟨hge, hsub, hfid, hpart⟩
        let u : Vertex k n := finSumFinEquiv.symm ⟨cs.length, hcs⟩
        have hdrop : (EdgeListGraph.vertices k n).drop cs.length = u :: (EdgeListGraph.vertices k n).drop (cs.length + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [EdgeListGraph.vertices_length]; exact hcs)]
          congr 1
          have hget : ∀ (l₁ l₂ : List (Vertex k n)) (h : l₁ = l₂) (i : ℕ) (hi1 : i < l₁.length),
              l₁[i]'hi1 = l₂[i]'(h ▸ hi1) := by rintro _ _ rfl _ _; rfl
          exact (hget _ _ hvis cs.length (by rw [EdgeListGraph.vertices_length]; exact hcs)).trans (by simp [u])
        rw [hdrop] at hpart
        dsimp only
        by_cases hu : u ∈ S
        · rw [if_pos hu]; simp only [extractMatching, if_pos hu] at hpart
          cases hm : (firstSuccess (mateTest oracle G S u) (EdgeListGraph.vertices k n)).value with
          | none => simp [hm] at hpart ⊢; exact hpart
          | some wv =>
            simp only [hm] at hpart ⊢
            have hws : wv ∈ S := by
              have hs := (firstSuccess_sound _ _ wv hm).2; simp only [mateTest, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1
            refine ⟨?_, fun z hz => hsub ((mem_removePair S u wv z).mp hz).1, ?_, ?_⟩
            · intro z hz; obtain ⟨hzS, hzu, _⟩ := (mem_removePair S u wv z).mp hz; have h1 := hge z hzS
              have hne : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) z).val ≠ cs.length := by
                intro heq; apply hzu; simpa [u] using congrArg finSumFinEquiv.symm (Fin.ext heq : finSumFinEquiv z = ⟨cs.length, hcs⟩)
              simp only [List.length_cons]; omega
            · intro z hz; obtain ⟨hzS, hzu, hzw⟩ := (mem_removePair S u wv z).mp hz
              simp [u, extendPartners, hzu, hzw, hfid z hzS]
            · rw [hpart]; cases hR : (extractMatching oracle G ((EdgeListGraph.vertices k n).drop (cs.length + 1)) (removePair S u wv)).partner with
              | none => rfl
              | some g =>
                simp only [Option.map_some]; congr 1; funext z
                by_cases hzrem : z ∈ removePair S u wv
                · obtain ⟨hzS, hzu, hzw⟩ := (mem_removePair S u wv z).mp hzrem
                  simp [u, hzrem, hzS, extendPartners, hzu, hzw]
                · by_cases hzu : z = u
                  · subst z; simp [u, hzrem, hu, extendPartners]
                  · by_cases hzw : z = wv
                    · subst z; simp [u, hzrem, hws, hzu, extendPartners]
                    · have hzS : z ∉ S := fun h => hzrem ((mem_removePair S u wv z).mpr ⟨h, hzu, hzw⟩)
                      simp [u, hzrem, hzS, extendPartners, hzu, hzw]
        · rw [if_neg hu]; simp only [extractMatching, if_neg hu] at hpart
          refine ⟨?_, hsub, hfid, hpart⟩; intro z hz; have h1 := hge z hz
          have hne : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) z).val ≠ cs.length := by
            intro heq; apply hu; have hzeq : z = u := by simpa [u] using congrArg finSumFinEquiv.symm (Fin.ext heq : finSumFinEquiv z = ⟨cs.length, hcs⟩)
            rwa [← hzeq]
          simp only [List.length_cons]; omega
  have hloop_inv : ∀ (cl : List Bool) (hcl : cl.length ≤ k + n),
      let st := rawLoop initSt step cl
      st.length ≤ cap.length ∧
      match fwdExec oracle G S0 cl hcl with
      | none => unpackFst st = []
      | some (S, f) => unpackFst st = [true] ∧ MaskRep S (unpackFst (unpackSnd st)) ∧ PartnerMatRep S0 S f (unpackSnd (unpackSnd st)) := by
    intro cl hcl; induction cl with
    | nil =>
      dsimp only [rawLoop, fwdExec, initSt]
      simp only [unpackFst_packPair, unpackSnd_packPair]
      refine ⟨by simp only [cap, packPair_length, List.length_cons, List.length_nil, hm0.1, List.length_replicate, hv]; omega, trivial, hm0,
        ⟨by simp [hv], fun a b idx hidx => by
          simp only [Finset.sdiff_self, Finset.notMem_empty, false_and, ite_false]; rw [nthBit_eq]
          by_cases hlt : idx.length < (List.replicate (v_u.length * v_u.length) false).length
          · rw [List.getElem?_eq_getElem hlt, List.getElem_replicate]; rfl
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl⟩⟩
    | cons _ cs ih =>
      have hcs : cs.length < k + n := by simp only [List.length_cons] at hcl; omega
      obtain ⟨ih_len, ih_spec⟩ := ih (Nat.le_of_lt hcs); dsimp only [rawLoop, fwdExec]
      cases hf : fwdExec oracle G S0 cs (Nat.le_of_lt hcs) with
      | none =>
        rw [hf] at ih_spec; dsimp only at ih_spec ⊢
        have hst_eq : step cs (rawLoop initSt step cs) = extractMatchingStep v_u w_u adj tape cs (rawLoop initSt step cs) := rfl
        rw [hst_eq]; unfold extractMatchingStep; rw [ih_spec, iteBits_false]; exact ⟨ih_len, ih_spec⟩
      | some p =>
        rcases p with ⟨S, f⟩; rw [hf] at ih_spec; dsimp only at ih_spec ⊢; rcases ih_spec with ⟨hok, hmask, hpmat⟩
        let u_fin : Fin (k + n) := ⟨cs.length, hcs⟩; let u : Vertex k n := finSumFinEquiv.symm u_fin
        have hst_eq : step cs (rawLoop initSt step cs) = extractMatchingStep v_u w_u adj tape cs (rawLoop initSt step cs) := rfl
        rw [hst_eq]; unfold extractMatchingStep; rw [hok, iteBits_true, hmask.2 u_fin cs rfl]
        by_cases hu : u ∈ S
        · rw [if_pos hu, if_pos hu, iteBits_true]
          have hpred_eq : ∀ (wv_u : List Bool) (hwv : wv_u.length < v_u.length),
              (match boolAnd (boolAnd (nthBit (unpackFst (unpackSnd (rawLoop initSt step cs))) wv_u)
                  (nthBit adj (List.replicate (cs.length * v_u.length) true ++ wv_u)))
                  (principalDecisionBits v_u w_u adj tape (clearTwoBits v_u (unpackFst (unpackSnd (rawLoop initSt step cs))) cs wv_u)) with
                | true :: _ => true | _ => false) = mateTest oracle G S u (finSumFinEquiv.symm ⟨wv_u.length, by omega⟩) := by
            intro wv_u hwv; let w_fin : Fin (k + n) := ⟨wv_u.length, by omega⟩
            rw [hmask.2 w_fin wv_u rfl, hadj.2 u_fin w_fin _ (by simp [hv, u_fin, w_fin]),
              principalDecisionBits_eq G (removePair S u (finSumFinEquiv.symm w_fin)) v_u w_u adj tape _ hv hw hadj
                (clearTwoBits_rep hv hmask u_fin w_fin rfl rfl) t htape]
            unfold mateTest oracle
            by_cases h1 : finSumFinEquiv.symm w_fin ∈ S <;> cases h2 : G.adjacent u (finSumFinEquiv.symm w_fin) <;>
              cases h3 : edgeListPrincipalDecision G x (removePair S u (finSumFinEquiv.symm w_fin))
            all_goals simp [w_fin, h1, h2, h3, boolAnd]
          have hfs_eq : ∀ (l : List (Fin (k + n))) (q : Vertex k n → Bool),
              (firstSuccess q (l.map finSumFinEquiv.symm)).value = (l.find? (fun a => q (finSumFinEquiv.symm a))).map finSumFinEquiv.symm := by
            intro l q; induction l with | nil => rfl | cons a as ihl => simp only [List.map_cons, firstSuccess, List.find?_cons]; cases hq : q (finSumFinEquiv.symm a) <;> simp [hq, ihl]
          have hidx_spec := firstIdxAux_spec _ (fun pos => if h : pos < k + n then mateTest oracle G S u (finSumFinEquiv.symm ⟨pos, h⟩) else false)
            v_u (fun wv_u hwv => by rw [dif_pos (by omega)]; exact hpred_eq wv_u hwv)
          have hfind_eq : (firstSuccess (mateTest oracle G S u) (EdgeListGraph.vertices k n)).value =
              ((List.finRange v_u.length).find? (fun a => if h : a.val < k + n then mateTest oracle G S u (finSumFinEquiv.symm ⟨a.val, h⟩) else false)).map
                (fun a => finSumFinEquiv.symm ⟨a.val, by omega⟩) := by
            rw [hvis, hfs_eq]
            have hcast : List.finRange (k + n) = (List.finRange v_u.length).map (fun a => ⟨a.val, by omega⟩) := by
              apply List.ext_getElem <;> simp [hv]
            rw [hcast, List.find?_map]
            have hfn : ((fun a : Fin (k + n) => mateTest oracle G S u (finSumFinEquiv.symm a)) ∘ fun a : Fin v_u.length => (⟨a.val, by omega⟩ : Fin (k + n))) =
                (fun a : Fin v_u.length => if h : a.val < k + n then mateTest oracle G S u (finSumFinEquiv.symm ⟨a.val, h⟩) else false) := by
              funext a; simp [Function.comp, show a.val < k + n by omega]
            rw [hfn]
            cases (List.finRange v_u.length).find? _ <;> rfl
          rw [hfind_eq]
          cases hfind : (List.finRange v_u.length).find? _ with
          | none =>
            rw [hfind] at hidx_spec; simp only [Option.map_none, hidx_spec, iteBits_false]
            exact ⟨by simp only [cap, packPair_length, List.length_nil, List.length_replicate]; omega, by simp⟩
          | some widx =>
            rw [hfind] at hidx_spec; rcases hidx_spec with ⟨hmatch_ok, hmatch_val⟩
            simp only [Option.map_some, hmatch_ok, iteBits_true, unpackFst_packPair, unpackSnd_packPair]
            let w_fin : Fin (k + n) := ⟨widx.val, by omega⟩; let wv : Vertex k n := finSumFinEquiv.symm w_fin
            have hmask' := clearTwoBits_rep hv hmask u_fin w_fin rfl hmatch_val
            have hws : wv ∈ S := by
              have hs := List.find?_some hfind; rw [dif_pos w_fin.isLt] at hs; simp only [mateTest, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1
            have hne_uw : u ≠ wv := by
              have hs := List.find?_some hfind; rw [dif_pos w_fin.isLt] at hs; simp only [mateTest, Bool.and_eq_true, EdgeListGraph.adjacent_eq_true] at hs; exact hs.1.2.ne
            refine ⟨by simp only [cap, packPair_length, List.length_cons, List.length_nil, clearTwoBits, buildRow_length, setPartnerPair_length, List.length_replicate, hv]; omega,
              trivial, hmask', ⟨by rw [setPartnerPair_length, hv], fun a b idx hidx => ?_⟩⟩
            rw [setPartnerPair_nthBit v_u _ cs _ idx a.val b.val (by omega) (by omega) (by rw [hv]; exact hidx)]
            rw [hpmat.2 a b (List.replicate (a.val * v_u.length) true ++ List.replicate b.val true) (by simp [hv]),
              unaryEq_eq, unaryEq_eq, unaryEq_eq, unaryEq_eq, List.length_replicate, List.length_replicate, hmatch_val]
            have ha_u : finSumFinEquiv.symm a = u ↔ a.val = cs.length :=
              ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
            have ha_w : finSumFinEquiv.symm a = wv ↔ a.val = widx.val :=
              ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
            have hb_u : finSumFinEquiv.symm b = u ↔ b.val = cs.length :=
              ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
            have hb_w : finSumFinEquiv.symm b = wv ↔ b.val = widx.val :=
              ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
            have hSsub : S ⊆ S0 := by have hfe := hfwd_to_extract cs (Nat.le_of_lt hcs); rw [hf] at hfe; exact hfe.2.1
            rw [match_boolOr_pair]
            change (if _ then [true] else []) =
              if finSumFinEquiv.symm a ∈ S0 \ removePair S u wv ∧ extendPartners u wv f (finSumFinEquiv.symm a) = finSumFinEquiv.symm b
              then [true] else []
            congr 1; apply propext; constructor
            · rintro (hmem | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · have hau : finSumFinEquiv.symm a ≠ u := fun h => (Finset.mem_sdiff.mp hmem.1).2 (h ▸ hu)
                have haw : finSumFinEquiv.symm a ≠ wv := fun h => (Finset.mem_sdiff.mp hmem.1).2 (h ▸ hws)
                exact ⟨by simp [Finset.mem_sdiff, mem_removePair, (Finset.mem_sdiff.mp hmem.1).1, (Finset.mem_sdiff.mp hmem.1).2, hau, haw],
                  by simpa [extendPartners, hau, haw] using hmem.2⟩
              · have hau := ha_u.mpr h1; have hbw := hb_w.mpr h2
                exact ⟨by simp [Finset.mem_sdiff, mem_removePair, hau, hSsub hu], by rw [hau, hbw]; simp [extendPartners]⟩
              · have haw := ha_w.mpr h1; have hbu := hb_u.mpr h2
                exact ⟨by simp [Finset.mem_sdiff, mem_removePair, haw, hSsub hws], by rw [haw, hbu]; simp [extendPartners, Ne.symm hne_uw]⟩
            · rintro ⟨hinRem, hext⟩
              by_cases h1 : a.val = cs.length
              · have hau := ha_u.mpr h1
                have hbw : finSumFinEquiv.symm b = wv := by simpa [hau, extendPartners] using hext.symm
                exact Or.inr (Or.inl ⟨h1, hb_w.mp hbw⟩)
              · by_cases h2 : a.val = widx.val
                · have haw := ha_w.mpr h2
                  have hbu : finSumFinEquiv.symm b = u := by simpa [haw, extendPartners, Ne.symm hne_uw] using hext.symm
                  exact Or.inr (Or.inr ⟨h2, hb_u.mp hbu⟩)
                · have hau : finSumFinEquiv.symm a ≠ u := fun h => h1 (ha_u.mp h)
                  have haw : finSumFinEquiv.symm a ≠ wv := fun h => h2 (ha_w.mp h)
                  have hinS : finSumFinEquiv.symm a ∈ S0 \ S := by
                    simp [Finset.mem_sdiff, mem_removePair, hau, haw] at hinRem ⊢
                    exact hinRem
                  exact Or.inl ⟨hinS, by simpa [extendPartners, hau, haw] using hext⟩
        · rw [if_neg hu, if_neg hu, iteBits_false]; exact ⟨ih_len, hok, hmask, hpmat⟩
  have heq_fixed : extractMatchingBits v_u w_u adj tape initMask = rawLoop initSt step v_u :=
    fixedLoop_eq_rawLoop_of_len cap initSt step v_u (fun p hp => (hloop_inv p (by omega)).1)
  have hfin_loop := (hloop_inv v_u (by omega)).2
  have hfin_ext := hfwd_to_extract v_u (by omega)
  have hdrop_all : (EdgeListGraph.vertices k n).drop v_u.length = [] := by rw [List.drop_eq_nil_iff, EdgeListGraph.vertices_length, hv]
  dsimp only; rw [heq_fixed]
  cases hf : fwdExec oracle G S0 v_u (by omega) with
  | none => rw [hf] at hfin_loop hfin_ext; rw [hfin_ext]; exact hfin_loop
  | some p =>
    rcases p with ⟨S, f⟩; rw [hf] at hfin_loop hfin_ext
    rcases hfin_loop with ⟨hok, hmask, hpmat⟩; rcases hfin_ext with ⟨hge, _, _, hpart⟩
    have hSempty : S = ∅ := by
      ext v; simp only [Finset.notMem_empty, iff_false]; intro hvS
      have h1 := hge v hvS; have h2 := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).isLt; omega
    subst hSempty; rw [hdrop_all] at hpart; simp only [extractMatching, ite_true, Option.map_some] at hpart
    rw [hpart]; refine ⟨hok, ?_⟩
    have hf_eq : (fun v => if v ∈ (∅ : Finset (Vertex k n)) then id v else f v) = f := by funext v; simp
    rw [hf_eq]; exact hpmat

end BitPolyMatching
end MMN.RandomizedQuartic
