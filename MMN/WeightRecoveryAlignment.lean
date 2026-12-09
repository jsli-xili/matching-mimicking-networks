/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CertificateProfileSearchAlignment

/-! # Semantic alignment: Weight recovery and isolation retry

Proves semantic equivalence with the graph-level definitions for:
1. `ExpMatRep`: representation invariant for a recovered exponent map `f : EdgeLabel k n → ℕ`.
2. `recoverProfileBits_spec` ↔ `recoverProfile G P (drawIsolationWeights ...) (drawEdges ...) (2 ^ c)`.
3. `firstRecoveredBits_spec` ↔ `firstRecovered (trialRecovery G P a c) L draws`.
-/

namespace MMN.RandomizedQuartic
namespace WeightRecoveryAlignment

open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyRankAndRecovery
open BitPolyStepCore BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding
open CertificateProfileAlignment CertificateProfileSearchAlignment

/-- Representation invariant for an exponent function `f : EdgeLabel k n → ℕ` stored as
`(k+n)^2` blocks of `(s + 1)`-padded unary words (`s = profileExponentBound k r`). -/
def ExpMatRep {k n : ℕ} (f : EdgeLabel k n → ℕ) (v_u s1_u expMat : List Bool) : Prop :=
  v_u.length = k + n ∧
  ∀ (e : EdgeLabel k n) (e_u : List Bool), e_u.length = (edgeLabelIndex k n e).val →
    (countTrue (sliceAt s1_u expMat e_u)).length = f e

/-! ## 1. Helper lemmas for `binToUnaryBounded`, `drawIsolationWeights`, and `recoverCoordinates` -/

private theorem binToUnaryAux_acc_allTrue (cap xs : List Bool) :
    (∀ b ∈ unpackFst (unpackSnd (binToUnaryAux cap xs)), b = true) ∧
    (∀ b ∈ unpackSnd (unpackSnd (binToUnaryAux cap xs)), b = true) := by
  induction xs with
  | nil =>
    simp only [binToUnaryAux, unpackFst_packPair, unpackSnd_packPair]
    constructor
    · intro b hb
      have hm := List.mem_of_mem_take hb
      simp only [List.mem_singleton] at hm; exact hm
    · intro b hb; cases hb
  | cons bit tl ih =>
    rcases ih with ⟨hp2, hacc⟩
    unfold binToUnaryAux binToUnaryStep
    dsimp only
    have hp2_next : ∀ c ∈ (unpackFst (unpackSnd (binToUnaryAux cap tl)) ++ unpackFst (unpackSnd (binToUnaryAux cap tl))).take (cap.length + 1), c = true :=
      fun c hc => (List.mem_append.mp (List.mem_of_mem_take hc)).elim (hp2 c) (hp2 c)
    have hacc_new : ∀ c ∈ (unpackSnd (unpackSnd (binToUnaryAux cap tl)) ++ unpackFst (unpackSnd (binToUnaryAux cap tl))).take cap.length, c = true :=
      fun c hc => (List.mem_append.mp (List.mem_of_mem_take hc)).elim (hacc c) (hp2 c)
    cases unpackFst (binToUnaryAux cap tl) with
    | nil =>
      simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]
      exact ⟨(fun c hc => by cases hc), (fun c hc => by cases hc)⟩
    | cons b bs =>
      cases b with
      | false =>
        simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]
        exact ⟨(fun c hc => by cases hc), (fun c hc => by cases hc)⟩
      | true =>
        simp only [iteBits]
        cases bit with
        | false =>
          simp only [Bool.false_eq_true, ite_false, unpackFst_packPair, unpackSnd_packPair]
          exact ⟨hp2_next, hacc⟩
        | true =>
          simp only [ite_true]
          cases unaryLe (unpackSnd (unpackSnd (binToUnaryAux cap tl)) ++ unpackFst (unpackSnd (binToUnaryAux cap tl))) cap with
          | nil =>
            simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]
            exact ⟨(fun c hc => by cases hc), (fun c hc => by cases hc)⟩
          | cons d ds =>
            cases d with
            | false =>
              simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]
              exact ⟨(fun c hc => by cases hc), (fun c hc => by cases hc)⟩
            | true =>
              simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]
              exact ⟨hp2_next, hacc_new⟩

private theorem unaryDiv_allTrue (a b : List Bool) : ∀ c ∈ unaryDiv a b, c = true := by
  unfold unaryDiv
  cases b with
  | nil => intro c hc; cases hc
  | cons b0 bs =>
    suffices ∀ (xs : List Bool),
        ∀ c ∈ fixedLoop a [] (fun _ acc =>
          let next := true :: acc
          iteBits (unaryLe (List.replicate (next.length * (b0 :: bs).length) true) a) next acc) xs, c = true by
      exact this a
    intro xs
    induction xs with
    | nil =>
      intro c hc
      simp only [fixedLoop, List.take_nil] at hc
      cases hc
    | cons _ tl ih =>
      intro c hc
      unfold fixedLoop at hc
      have hm := List.mem_of_mem_take hc
      dsimp only at hm
      rw [unaryLe_eq] at hm
      split_ifs at hm
      · rw [iteBits_true] at hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · rfl
        · exact ih c hmem
      · rw [iteBits_false] at hm
        exact ih c hm

private theorem queryCertWeightBits_snd_allTrue
    (k_u n_u r_u c_u wWidth_u adj yTape wMat rowA rowB colA colB : List Bool) :
    ∀ b ∈ unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wMat rowA rowB colA colB), b = true := by
  unfold queryCertWeightBits
  dsimp only
  cases boolAnd (boolNot (signedIsZeroBits _)) (boolAnd (boolNot (signedIsZeroBits _)) (unaryLe _ _)) with
  | nil => simp [iteBits, unpackSnd_packPair]
  | cons b bs =>
    cases b with
    | false => simp [iteBits, unpackSnd_packPair]
    | true =>
      simp only [iteBits, unpackSnd_packPair]
      intro c hc
      have hm := List.mem_of_mem_drop hc
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact unaryDiv_allTrue _ _ c hm1
      · exact List.eq_of_mem_replicate hm2

private theorem binToUnaryBounded_snd_allTrue (cap ds : List Bool) :
    ∀ b ∈ unpackSnd (binToUnaryBounded cap ds), b = true := by
  unfold binToUnaryBounded
  rw [unpackSnd_packPair]
  exact (binToUnaryAux_acc_allTrue cap ds.reverse).2

private theorem drawDyadicWord_val_nat {m w : ℕ} (w_u tape idx_u : List Bool)
    (hw : w_u.length = w) (t : Seed (m * w))
    (htape : ∀ j : Fin (m * w), tape[j.val]?.getD false = t j)
    (i : Fin m) (hi : idx_u.length = i.val) :
    Binary.value (drawDyadicWord w_u tape idx_u) = (weightIndices m w t i).val + 1 := by
  have hz := drawDyadicWord_value w_u tape idx_u hw i hi t htape
  have hdy : drawDyadic m w t i = ((weightIndices m w t i).val + 1 : ℤ) := by
    unfold drawDyadic weightIndices; rfl
  rw [hdy] at hz
  exact Int.ofNat.inj hz

private theorem recoverCoordinates_none_iff {E : Type*} [DecidableEq E]
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (m : ℕ) (labels : List E) :
    recoverCoordinates query s w m labels = none ↔
      ∃ e ∈ labels, recoverCoordinate query s w m e = none := by
  induction labels with
  | nil => simp [recoverCoordinates]
  | cons a tl ih =>
    simp only [recoverCoordinates]
    cases ha : recoverCoordinate query s w m a with
    | none =>
      simp only [true_iff]
      exact ⟨a, List.mem_cons_self .., ha⟩
    | some v =>
      cases htl : recoverCoordinates query s w m tl with
      | none =>
        simp only [true_iff]
        rcases ih.mp htl with ⟨e, he, hne⟩
        exact ⟨e, List.mem_cons_of_mem a he, hne⟩
      | some f =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro e he hne
        rcases List.mem_cons.mp he with rfl | hetl
        · rw [ha] at hne; cases hne
        · have := ih.mpr ⟨e, hetl, hne⟩
          rw [htl] at this; cases this

private theorem recoverCoordinates_some_apply {E : Type*} [DecidableEq E]
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (m : ℕ) (labels : List E)
    (f : E → ℕ) (hf : recoverCoordinates query s w m labels = some f)
    (e : E) (he : e ∈ labels) :
    recoverCoordinate query s w m e = some (f e) := by
  induction labels generalizing f with
  | nil => cases he
  | cons a tl ih =>
    simp only [recoverCoordinates] at hf
    cases ha : recoverCoordinate query s w m a with
    | none => rw [ha] at hf; cases hf
    | some v =>
      rw [ha] at hf
      cases htl : recoverCoordinates query s w m tl with
      | none => rw [htl] at hf; cases hf
      | some g =>
        rw [htl] at hf
        have hfg : Function.update g a v = f := Option.some.inj hf
        subst hfg
        by_cases hea : e = a
        · subst hea; simp [ha]
        · rcases List.mem_cons.mp he with rfl | hetl
          · exact absurd rfl hea
          · simp only [Function.update_of_ne hea]
            exact ih g htl hetl

private theorem edgeLabelIndex_sym2_val {k n : ℕ} (u w : Vertex k n) :
    (edgeLabelIndex k n s(u, w)).val =
      min ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) w).val * (k + n) +
      max ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) w).val := by
  unfold edgeLabelIndex unorderedIndex
  simp only [Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  set a : Fin (k + n) := finSumFinEquiv u
  set b : Fin (k + n) := finSumFinEquiv w
  change (max a b).val + (k + n) * (min a b).val = min a.val b.val * (k + n) + max a.val b.val
  by_cases h : a.val ≤ b.val
  · have h' : a ≤ b := h
    rw [max_eq_right h', min_eq_left h', Nat.min_eq_left h, Nat.max_eq_right h]; ring
  · have hle : b.val ≤ a.val := by omega
    have h' : b ≤ a := hle
    rw [max_eq_left h', min_eq_right h', Nat.min_eq_right hle, Nat.max_eq_left hle]; ring

private theorem edgeLabelIndex_div_mod {k n : ℕ} (e : EdgeLabel k n) :
    (edgeLabelIndex k n e).val / (k + n) ≤ (edgeLabelIndex k n e).val % (k + n) := by
  induction e using Sym2.ind with
  | h u w =>
    have hkn : 0 < k + n := Nat.lt_of_le_of_lt (Nat.zero_le _) ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).isLt
    set a := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).val
    set b := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) w).val
    have ha : a < k + n := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) u).isLt
    have hb : b < k + n := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) w).isLt
    rw [edgeLabelIndex_sym2_val]
    have hmax : max a b < k + n := max_lt ha hb
    have hdiv : (min a b * (k + n) + max a b) / (k + n) = min a b := by
      rw [Nat.mul_comm, Nat.mul_add_div hkn, Nat.div_eq_of_lt hmax, Nat.add_zero]
    have hmod : (min a b * (k + n) + max a b) % (k + n) = max a b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmax]
    rw [hdiv, hmod]
    exact min_le_max

private theorem edgeLabelIndex_of_div_le_mod {k n : ℕ} (idx : ℕ) (hidx : idx < (k + n) * (k + n))
    (hle : idx / (k + n) ≤ idx % (k + n)) :
    ∃ e : EdgeLabel k n, (edgeLabelIndex k n e).val = idx := by
  have hkn : 0 < k + n := by
    by_contra h0; push_neg at h0
    have : k + n = 0 := by omega
    rw [this] at hidx; simp at hidx
  have hr : idx / (k + n) < k + n := Nat.div_lt_of_lt_mul hidx
  have hc : idx % (k + n) < k + n := Nat.mod_lt idx hkn
  let u : Vertex k n := (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨idx / (k + n), hr⟩
  let w : Vertex k n := (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨idx % (k + n), hc⟩
  refine ⟨s(u, w), ?_⟩
  rw [edgeLabelIndex_sym2_val]
  simp only [u, w, Equiv.apply_symm_apply, Nat.min_eq_left hle, Nat.max_eq_right hle]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx (k + n)

private theorem edgeLabelIndex_injective {k n : ℕ} :
    Function.Injective (edgeLabelIndex k n) := (edgeLabelIndex k n).injective

/-! ## 2. `recoverProfileBits_spec` -/

theorem recoverProfileBits_spec {k n a c : ℕ} (G : EdgeListGraph k n) (P : CertificateProfile G)
    (k_u n_u r_u a_u c_u wMax_u adj wTape yTape rowA rowB colA colB : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size)
    (ha : a_u.length = a) (hc : c_u.length = c) (hwMax_len : 2 ^ a ≤ wMax_u.length)
    (hkn : 0 < k + n)
    (hk_true : ∀ b ∈ k_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (wSeed : Seed (((k + n) * (k + n)) * a))
    (hwTape : ∀ idx : Fin (((k + n) * (k + n)) * a), wTape[idx.val]?.getD false = wSeed idx)
    (ySeed : Seed (((k + n) * (k + n)) * c))
    (hyTape : ∀ idx : Fin (((k + n) * (k + n)) * c), yTape[idx.val]?.getD false = ySeed idx) :
    let w := drawIsolationWeights k n a wSeed
    let y := drawEdges k n c ySeed
    let res := recoverProfileBits k_u n_u r_u a_u c_u wMax_u adj wTape yTape rowA rowB colA colB
    match recoverProfile G P w y (2 ^ c) with
    | none => unpackFst res = []
    | some f =>
      unpackFst res = [true] ∧
      ExpMatRep f (k_u ++ n_u) (true :: profileExponentBoundUnary k_u r_u) (unpackSnd res) := by
  intro w y res
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  set v_u := k_u ++ n_u
  set v2_u := List.replicate (v_u.length * v_u.length) true
  set s_u := profileExponentBoundUnary k_u r_u
  set s := profileExponentBound k P.size
  have hs_len : s_u.length = s := by
    have := profileExponentBoundUnary_length k_u r_u
    rwa [hk, hr] at this
  set wWidth_u := true :: List.replicate ((s_u.length + 1) * wMax_u.length + 2) true
  have hwWidth_len : wWidth_u.length = (s + 1) * wMax_u.length + 3 := by simp [wWidth_u, hs_len]
  set baseWMat := concatRows (fun e_u =>
    padFalse wWidth_u (unpackSnd (binToUnaryBounded wMax_u (drawDyadicWord a_u wTape e_u)))) v2_u
  -- Prove WeightMatRep for baseWMat
  have hw_le_wMax : ∀ e : EdgeLabel k n, w e ≤ wMax_u.length := fun e =>
    le_trans (drawIsolationWeights_le k n a wSeed e) hwMax_len
  have hbaseW_rep : WeightMatRep w v_u wWidth_u baseWMat := by
    refine ⟨hv, ?_⟩
    intro a_v b_v e_u he_u_ab
    let e : EdgeLabel k n := s(finSumFinEquiv.symm a_v, finSumFinEquiv.symm b_v)
    have he_u : e_u.length = (edgeLabelIndex k n e).val := by
      rw [he_u_ab, edgeLabelIndex_sym2_val]; simp
    have hlt : e_u.length < v2_u.length := by simp [v2_u, hv, he_u, (edgeLabelIndex k n e).isLt]
    have hcongr : ∀ u v : List Bool, u.length = v.length →
        unpackSnd (binToUnaryBounded wMax_u (drawDyadicWord a_u wTape u)) =
        unpackSnd (binToUnaryBounded wMax_u (drawDyadicWord a_u wTape v)) := by
      intro u v huv; unfold drawDyadicWord sliceAt; rw [huv]
    have hval : Binary.value (drawDyadicWord a_u wTape e_u) = w e :=
      drawDyadicWord_val_nat a_u wTape e_u ha wSeed hwTape (edgeLabelIndex k n e) he_u
    have hdec := binToUnaryBounded_spec wMax_u (drawDyadicWord a_u wTape e_u)
    rw [if_pos (by rw [hval]; exact hw_le_wMax e)] at hdec
    have hlen_dec : (unpackSnd (binToUnaryBounded wMax_u (drawDyadicWord a_u wTape e_u))).length = w e := by
      rw [hdec.2, hval]
    have hle_ww : (unpackSnd (binToUnaryBounded wMax_u (drawDyadicWord a_u wTape e_u))).length ≤ wWidth_u.length := by
      rw [hlen_dec, hwWidth_len]
      have : w e ≤ wMax_u.length := hw_le_wMax e
      have : wMax_u.length ≤ (s + 1) * wMax_u.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
      omega
    have hr := readPaddedIdx_concatRows hlt hcongr (binToUnaryBounded_snd_allTrue _ _) hle_ww
    unfold readPaddedIdx at hr
    rw [hr, hlen_dec]
  -- Helper: WeightMatRep for perturbed weight tables plusWeight and minusWeight
  have hpert_one : ∀ (isPlus : Bool) (e0 : EdgeLabel k n) (idx_u : List Bool),
      idx_u.length = (edgeLabelIndex k n e0).val →
      WeightMatRep (if isPlus then plusWeight s w e0 else minusWeight s w e0) v_u wWidth_u
        (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat idx_u (if isPlus then [true] else [])) := by
    intro isPlus e0 idx_u hidx0
    refine ⟨hv, fun a_v b_v e_u he_u_ab => ?_⟩
    let e : EdgeLabel k n := s(finSumFinEquiv.symm a_v, finSumFinEquiv.symm b_v)
    have he_u : e_u.length = (edgeLabelIndex k n e).val := by rw [he_u_ab, edgeLabelIndex_sym2_val]; simp
    unfold buildPerturbedWeightMat
    let f_cell : List Bool → List Bool := fun x_u =>
      let w_u := countTrue (sliceAt wWidth_u baseWMat x_u)
      let scaled := List.replicate ((true :: s_u).length * w_u.length) true
      iteBits (unaryEq x_u idx_u) (iteBits (if isPlus then [true] else []) (true :: scaled) scaled.tail) scaled
    have hcongr : ∀ u v : List Bool, u.length = v.length → f_cell u = f_cell v := by
      intro u v huv; dsimp only [f_cell]
      have hs : sliceAt wWidth_u baseWMat u = sliceAt wWidth_u baseWMat v := by unfold sliceAt; rw [huv]
      rw [hs, unaryEq_eq, unaryEq_eq, huv]
    have hall : ∀ b ∈ f_cell e_u, b = true := by
      dsimp only [f_cell]; rw [unaryEq_eq]
      cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte, iteBits_true, iteBits_false] <;> split_ifs <;> intro b hb
      · exact List.eq_of_mem_replicate (List.mem_of_mem_tail hb)
      · exact List.eq_of_mem_replicate hb
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact List.eq_of_mem_replicate hb'
      · exact List.eq_of_mem_replicate hb
    have hw_e : (countTrue (sliceAt wWidth_u baseWMat e_u)).length = w e := hbaseW_rep.2 a_v b_v e_u he_u_ab
    have heq_iff : e_u.length = idx_u.length ↔ e = e0 := by
      rw [he_u, hidx0]; exact ⟨fun h => edgeLabelIndex_injective (Fin.ext h), fun h => by rw [h]⟩
    have hcell_len : (f_cell e_u).length = (if isPlus then plusWeight s w e0 else minusWeight s w e0) e := by
      dsimp only [f_cell]; rw [unaryEq_eq]
      cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte, iteBits_true, iteBits_false, plusWeight, minusWeight] <;>
        by_cases he : e = e0 <;>
        simp [he, heq_iff.mpr, mt heq_iff.mp, iteBits_true, iteBits_false, hs_len, hw_e]
    have hle_ww : (f_cell e_u).length ≤ wWidth_u.length := by
      rw [hcell_len, hwWidth_len]
      have hmul : (s + 1) * w e ≤ (s + 1) * wMax_u.length := Nat.mul_le_mul_left _ (hw_le_wMax e)
      cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte, plusWeight, minusWeight] <;> split_ifs <;> omega
    have hlt : e_u.length < v2_u.length := by simp [v2_u, hv, he_u, (edgeLabelIndex k n e).isLt]
    have hr := readPaddedIdx_concatRows hlt hcongr hall hle_ww
    unfold readPaddedIdx at hr; rw [hr, hcell_len]
  have hpert_rep : ∀ (e0 : EdgeLabel k n) (idx_u : List Bool), idx_u.length = (edgeLabelIndex k n e0).val →
      WeightMatRep (plusWeight s w e0) v_u wWidth_u (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat idx_u [true]) ∧
      WeightMatRep (minusWeight s w e0) v_u wWidth_u (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat idx_u []) :=
    fun e0 idx_u h => ⟨hpert_one true e0 idx_u h, hpert_one false e0 idx_u h⟩
  -- Base query alignment
  have hqBase := queryCertWeightBits_spec G P w wMax_u.length hw_le_wMax
    k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB
    hk hn hr hc (by rw [hwWidth_len]; have : wMax_u.length ≤ (s + 1) * wMax_u.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos s); omega)
    hkn hk_true hadj hprof hbaseW_rep ySeed hyTape
  unfold recoverProfile recoverExponent
  dsimp only [res, recoverProfileBits]
  cases hqb : profileWeightQuery G P w y (2 ^ c) with
  | none =>
    dsimp only [w, y] at hqb hqBase
    rw [hqb] at hqBase
    dsimp only [v_u, v2_u, s_u, wWidth_u, baseWMat] at hqBase
    rw [unpackFst_packPair, hqBase]
    rfl
  | some mVal =>
    dsimp only [w, y] at hqb hqBase
    rw [hqb] at hqBase
    rcases hqBase with ⟨hqb_ok, hqb_len⟩
    -- Define coordCheck function matching recoverProfileBits
    let coordCheck : List Bool → List Bool := fun e_u =>
      let rIdx := unaryDiv e_u v_u
      let cIdx := e_u.drop (rIdx.length * v_u.length)
      iteBits (unaryLe rIdx cIdx)
        (let wPlus := buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true]
         let wMinus := buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u []
         let qP := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wPlus rowA rowB colA colB
         let qM := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wMinus rowA rowB colA colB
         let uP := unpackSnd qP; let uM := unpackSnd qM
         let baseVal := List.replicate ((s_u.length + 1) * (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB)).length) true
         let ok1 := boolAnd (unpackFst qP) (unpackFst qM)
         let ok2 := boolAnd (unaryLe baseVal uP) (unaryLe uM baseVal)
         let d1 := uP.drop baseVal.length; let d2 := baseVal.drop uM.length
         let ok3 := boolAnd (unaryEq d1 d2) (unaryLe d1 s_u)
         packPair (boolAnd ok1 (boolAnd ok2 ok3)) (padFalse (true :: s_u) d1))
        (packPair [true] (padFalse (true :: s_u) []))
    have hcoord_spec : ∀ (e0 : EdgeLabel k n) (e_u : List Bool), e_u.length = (edgeLabelIndex k n e0).val →
        match recoverCoordinate (fun z => profileWeightQuery G P z y (2 ^ c)) s w mVal e0 with
        | none => unpackFst (coordCheck e_u) = []
        | some z =>
          unpackFst (coordCheck e_u) = [true] ∧
          (countTrue (unpackSnd (coordCheck e_u))).length = z := by
      intro e0 e_u he_u
      have hdiv_le : e_u.length / (k + n) ≤ e_u.length % (k + n) := by
        rw [he_u]; exact edgeLabelIndex_div_mod e0
      have hrLen : (unaryDiv e_u v_u).length = e_u.length / (k + n) := by rw [unaryDiv_length, hv]
      have hcLen : (e_u.drop ((unaryDiv e_u v_u).length * v_u.length)).length = e_u.length % (k + n) := by
        rw [List.length_drop, hrLen, hv]
        have := Nat.div_add_mod e_u.length (k + n)
        rw [Nat.mul_comm] at this; omega
      have hp_reps := hpert_rep e0 e_u he_u
      have hqP := queryCertWeightBits_spec G P (plusWeight s w e0) ((s + 1) * wMax_u.length + 1)
        (fun e' => by
          unfold plusWeight
          have := Nat.mul_le_mul_left (s + 1) (hw_le_wMax e')
          split_ifs <;> omega)
        k_u n_u r_u c_u wWidth_u adj yTape (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true])
        rowA rowB colA colB hk hn hr hc (by rw [hwWidth_len]; omega) hkn hk_true hadj hprof hp_reps.1 ySeed hyTape
      have hqM := queryCertWeightBits_spec G P (minusWeight s w e0) ((s + 1) * wMax_u.length)
        (fun e' => by
          unfold minusWeight
          have := Nat.mul_le_mul_left (s + 1) (hw_le_wMax e')
          split_ifs <;> omega)
        k_u n_u r_u c_u wWidth_u adj yTape (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [])
        rowA rowB colA colB hk hn hr hc (by rw [hwWidth_len]; omega) hkn hk_true hadj hprof hp_reps.2 ySeed hyTape
      dsimp only [coordCheck]
      rw [unaryLe_eq, hcLen, hrLen, if_pos hdiv_le, iteBits_true]
      unfold recoverCoordinate
      dsimp only [w, y] at hqP hqM ⊢
      cases hP_opt : profileWeightQuery G P (plusWeight s (drawIsolationWeights k n a wSeed) e0) (drawEdges k n c ySeed) (2 ^ c) with
      | none =>
        rw [hP_opt] at hqP
        simp only [unpackFst_packPair, hqP, boolAnd]
      | some uVal =>
        rw [hP_opt] at hqP
        rcases hqP with ⟨hP_ok, hP_len⟩
        cases hM_opt : profileWeightQuery G P (minusWeight s (drawIsolationWeights k n a wSeed) e0) (drawEdges k n c ySeed) (2 ^ c) with
        | none =>
          rw [hM_opt] at hqM
          simp only [unpackFst_packPair, hP_ok, hqM, boolAnd]
        | some vVal =>
          rw [hM_opt] at hqM
          rcases hqM with ⟨hM_ok, hM_len⟩
          have hbase_len : (List.replicate ((s_u.length + 1) * (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB)).length) true).length =
              (s + 1) * mVal := by
            simp only [List.length_replicate, hs_len, hqb_len]
          set base := (s + 1) * mVal
          have hd1_len : ((unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape
              (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true]) rowA rowB colA colB)).drop
              (List.replicate ((s_u.length + 1) * (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB)).length) true).length).length =
              uVal - base := by
            rw [List.length_drop, hP_len, hbase_len]
          have hd2_len : ((List.replicate ((s_u.length + 1) * (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB)).length) true).drop
              (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape
              (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u []) rowA rowB colA colB)).length).length =
              base - vVal := by
            rw [List.length_drop, hbase_len, hM_len]
          have huP_allTrue := queryCertWeightBits_snd_allTrue k_u n_u r_u c_u wWidth_u adj yTape
              (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true]) rowA rowB colA colB
          have hd1_allTrue : ∀ b ∈ (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape
              (buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true]) rowA rowB colA colB)).drop
              (List.replicate ((s_u.length + 1) * (unpackSnd (queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB)).length) true).length, b = true :=
            fun b hb => huP_allTrue b (List.mem_of_mem_drop hb)
          by_cases hok_all : base ≤ uVal ∧ vVal ≤ base ∧ uVal - base = base - vVal ∧ uVal - base ≤ s
          · dsimp only
            rw [if_pos hok_all]
            simp only [unpackFst_packPair, unpackSnd_packPair, hP_ok, hM_ok, unaryLe_eq, unaryEq_eq,
              List.length_drop, List.length_replicate, hqb_len, hP_len, hM_len, hs_len]
            have h1 : (s + 1) * mVal ≤ uVal := hok_all.1
            have h2 : vVal ≤ (s + 1) * mVal := hok_all.2.1
            have h3 : uVal - (s + 1) * mVal = (s + 1) * mVal - vVal := hok_all.2.2.1
            have h4 : (s + 1) * mVal - vVal ≤ s := by omega
            simp only [h1, h2, h3, h4, ite_true, boolAnd, true_and]
            rw [countTrue_padFalse_allTrue (true :: s_u) _ (fun b hb => huP_allTrue b (List.mem_of_mem_drop hb)) (by rw [List.length_drop, hP_len, List.length_cons, hs_len]; omega), List.length_drop, hP_len]
          · dsimp only
            rw [if_neg hok_all]
            simp only [unpackFst_packPair, hP_ok, hM_ok, unaryLe_eq, unaryEq_eq,
              List.length_drop, List.length_replicate, hqb_len, hP_len, hM_len, hs_len]
            by_cases h1 : (s + 1) * mVal ≤ uVal
            · by_cases h2 : vVal ≤ (s + 1) * mVal
              · by_cases h3 : uVal - (s + 1) * mVal = (s + 1) * mVal - vVal
                · have h4 : ¬((s + 1) * mVal - vVal ≤ s) := fun h => hok_all ⟨h1, h2, h3, by omega⟩
                  simp [h1, h2, h3, h4, boolAnd]
                · simp [h1, h2, h3, boolAnd]
              · simp [h1, h2, boolAnd]
            · simp [h1, boolAnd]
    -- Also for non-canonical indices (rIdx > cIdx), coordCheck has unpackFst = [true]
    have hcoord_noncanon : ∀ e_u : List Bool, ¬(e_u.length / (k + n) ≤ e_u.length % (k + n)) →
        unpackFst (coordCheck e_u) = [true] := by
      intro e_u hgt
      have hrLen : (unaryDiv e_u v_u).length = e_u.length / (k + n) := by rw [unaryDiv_length, hv]
      have hcLen : (e_u.drop ((unaryDiv e_u v_u).length * v_u.length)).length = e_u.length % (k + n) := by
        rw [List.length_drop, hrLen, hv]
        have := Nat.div_add_mod e_u.length (k + n)
        rw [Nat.mul_comm] at this; omega
      dsimp only [coordCheck]
      rw [unaryLe_eq, hcLen, hrLen, if_neg hgt, iteBits_false, unpackFst_packPair]
    -- Relate firstIdxAux to recoverCoordinates
    let p_fail : ℕ → Bool := fun idx =>
      if h1 : idx < (k + n) * (k + n) then
        if h2 : idx / (k + n) ≤ idx % (k + n) then
          match (edgeLabelIndex_of_div_le_mod idx h1 h2).choose |> recoverCoordinate (fun z => profileWeightQuery G P z y (2 ^ c)) s w mVal with
          | none => true
          | some _ => false
        else false
      else false
    have hfail_sp := firstIdxAux_spec (fun e_u => boolNot (unpackFst (coordCheck e_u))) p_fail v2_u (fun e_u he_u => by
      have hlt : e_u.length < (k + n) * (k + n) := by simp [v2_u, hv] at he_u; exact he_u
      dsimp only [p_fail]
      rw [dif_pos hlt]
      by_cases hle : e_u.length / (k + n) ≤ e_u.length % (k + n)
      · rw [dif_pos hle]
        have hch := (edgeLabelIndex_of_div_le_mod e_u.length hlt hle).choose_spec
        have hcs := hcoord_spec (edgeLabelIndex_of_div_le_mod e_u.length hlt hle).choose e_u hch.symm
        cases hr_opt : recoverCoordinate (fun z => profileWeightQuery G P z y (2 ^ c)) s w mVal
            (edgeLabelIndex_of_div_le_mod e_u.length hlt hle).choose with
        | none => rw [hr_opt] at hcs; rw [hcs]; rfl
        | some z => rw [hr_opt] at hcs; rw [hcs.1]; rfl
      · rw [dif_neg hle, hcoord_noncanon e_u hle]; rfl)
    change match recoverCoordinates (fun z => profileWeightQuery G P z y (2 ^ c)) s w mVal (certificateLabels k n) with
      | none => _ | some _ => _
    cases hrc : recoverCoordinates (fun z => profileWeightQuery G P z y (2 ^ c)) s w mVal (certificateLabels k n) with
    | none =>
      rcases (recoverCoordinates_none_iff _ _ _ _ _).mp hrc with ⟨e0, _, hnone_e0⟩
      cases hf : (List.finRange v2_u.length).find? (fun i => p_fail i.val) with
      | none =>
        exfalso
        have h0_lt : (edgeLabelIndex k n e0).val < v2_u.length := by simp [v2_u, hv, (edgeLabelIndex k n e0).isLt]
        have hfalse := List.find?_eq_none.mp hf ⟨(edgeLabelIndex k n e0).val, h0_lt⟩ (List.mem_finRange _)
        have hlt_kn : (edgeLabelIndex k n e0).val < (k + n) * (k + n) := (edgeLabelIndex k n e0).isLt
        have hle_dm : (edgeLabelIndex k n e0).val / (k + n) ≤ (edgeLabelIndex k n e0).val % (k + n) :=
          edgeLabelIndex_div_mod e0
        have hch_eq : (edgeLabelIndex_of_div_le_mod (edgeLabelIndex k n e0).val hlt_kn hle_dm).choose = e0 :=
          edgeLabelIndex_injective (Fin.ext (edgeLabelIndex_of_div_le_mod _ hlt_kn hle_dm).choose_spec)
        simp only [p_fail, dif_pos hlt_kn, dif_pos hle_dm, hch_eq, hnone_e0] at hfalse
        exact hfalse trivial
      | some idx0 =>
        rw [hf] at hfail_sp
        dsimp only [coordCheck, v_u, v2_u, s_u, wWidth_u, baseWMat] at hqb_ok hfail_sp
        rw [unpackFst_packPair, hqb_ok, hfail_sp.1]
        simp only [boolNot, boolAnd]
    | some f =>
      have hnone : (List.finRange v2_u.length).find? (fun i => p_fail i.val) = none := by
        rw [List.find?_eq_none]
        intro i _
        have hlt_kn : i.val < (k + n) * (k + n) := by have := i.isLt; simp [v2_u, hv] at this; exact this
        dsimp only [p_fail]
        rw [dif_pos hlt_kn]
        by_cases hle : i.val / (k + n) ≤ i.val % (k + n)
        · rw [dif_pos hle]
          let e0 := (edgeLabelIndex_of_div_le_mod i.val hlt_kn hle).choose
          have hsome := recoverCoordinates_some_apply _ _ _ _ _ f hrc e0 (mem_certificateLabels e0)
          rw [hsome]; simp
        · rw [dif_neg hle]; decide
      rw [hnone] at hfail_sp
      dsimp only [coordCheck, v_u, v2_u, s_u, wWidth_u, baseWMat] at hqb_ok hfail_sp
      simp only [unpackFst_packPair, unpackSnd_packPair]
      rw [hqb_ok, hfail_sp]
      refine ⟨rfl, hv, ?_⟩
      intro e e_u he_u
      have hsome := recoverCoordinates_some_apply _ _ _ _ _ f hrc e (mem_certificateLabels e)
      have hcs := hcoord_spec e e_u he_u
      rw [hsome] at hcs
      -- sliceAt (true :: s_u) (concatRows (fun e_u => unpackSnd (coordCheck e_u)) v2_u) e_u = unpackSnd (coordCheck e_u)
      have hlen_snd : ∀ u : List Bool, (unpackSnd (coordCheck u)).length = (true :: s_u).length := by
        intro u; dsimp only [coordCheck]
        rw [unaryLe_eq]; split_ifs
        · rw [iteBits_true, unpackSnd_packPair, padFalse_length]
        · rw [iteBits_false, unpackSnd_packPair, padFalse_length]
      have hcongr_snd : ∀ u v : List Bool, u.length = v.length → unpackSnd (coordCheck u) = unpackSnd (coordCheck v) := by
        intro u v huv; dsimp only [coordCheck]
        have hdiv_len : (unaryDiv u v_u).length = (unaryDiv v v_u).length := by
          rw [unaryDiv_length, unaryDiv_length, huv]
        have hdrop : (u.drop ((unaryDiv u v_u).length * v_u.length)).length =
            (v.drop ((unaryDiv v v_u).length * v_u.length)).length := by
          simp [List.length_drop, hdiv_len, huv]
        have hp_eq : buildPerturbedWeightMat v_u s_u wWidth_u baseWMat u [true] =
            buildPerturbedWeightMat v_u s_u wWidth_u baseWMat v [true] := by
          unfold buildPerturbedWeightMat
          apply congrArg (fun f => concatRows f _)
          funext x_u; simp [unaryEq_eq, huv]
        have hm_eq : buildPerturbedWeightMat v_u s_u wWidth_u baseWMat u [] =
            buildPerturbedWeightMat v_u s_u wWidth_u baseWMat v [] := by
          unfold buildPerturbedWeightMat
          apply congrArg (fun f => concatRows f _)
          funext x_u; simp [unaryEq_eq, huv]
        simp only [unaryLe_eq]; rw [hdrop, hdiv_len]; simp only [hp_eq, hm_eq]
      have hslice : sliceAt (true :: s_u) (concatRows (fun x_u => unpackSnd (coordCheck x_u)) v2_u) e_u =
          unpackSnd (coordCheck e_u) :=
        sliceAt_concatRows (true :: s_u) (fun x_u => unpackSnd (coordCheck x_u)) v2_u e_u
          (fun u => hlen_snd u) (fun u v huv => hcongr_snd u v huv)
          (by simp [v2_u, hv, he_u, (edgeLabelIndex k n e).isLt])
      dsimp only [coordCheck, v_u, v2_u, s_u, wWidth_u, baseWMat] at hslice hcs
      rw [hslice]
      exact hcs.2

/-! ## 3. `firstRecoveredBits_spec` -/

theorem firstRecoveredBits_spec {k n a c L : ℕ} (G : EdgeListGraph k n) (P : CertificateProfile G)
    (k_u n_u r_u a_u c_u L_u wMax_u adj trialsTape rowA rowB colA colB : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size)
    (ha : a_u.length = a) (hc : c_u.length = c) (hL : L_u.length = L)
    (hwMax_len : 2 ^ a ≤ wMax_u.length) (hkn : 0 < k + n)
    (hk_true : ∀ b ∈ k_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (draws : Fin L → IsolationTrial k n a c)
    (htrials : ∀ (i : Fin L),
      let v2 := (k + n) * (k + n)
      let slice := sliceAt (List.replicate (v2 * (a + c)) true) trialsTape (List.replicate i.val true)
      (∀ idx : Fin (v2 * a), (slice.take (v2 * a))[idx.val]?.getD false = (draws i).1 idx) ∧
      (∀ idx : Fin (v2 * c), (slice.drop (v2 * a))[idx.val]?.getD false = (draws i).2 idx)) :
    let res := firstRecoveredBits k_u n_u r_u a_u c_u L_u wMax_u adj trialsTape rowA rowB colA colB
    match (firstRecovered (trialRecovery G P a c) L draws).bind (trialRecovery G P a c) with
    | none => unpackFst res = []
    | some f =>
      unpackFst res = [true] ∧
      ExpMatRep f (k_u ++ n_u) (true :: profileExponentBoundUnary k_u r_u) (unpackSnd res) := by
  intro res
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  set v2 := (k + n) * (k + n)
  set trialW := List.replicate ((k_u ++ n_u).length * (k_u ++ n_u).length * (a_u.length + c_u.length)) true
  set wLen := List.replicate ((k_u ++ n_u).length * (k_u ++ n_u).length * a_u.length) true
  have htw_eq : trialW = List.replicate (v2 * (a + c)) true := by simp [trialW, v2, hv, ha, hc]
  have hwl_eq : wLen.length = v2 * a := by simp [wLen, v2, hv, ha]
  -- Characterize firstRecovered via finRange.find?
  have hfr_eq : ∀ (m : ℕ) (ds : Fin m → IsolationTrial k n a c),
      firstRecovered (trialRecovery G P a c) m ds =
        ((List.finRange m).find? (fun i => (trialRecovery G P a c (ds i)).isSome)).map ds := by
    intro m ds
    induction m with
    | zero => simp [firstRecovered]
    | succ m ih =>
      unfold firstRecovered
      rw [ih (Fin.init ds)]
      have hfin : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.getElem_finRange]
          by_cases hlt : idx < m
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
            rfl
          · rw [List.getElem_append_right (by simp; omega)]
            have heq : idx = m := by simp at h1; omega
            subst heq; simp [Fin.last]
      rw [hfin, List.find?_append]
      have hmap_find : ((List.finRange m).map Fin.castSucc).find?
          (fun i => (trialRecovery G P a c (ds i)).isSome) =
          ((List.finRange m).find? (fun i => (trialRecovery G P a c (Fin.init ds i)).isSome)).map Fin.castSucc := by
        have hfm : ∀ (l : List (Fin m)),
            (l.map Fin.castSucc).find? (fun i => (trialRecovery G P a c (ds i)).isSome) =
            (l.find? (fun i => (trialRecovery G P a c (Fin.init ds i)).isSome)).map Fin.castSucc := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.map_cons, List.find?]
            change (match (trialRecovery G P a c (ds x.castSucc)).isSome with
              | true => some x.castSucc
              | false => (xs.map Fin.castSucc).find? (fun i => (trialRecovery G P a c (ds i)).isSome)) =
              (match (trialRecovery G P a c (ds x.castSucc)).isSome with
              | true => some x
              | false => xs.find? (fun i => (trialRecovery G P a c (Fin.init ds i)).isSome)).map Fin.castSucc
            cases (trialRecovery G P a c (ds x.castSucc)).isSome <;> simp [ihx]
        exact hfm (List.finRange m)
      rw [hmap_find]
      cases hc : (List.finRange m).find? (fun i => (trialRecovery G P a c (Fin.init ds i)).isSome) with
      | some i0 => simp [Fin.init]
      | none =>
        simp only [Option.map_none, Option.none_or, List.find?]
        cases hlast : trialRecovery G P a c (ds (Fin.last m)) with
        | none => simp
        | some f => simp
  -- Per-trial spec
  have htrial_spec : ∀ (i : Fin L) (i_u : List Bool), i_u.length = i.val →
      let slice := sliceAt trialW trialsTape i_u
      let r := recoverProfileBits k_u n_u r_u a_u c_u wMax_u adj (slice.take wLen.length) (slice.drop wLen.length) rowA rowB colA colB
      match trialRecovery G P a c (draws i) with
      | none => unpackFst r = []
      | some f => unpackFst r = [true] ∧ ExpMatRep f (k_u ++ n_u) (true :: profileExponentBoundUnary k_u r_u) (unpackSnd r) := by
    intro i i_u hi
    have hslice_eq : sliceAt trialW trialsTape i_u =
        sliceAt (List.replicate (v2 * (a + c)) true) trialsTape (List.replicate i.val true) := by
      unfold sliceAt; rw [htw_eq, hi]; simp
    dsimp only
    rw [hslice_eq, hwl_eq]
    exact recoverProfileBits_spec G P k_u n_u r_u a_u c_u wMax_u adj _ _ rowA rowB colA colB
      hk hn hr ha hc hwMax_len hkn hk_true hadj hprof (draws i).1 (htrials i).1 (draws i).2 (htrials i).2
  -- Align firstIdxAux with finRange.find?
  let p_ok : ℕ → Bool := fun idx =>
    if h : idx < L then (trialRecovery G P a c (draws ⟨idx, h⟩)).isSome else false
  have hfound_sp := firstIdxAux_spec
    (fun i_u =>
      let slice := sliceAt trialW trialsTape i_u
      unpackFst (recoverProfileBits k_u n_u r_u a_u c_u wMax_u adj (slice.take wLen.length) (slice.drop wLen.length) rowA rowB colA colB))
    p_ok L_u (fun i_u hi => by
      have hiL : i_u.length < L := by omega
      dsimp only [p_ok]; rw [dif_pos hiL]
      have hts := htrial_spec ⟨i_u.length, hiL⟩ i_u rfl
      cases hr_opt : trialRecovery G P a c (draws ⟨i_u.length, hiL⟩) with
      | none => rw [hr_opt] at hts; dsimp only at hts ⊢; rw [hts]; rfl
      | some f => rw [hr_opt] at hts; dsimp only at hts ⊢; rw [hts.1]; rfl)
  -- Convert L_u.length to L in hfound_sp
  have hfind_eq : ((List.finRange L_u.length).find? (fun i => p_ok i.val)).map (fun i => (⟨i.val, by omega⟩ : Fin L)) =
      (List.finRange L).find? (fun i => (trialRecovery G P a c (draws i)).isSome) := by
    subst hL
    have hcongr : (fun i : Fin L_u.length => p_ok i.val) = (fun i : Fin L_u.length => (trialRecovery G P a c (draws i)).isSome) := by
      funext i; simp [p_ok, i.isLt]
    rw [hcongr]
    cases (List.finRange L_u.length).find? (fun i => (trialRecovery G P a c (draws i)).isSome) <;> rfl
  rw [hfr_eq L draws]
  dsimp only [res, firstRecoveredBits]
  cases hf : (List.finRange L_u.length).find? (fun i => p_ok i.val) with
  | none =>
    rw [hf] at hfound_sp hfind_eq
    rw [← hfind_eq]
    simp only [Option.map_none, Option.bind_none]
    dsimp only [trialW, wLen] at hfound_sp
    rw [hfound_sp, iteBits_false, unpackFst_packPair]
  | some i0 =>
    rw [hf] at hfound_sp hfind_eq
    rw [← hfind_eq]
    simp only [Option.map_some, Option.bind_some]
    dsimp only [trialW, wLen] at hfound_sp
    rw [hfound_sp.1, iteBits_true]
    have hts := htrial_spec ⟨i0.val, by omega⟩ _ hfound_sp.2
    dsimp only [trialW, wLen] at hts
    exact hts

end WeightRecoveryAlignment
end MMN.RandomizedQuartic
