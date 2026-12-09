/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyEdmonds
import MMN.EdmondsMatching

/-! # Exact Bit-Level Alignment for Deterministic Edmonds' Blossom Algorithm

Proves that every `BitPoly` function in `MMN.BitPolyEdmonds` computes the exact
encoded output of the corresponding mathematical function in `MMN.Edmonds{Core,Paths,Matching}`:
- `edmondsHasPerfectMatchingBits_spec`
- `edmondsActiveMatchingBits_spec` (matching `Edmonds.edmondsOracle k n G active`)
-/

namespace MMN.RandomizedQuartic
namespace BitPolyEdmondsCorrect

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open MMN.Edmonds

/-! ## 1. Canonical Encodings -/

def encNat (x : ℕ) : List Bool := List.replicate x true

@[simp] theorem encNat_length (x : ℕ) : (encNat x).length = x := List.length_replicate

@[simp] theorem encNat_zero : encNat 0 = [] := rfl

theorem encNat_succ (x : ℕ) : encNat (x + 1) = true :: encNat x := List.replicate_succ

def encMask (m : ℕ) (p : Fin m → Bool) : List Bool :=
  buildRow (fun i_u => if h : i_u.length < m then p ⟨i_u.length, h⟩ else false) (encNat m)

def encTable (m : ℕ) (f : Fin m → Fin m) : List Bool :=
  concatRows (fun i_u =>
    padFalse (encNat m) (if h : i_u.length < m then encNat (f ⟨i_u.length, h⟩).val else [])) (encNat m)

def encAdj (m : ℕ) (adj : Fin m → Fin m → Bool) : List Bool :=
  concatRows (fun i_u =>
    buildRow (fun j_u =>
      if hi : i_u.length < m then
        if hj : j_u.length < m then adj ⟨i_u.length, hi⟩ ⟨j_u.length, hj⟩ else false
      else false) (encNat m)) (encNat m)

def encCycElems (m : ℕ) (cyc : List (Fin m)) : List Bool :=
  cyc.flatMap (fun x => padFalse (encNat m) (encNat x.val))

def encCyc (m : ℕ) (cyc : List (Fin m)) : List Bool :=
  packPair (encNat cyc.length) (encCycElems m cyc)

def encBlossomRec (m : ℕ) (r : BlossomRec m) : List Bool :=
  packPair (encNat r.base.val) (packPair (encCyc m r.cyc) (encAdj m r.preAdj))

def encBlossoms (m : ℕ) : List (BlossomRec m) → List Bool
  | [] => []
  | r :: rest => packPair (encBlossomRec m r) (encBlossoms m rest)

def encSearchStatus (m : ℕ) : SearchStatus m → List Bool
  | .running => []
  | .augment u v => packPair [true] (packPair (encNat u.val) (encNat v.val))
  | .stuck => [false]

def encBlossomState (m : ℕ) (st : BlossomState m) : List Bool :=
  packBlossomSt
    (encSearchStatus m st.status)
    (encMask m st.act)
    (encAdj m st.cadj)
    (encTable m st.cmate)
    (encMask m st.inS)
    (encMask m st.inT)
    (encTable m st.parent)
    (encTable m st.root)
    (encBlossoms m st.blossoms)

/-! ## 2. Basic Primitive Lookup & Builder Lemmas -/

theorem nthBit_replicate_true (n i : ℕ) :
    nthBit (encNat n) (encNat i) = if i < n then [true] else [] := by
  rw [nthBit_eq, encNat_length]
  by_cases h : i < n
  · rw [if_pos h, List.getElem?_eq_getElem (by simpa using h)]
    simp [encNat]
  · rw [if_neg h, List.getElem?_eq_none (by simp; omega)]
    rfl

theorem buildRowAux_getElem? (pred : List Bool → Bool) (cl : List Bool) (j : ℕ) (hj : j < cl.length) :
    (buildRowAux pred cl)[j]? = some (pred (cl.drop (j + 1))) := by
  induction cl generalizing j with
  | nil => simp at hj
  | cons b cs ih =>
    cases j with
    | zero => simp [buildRowAux]
    | succ j' =>
      simp only [List.length_cons] at hj
      simp only [buildRowAux, List.getElem?_cons_succ, List.drop_succ_cons]
      exact ih j' (by omega)

theorem buildRow_getElem (pred : List Bool → Bool) (m : ℕ) (j : ℕ) (hj : j < m) :
    (buildRow pred (encNat m))[j]'(by rw [buildRow_length, encNat_length]; exact hj) =
      pred (encNat j) := by
  unfold buildRow
  rw [List.getElem_reverse]
  have hlen : (buildRowAux pred (encNat m)).length = m := by
    rw [buildRowAux_length, encNat_length]
  have hj' : m - 1 - j < m := by omega
  have h1 := buildRowAux_getElem? pred (encNat m) (m - 1 - j) (by rw [encNat_length]; exact hj')
  have h2 : (buildRowAux pred (encNat m))[m - 1 - j]? =
      some ((buildRowAux pred (encNat m))[m - 1 - j]'(by rw [hlen]; exact hj')) :=
    List.getElem?_eq_getElem (by rw [hlen]; exact hj')
  have h3 : (buildRowAux pred (encNat m))[m - 1 - j]'(by rw [hlen]; exact hj') =
      pred ((encNat m).drop (m - 1 - j + 1)) := by
    rw [h2] at h1; exact Option.some.inj h1
  have hdrop : (encNat m).drop (m - 1 - j + 1) = encNat j := by
    unfold encNat; rw [List.drop_replicate]; congr 1; omega
  have hidx : (buildRowAux pred (encNat m)).length - 1 - j = m - 1 - j := by rw [hlen]
  simp only [hidx]
  rw [h3, hdrop]

theorem buildRow_congr {f g : List Bool → Bool} {m : ℕ}
    (h : ∀ j < m, f (encNat j) = g (encNat j)) :
    buildRow f (encNat m) = buildRow g (encNat m) := by
  apply List.ext_getElem (by simp [buildRow_length])
  intro j hj1 hj2
  have hj : j < m := by simpa [buildRow_length] using hj1
  rw [buildRow_getElem f m j hj, buildRow_getElem g m j hj, h j hj]

theorem padFalse_encNat (m x : ℕ) (hx : x ≤ m) :
    padFalse (encNat m) (encNat x) = List.replicate x true ++ List.replicate (m - x) false := by
  unfold padFalse
  apply List.ext_getElem (by simp [buildRow_length]; omega)
  intro j hj1 hj2
  have hj : j < m := by simpa [buildRow_length] using hj1
  rw [buildRow_getElem _ m j hj, nthBit_replicate_true]
  by_cases h : j < x
  · rw [if_pos h, List.getElem_append_left (by simp; omega)]; simp
  · rw [if_neg h, List.getElem_append_right (by simp; omega)]; simp

theorem padFalse_eq_self {m : ℕ} {bs : List Bool} (hlen : bs.length = m) :
    padFalse (encNat m) bs = bs := by
  unfold padFalse
  apply List.ext_getElem (by simp [buildRow_length, hlen])
  intro j hj1 hj2
  have hj : j < m := by simpa [buildRow_length] using hj1
  rw [buildRow_getElem _ m j hj, nthBit_eq, encNat_length, List.getElem?_eq_getElem (by omega), Option.getD_some]
  cases bs[j] <;> rfl

theorem padFalse_eq_self_sq {m : ℕ} {bs : List Bool} (hlen : bs.length = m * m) :
    padFalse (concatRows (fun _ => encNat m) (encNat m)) bs = bs := by
  have hlen_c : (concatRows (fun _ => encNat m) (encNat m)).length = m * m := by
    rw [concatRows_length_const _ _ m (fun _ => encNat_length m), encNat_length]
  have h1 : ∀ n_u : List Bool, n_u.length = m * m → padFalse n_u bs = bs := by
    intro n_u hn
    have hn_eq : padFalse n_u bs = padFalse (encNat (m * m)) bs := by
      unfold padFalse buildRow
      have : ∀ (xs ys : List Bool), xs.length = ys.length →
          buildRowAux (fun i_u => match nthBit bs i_u with | true :: _ => true | _ => false) xs =
          buildRowAux (fun i_u => match nthBit bs i_u with | true :: _ => true | _ => false) ys := by
        intro xs ys hxy
        induction xs generalizing ys with
        | nil => cases ys with | nil => rfl | cons _ _ => simp at hxy
        | cons _ xt ih =>
          cases ys with
          | nil => simp at hxy
          | cons _ yt =>
            simp only [List.length_cons] at hxy
            have hlt : xt.length = yt.length := by omega
            simp only [buildRowAux, ih yt hlt]
            congr 1; simp only [nthBit_eq, hlt]
      exact congrArg List.reverse (this n_u (encNat (m * m)) (by simpa using hn))
    rw [hn_eq, padFalse_eq_self hlen]
  exact h1 _ hlen_c

theorem nthBit_encMask {m : ℕ} (p : Fin m → Bool) (x : Fin m) :
    nthBit (encMask m p) (encNat x.val) = if p x then [true] else [] := by
  rw [nthBit_eq, encNat_length,
    List.getElem?_eq_getElem (by unfold encMask; rw [buildRow_length, encNat_length]; exact x.isLt),
    Option.getD_some]
  unfold encMask
  rw [buildRow_getElem _ m x.val x.isLt]
  simp only [encNat_length, x.isLt, dite_true]

theorem concatRows_eq_flatMap (f : List Bool → List Bool) (m : ℕ) :
    concatRows f (encNat m) = (List.range m).flatMap (fun i => f (encNat i)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [encNat_succ, concatRows, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem concatRows_congr {f g : List Bool → List Bool} {m : ℕ}
    (h : ∀ j < m, f (encNat j) = g (encNat j)) :
    concatRows f (encNat m) = concatRows g (encNat m) := by
  rw [concatRows_eq_flatMap, concatRows_eq_flatMap]
  have : ∀ (l : List ℕ), (∀ i ∈ l, f (encNat i) = g (encNat i)) →
      l.flatMap (fun i => f (encNat i)) = l.flatMap (fun i => g (encNat i)) := by
    intro l hl; induction l with
    | nil => rfl
    | cons a as ih => simp [hl a (by simp), ih (fun b hb => hl b (by simp [hb]))]
  exact this (List.range m) (fun i hi => h i (List.mem_range.mp hi))

theorem sliceAt_flatMap_const {α : Type*} (w : ℕ) (f : α → List Bool) (xs : List α)
    (hf : ∀ a ∈ xs, (f a).length = w) (i : ℕ) (hi : i < xs.length) :
    BitPolyArith.sliceAt (encNat w) (xs.flatMap f) (encNat i) = f xs[i] := by
  unfold BitPolyArith.sliceAt
  rw [encNat_length, encNat_length]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha : (f a).length = w := hf a (by simp)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), show w = (f a).length from ha.symm, List.take_length]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.length_cons] at hi ⊢
      rw [show (i' + 1) * w = w + i' * w by ring, ← List.drop_drop,
          List.drop_append_of_le_length (by omega)]
      have hdrop_eq : (f a).drop w = [] := by rw [← ha, List.drop_length]
      rw [hdrop_eq, List.nil_append]
      exact ih (fun b hb => hf b (by simp [hb])) i' (by omega)

theorem countTrue_padFalse_encNat (m x : ℕ) (hx : x ≤ m) :
    countTrue (padFalse (encNat m) (encNat x)) = encNat x := by
  rw [padFalse_encNat m x hx]
  have h1 : ∀ a b : List Bool, countTrue (a ++ b) = countTrue a ++ countTrue b := by
    intro a b; induction a with
    | nil => rfl
    | cons c cs ih => cases c <;> simp [countTrue, ih]
  have h2 : ∀ k, countTrue (List.replicate k true) = encNat k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, countTrue, ih, encNat_succ]
  have h3 : ∀ k, countTrue (List.replicate k false) = [] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, countTrue, ih]
  rw [h1, h2, h3, List.append_nil]

theorem readPaddedIdx_encTable {m : ℕ} (f : Fin m → Fin m) (x : Fin m) :
    readPaddedIdx (encNat m) (encTable m f) (encNat x.val) = encNat (f x).val := by
  unfold readPaddedIdx encTable
  rw [concatRows_eq_flatMap, sliceAt_flatMap_const m _ (List.range m)
    (fun _ _ => by rw [padFalse_length, encNat_length]) x.val (by simp [x.isLt])]
  simp only [List.getElem_range, encNat_length, x.isLt, dite_true]
  exact countTrue_padFalse_encNat m (f x).val (Nat.le_of_lt (f x).isLt)

theorem readPaddedIdx_encCycElems {m : ℕ} (cyc : List (Fin m)) (i : ℕ) (hi : i < cyc.length) :
    readPaddedIdx (encNat m) (encCycElems m cyc) (encNat i) = encNat cyc[i].val := by
  unfold readPaddedIdx encCycElems
  rw [sliceAt_flatMap_const m _ cyc (fun _ _ => by rw [padFalse_length, encNat_length]) i hi]
  exact countTrue_padFalse_encNat m cyc[i].val (Nat.le_of_lt cyc[i].isLt)

theorem adjGetBits_encAdj {m : ℕ} (adj : Fin m → Fin m → Bool) (u v : Fin m) :
    adjGetBits (encNat m) (encAdj m adj) (encNat u.val) (encNat v.val) =
      if adj u v then [true] else [] := by
  unfold adjGetBits encAdj
  rw [nthBit_eq, concatRows_eq_flatMap]
  simp only [List.length_append, List.length_replicate, encNat_length]
  set rowFn : ℕ → List Bool := fun i => buildRow (fun j_u =>
    if hi : i < m then
      if hj : j_u.length < m then adj ⟨i, hi⟩ ⟨j_u.length, hj⟩ else false
    else false) (encNat m)
  have hslice := sliceAt_flatMap_const m rowFn (List.range m) (fun _ _ => by rw [buildRow_length, encNat_length]) u.val (by simp [u.isLt])
  have hget : ((List.range m).flatMap rowFn)[u.val * m + v.val]? =
      (BitPolyArith.sliceAt (encNat m) ((List.range m).flatMap rowFn) (encNat u.val))[v.val]? := by
    unfold BitPolyArith.sliceAt
    rw [encNat_length, encNat_length, List.getElem?_take_of_lt v.isLt, List.getElem?_drop]
  rw [hget, hslice]
  simp only [List.getElem_range, rowFn]
  rw [List.getElem?_eq_getElem (by rw [buildRow_length, encNat_length]; exact v.isLt),
      Option.getD_some, buildRow_getElem _ m v.val v.isLt]
  simp only [encNat_length, u.isLt, v.isLt, dite_true]

theorem unaryEq_encNat (a b : ℕ) :
    unaryEq (encNat a) (encNat b) = if a = b then [true] else [] := by
  simp [unaryEq_eq]

theorem unaryLt_encNat (a b : ℕ) :
    unaryLt (encNat a) (encNat b) = if a < b then [true] else [] := by
  simp [unaryLt_eq]

theorem unarySub_encNat (a b : ℕ) :
    unarySub (encNat a) (encNat b) = encNat (a - b) := by
  rw [unarySub_eq_drop, encNat_length]; unfold encNat; rw [List.drop_replicate]

theorem unaryModSmall_encNat (a L : ℕ) (hL : 0 < L) (ha : a < 2 * L) :
    unaryModSmall (encNat a) (encNat L) = encNat (a % L) := by
  unfold unaryModSmall
  rw [unaryLt_encNat]
  by_cases h : a < L
  · simp only [if_pos h, iteBits, Nat.mod_eq_of_lt h]
  · simp only [if_neg h, iteBits, unarySub_encNat]
    congr 1
    have hsplit : a = L + (a - L) := by omega
    conv_rhs => rw [hsplit, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem maskWithBit_encMask {m : ℕ} (p : Fin m → Bool) (v : Fin m) :
    maskWithBit (encNat m) (encMask m p) (encNat v.val) =
      encMask m (fun x => if x = v then true else p x) := by
  unfold maskWithBit
  conv_rhs => unfold encMask
  apply buildRow_congr
  intro j hj
  simp only [encNat_length, hj, dite_true]
  rw [unaryEq_encNat, nthBit_encMask p ⟨j, hj⟩]
  by_cases h : j = v.val
  · have hv : (⟨j, hj⟩ : Fin m) = v := Fin.ext h
    rw [if_pos h, if_pos hv]; cases p ⟨j, hj⟩ <;> rfl
  · have hv : (⟨j, hj⟩ : Fin m) ≠ v := fun heq => h (congrArg Fin.val heq)
    rw [if_neg h, if_neg hv]
    cases p ⟨j, hj⟩ <;> rfl

theorem firstIdxAux_encNat (pred : List Bool → List Bool) (p : ℕ → Bool) (n : ℕ)
    (hp : ∀ i < n, (pred (encNat i)).head? = some true ↔ p i = true) :
    firstIdxAux pred (encNat n) =
      match (List.range n).find? p with
      | some i => packPair [true] (encNat i)
      | none => packPair [] [] := by
  induction n with
  | zero => simp [firstIdxAux]
  | succ k ih =>
    rw [encNat_succ, firstIdxAux, List.range_succ, List.find?_append]
    have ihk := ih (fun i hi => hp i (by omega))
    rw [ihk]
    cases hfind : (List.range k).find? p with
    | some i =>
      simp [iteBits]
    | none =>
      simp only [unpackFst_packPair, iteBits, Option.none_or, List.find?_singleton]
      have hpk := hp k (by omega)
      cases hpk_val : p k with
      | true =>
        have hhead : (pred (encNat k)).head? = some true := hpk.mpr hpk_val
        cases hpred : pred (encNat k) with
        | nil => rw [hpred] at hhead; simp at hhead
        | cons b bs =>
          rw [hpred] at hhead; simp at hhead; subst hhead
          simp [hpk_val, iteBits, Option.none_or]; rfl
      | false =>
        have hhead : (pred (encNat k)).head? ≠ some true := fun h => by
          have := hpk.mp h; rw [hpk_val] at this; exact Bool.noConfusion this
        cases hpred : pred (encNat k) with
        | nil => simp [hpk_val, iteBits]
        | cons b bs =>
          cases b
          · simp [hpk_val, iteBits]
          · rw [hpred] at hhead; exact absurd rfl hhead

theorem range_find?_eq_none_iff (n : ℕ) (p : ℕ → Bool) :
    (List.range n).find? p = none ↔ ∀ i < n, p i = false := by
  simp [List.find?_eq_none]

theorem range_find?_eq_some_iff (n : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (List.range n).find? p = some i ↔ i < n ∧ p i = true ∧ ∀ j < i, p j = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, k, hk, hki, hprev⟩
    simp only [List.length_range, List.getElem_range] at hk hki
    subst hki
    exact ⟨hk, hp, fun j hj => by simpa using hprev j hj⟩
  · rintro ⟨hi, hp, hprev⟩
    exact ⟨hp, i, by simpa using hi, by simp, fun j hj => by simpa using hprev j hj⟩

theorem range_find?_eq_finRange_find? {m : ℕ} (p : Fin m → Bool) :
    (List.range m).find? (fun i => if hi : i < m then p ⟨i, hi⟩ else false) =
      ((List.finRange m).find? p).map Fin.val := by
  have hrm : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hrm, List.find?_map]
  congr 1
  have hpred : (fun x : Fin m => if hi : x.val < m then p ⟨x.val, hi⟩ else false) = p :=
    funext fun x => by simp [x.isLt]
  exact congrArg (fun q => (List.finRange m).find? q) hpred

/-! ## 3. Cycle Membership, Path-to-Root, Augmentation, Blossom Cycle -/

theorem idxOfCycBits_enc {m : ℕ} (cyc : List (Fin m)) (x : Fin m) :
    idxOfCycBits (encNat m) (encNat cyc.length) (encCycElems m cyc) (encNat x.val) =
      match cyc.idxOf? x with
      | some i => packPair [true] (encNat i)
      | none => packPair [] [] := by
  unfold idxOfCycBits
  rw [firstIdxAux_encNat _ (fun i => if h : i < cyc.length then cyc[i] == x else false) cyc.length]
  · cases hfind : (List.range cyc.length).find? (fun i => if h : i < cyc.length then cyc[i] == x else false) with
    | none =>
      have hall := (range_find?_eq_none_iff _ _).mp hfind
      have hnotmem : x ∉ cyc := by
        intro hmem
        rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
        have := hall i hi
        simp [hi, heq] at this
      have : cyc.idxOf? x = none := List.idxOf?_eq_none_iff.mpr hnotmem
      rw [this]
    | some i =>
      rcases (range_find?_eq_some_iff _ _ _).mp hfind with ⟨hi, hpi, hlt⟩
      simp only [hi, dite_true, beq_iff_eq] at hpi
      have hidx : cyc.idxOf? x = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hi, hpi, fun j hj => ?_⟩
        have := hlt j hj
        simp only [show j < cyc.length by omega, dite_true, beq_eq_false_iff_ne] at this
        exact this
      rw [hidx]
  · intro i hi
    rw [readPaddedIdx_encCycElems cyc i hi, unaryEq_encNat]
    simp only [hi, dite_true, beq_iff_eq]
    by_cases h : cyc[i].val = x.val
    · rw [if_pos h]; simp [show cyc[i] = x from Fin.ext h]
    · rw [if_neg h]; simp [show cyc[i] ≠ x from fun heq => h (congrArg Fin.val heq)]

theorem memCycBits_enc {m : ℕ} (cyc : List (Fin m)) (x : Fin m) :
    memCycBits (encNat m) (encNat cyc.length) (encCycElems m cyc) (encNat x.val) =
      if x ∈ cyc then [true] else [] := by
  change unpackFst (idxOfCycBits (encNat m) (encNat cyc.length) (encCycElems m cyc) (encNat x.val)) = _
  rw [idxOfCycBits_enc]
  cases h : cyc.idxOf? x with
  | none =>
    have hnm : x ∉ cyc := List.idxOf?_eq_none_iff.mp h
    simp [hnm]
  | some i =>
    have hm : x ∈ cyc := by
      rcases List.idxOf?_eq_some_iff.mp h with ⟨hi, heq, _⟩
      rw [← heq]; exact List.getElem_mem hi
    simp [hm]

theorem pathToRootBits_enc {m : ℕ} (parent : Fin m → Fin m) (x : Fin m) :
    pathToRootBits (encNat m) (encTable m parent) (encNat x.val) =
      encCyc m (pathToRoot parent (6 * m) x) := by
  have hmain : ∀ (fuel : ℕ) (x : Fin m) (acc : List (Fin m)),
      (let fin := iterBits pathToRootStep (encNat fuel) (packPair (encNat m) (encTable m parent))
         (packPair [] (packPair (encNat x.val) (packPair (encNat (acc.length + 1)) (encCycElems m (acc ++ [x])))))
       unpackSnd (unpackSnd fin) = encCyc m (acc ++ pathToRoot parent fuel x)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro x acc
      simp only [encNat_zero, iterBits_nil, unpackSnd_packPair, pathToRoot, encCyc, List.length_append, List.length_singleton]
    | succ k ih =>
      intro x acc
      -- The recursive iterator applies `step` before the remaining `k` iterations.
      have hiter_shift : ∀ (step : List Bool → List Bool → List Bool) (n : ℕ) (env init : List Bool),
          iterBits step (encNat (n + 1)) env init = iterBits step (encNat n) env (step env init) := by
        intro step n env init
        induction n with
        | zero => simp [encNat_succ, encNat_zero, iterBits_cons, iterBits_nil]
        | succ j ihj =>
          rw [encNat_succ, iterBits_cons, ihj]; rfl
      rw [hiter_shift]
      unfold pathToRootStep
      simp only [unpackFst_packPair, unpackSnd_packPair, readPaddedIdx_encTable, unaryEq_encNat]
      by_cases hfix : parent x = x
      · have hval : (parent x).val = x.val := congrArg Fin.val hfix
        simp only [if_pos hval, iteBits]
        have hstuck : ∀ n st, unpackFst st = [true] →
            iterBits pathToRootStep (encNat n) (packPair (encNat m) (encTable m parent)) st = st := by
          intro n st hst
          induction n with
          | zero => simp [iterBits_nil]
          | succ j ihj =>
            rw [encNat_succ, iterBits_cons, ihj]
            unfold pathToRootStep; rw [hst]; rfl
        have hs := hstuck k (packPair [true] (packPair (encNat x.val) (packPair (encNat (acc.length + 1)) (encCycElems m (acc ++ [x]))))) (unpackFst_packPair _ _)
        change unpackSnd (unpackSnd (iterBits pathToRootStep (encNat k) (packPair (encNat m) (encTable m parent)) _)) = _
        rw [hs]
        simp only [unpackSnd_packPair, pathToRoot, if_pos hfix, encCyc, List.length_append, List.length_singleton]
      · have hval : (parent x).val ≠ x.val := fun h => hfix (Fin.ext h)
        simp only [if_neg hval, iteBits]
        have heq1 : true :: encNat (acc.length + 1) = encNat ((acc ++ [x]).length + 1) := by
          rw [← encNat_succ, List.length_append, List.length_singleton]
        have heq2 : encCycElems m (acc ++ [x]) ++ padFalse (encNat m) (encNat (parent x).val) =
            encCycElems m ((acc ++ [x]) ++ [parent x]) := by
          unfold encCycElems; simp [List.flatMap_append]
        change unpackSnd (unpackSnd (iterBits pathToRootStep (encNat k) (packPair (encNat m) (encTable m parent)) _)) = _
        rw [heq1, heq2]
        exact (ih (parent x) (acc ++ [x])).trans (by simp only [pathToRoot, if_neg hfix, List.append_assoc, List.singleton_append])
  unfold pathToRootBits
  have hclock : encNat m ++ encNat m ++ encNat m ++ encNat m ++ encNat m ++ encNat m = encNat (6 * m) := by
    unfold encNat; simp only [← List.replicate_add]; congr 1; omega
  rw [hclock]
  simpa [encCycElems, encNat] using hmain (6 * m) x []

private theorem iterBits_shift (step : List Bool → List Bool → List Bool) (n : ℕ) (env init : List Bool) :
    iterBits step (encNat (n + 1)) env init = iterBits step (encNat n) env (step env init) := by
  induction n with
  | zero => simp [encNat_succ, encNat_zero, iterBits_cons, iterBits_nil]
  | succ j ihj =>
    rw [encNat_succ, iterBits_cons, ihj]; rfl

theorem iterBits_eq_iterate (step : List Bool → List Bool → List Bool) (n : ℕ) (env init : List Bool) :
    iterBits step (encNat n) env init = (step env)^[n] init := by
  induction n generalizing init with
  | zero => simp [iterBits_nil]
  | succ k ih =>
    rw [iterBits_shift, ih, Function.iterate_succ_apply]

theorem oddPairsLookupBits_enc {m : ℕ} {p : List (Fin m)} (hnodup : p.Nodup) (hoddLen : p.length % 2 = 1) (x : Fin m) :
    oddPairsLookupBits (encNat m) (encNat p.length) (encCycElems m p) (encNat x.val) =
      match (oddPairs p).find? (fun pr => pr.1 == x || pr.2 == x) with
      | some pr => packPair [true] (encNat (if pr.1 = x then pr.2 else pr.1).val)
      | none => packPair [] [] := by
  -- Helper: characterize `oddPairs p` elements by index in `p` when `p.Nodup`.
  have hodd_mem : ∀ (l : List (Fin m)), l.Nodup → ∀ (a b : Fin m),
      (a, b) ∈ oddPairs l ↔ ∃ i, i % 2 = 1 ∧ ∃ (hlt : i + 1 < l.length), l[i]'(by omega) = a ∧ l[i + 1]'hlt = b := by
    intro l
    induction l using oddPairs.induct with
    | case1 _ b c rest ih =>
      intro hnd a' b'
      have hnd_rest : (c :: rest).Nodup := by
        rw [List.nodup_cons] at hnd; rw [List.nodup_cons] at hnd; exact hnd.2.2
      simp only [oddPairs, List.mem_cons, Prod.mk.injEq, ih hnd_rest]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨i, hodd, hlt, h1, h2⟩)
        · exact ⟨1, by omega, by simp, rfl, rfl⟩
        · exact ⟨i + 2, by omega, by simp at hlt ⊢; omega, h1, h2⟩
      · rintro ⟨i, hodd, hlt, h1, h2⟩
        cases i with
        | zero => omega
        | succ i' =>
          cases i' with
          | zero => left; exact ⟨h1.symm, h2.symm⟩
          | succ i'' => right; exact ⟨i'', by omega, by simp at hlt ⊢; omega, h1, h2⟩
    | case2 l hnot =>
      intro _ a' b'
      have hlen : l.length ≤ 2 := by
        match l with
        | [] => simp
        | [_] => simp
        | [_, _] => simp
        | _ :: _ :: _ :: _ => exact absurd rfl (hnot _ _ _ _)
      have hemp : oddPairs l = [] := by
        match l with
        | [] => rfl
        | [_] => rfl
        | [_, _] => rfl
        | _ :: _ :: _ :: _ => exact absurd rfl (hnot _ _ _ _)
      rw [hemp]; simp only [List.not_mem_nil, false_iff]
      rintro ⟨i, hodd, hlt, _⟩; omega
  unfold oddPairsLookupBits
  rw [idxOfCycBits_enc]
  cases hidx : p.idxOf? x with
  | none =>
    simp only [unpackFst_packPair, unpackSnd_packPair, boolNot, iteBits]
    have hnm : x ∉ p := List.idxOf?_eq_none_iff.mp hidx
    have hnone : (oddPairs p).find? (fun pr => pr.1 == x || pr.2 == x) = none := by
      rw [List.find?_eq_none]
      intro pr hpr
      rcases (hodd_mem p hnodup pr.1 pr.2).mp hpr with ⟨i, _, hlt, h1, h2⟩
      simp only [Bool.or_eq_true, beq_iff_eq, not_or]
      exact ⟨fun heq => hnm (by rw [← heq, ← h1]; exact List.getElem_mem _),
             fun heq => hnm (by rw [← heq, ← h2]; exact List.getElem_mem _)⟩
    rw [hnone]; rfl
  | some i =>
    rcases List.idxOf?_eq_some_iff.mp hidx with ⟨hi, hpi, _⟩
    simp only [unpackFst_packPair, unpackSnd_packPair, boolNot, iteBits, unaryEq_eq, List.length_nil,
      unaryIsOddBits_eq, encNat_length]
    by_cases hi0 : i = 0
    · simp only [if_pos hi0, iteBits, boolAnd]
      have hnone : (oddPairs p).find? (fun pr => pr.1 == x || pr.2 == x) = none := by
        rw [List.find?_eq_none]
        intro pr hpr
        rcases (hodd_mem p hnodup pr.1 pr.2).mp hpr with ⟨j, hjodd, hjlt, h1, h2⟩
        simp only [Bool.or_eq_true, beq_iff_eq, not_or]
        constructor
        · intro heq; have := (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans (heq.trans hpi.symm)); omega
        · intro heq; have := (List.Nodup.getElem_inj_iff hnodup).mp (h2.trans (heq.trans hpi.symm)); omega
      rw [hnone]
    · simp only [if_neg hi0, iteBits]
      by_cases hodd : i % 2 = 1
      · have hlt : i + 1 < p.length := by omega
        simp only [if_pos hodd, boolAnd, iteBits, ← encNat_succ, readPaddedIdx_encCycElems p (i + 1) hlt]
        have hmem : (p[i], p[i + 1]) ∈ oddPairs p :=
          (hodd_mem p hnodup _ _).mpr ⟨i, hodd, hlt, rfl, rfl⟩
        have huniq : ∀ pr ∈ oddPairs p, (pr.1 == x || pr.2 == x) = true → pr = (p[i], p[i + 1]) := by
          intro pr hpr hmatch
          rcases (hodd_mem p hnodup pr.1 pr.2).mp hpr with ⟨j, hjodd, hjlt, h1, h2⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with rfl | rfl
          · have : j = i := (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans hpi.symm)
            subst this; exact Prod.ext h1.symm h2.symm
          · have : j + 1 = i := (List.Nodup.getElem_inj_iff hnodup).mp (h2.trans hpi.symm)
            omega
        cases hf : (oddPairs p).find? (fun pr => pr.1 == x || pr.2 == x) with
        | none =>
          have := List.find?_eq_none.mp hf (p[i], p[i + 1]) hmem
          simp [hpi] at this
        | some pr =>
          have hpr := huniq pr (List.mem_of_find?_eq_some hf) ((List.find?_eq_some_iff_append.mp hf).1)
          subst hpr; simp only [hpi, ite_true]
      · simp only [if_neg hodd, iteBits]
        have htail : (encNat i).tail = encNat (i - 1) := by
          cases i with | zero => omega | succ i' => simp [encNat_succ]
        rw [htail, readPaddedIdx_encCycElems p (i - 1) (by omega)]
        have hmem : (p[i - 1], p[i]) ∈ oddPairs p :=
          (hodd_mem p hnodup _ _).mpr ⟨i - 1, by omega, by omega, rfl, by congr 1; omega⟩
        have huniq : ∀ pr ∈ oddPairs p, (pr.1 == x || pr.2 == x) = true → pr = (p[i - 1], p[i]) := by
          intro pr hpr hmatch
          rcases (hodd_mem p hnodup pr.1 pr.2).mp hpr with ⟨j, hjodd, hjlt, h1, h2⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at hmatch
          rcases hmatch with rfl | rfl
          · have : j = i := (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans hpi.symm); omega
          · have : j + 1 = i := (List.Nodup.getElem_inj_iff hnodup).mp (h2.trans hpi.symm)
            have hj : j = i - 1 := by omega
            subst hj; exact Prod.ext h1.symm (by simpa [show i - 1 + 1 = i by omega] using h2.symm)
        cases hf : (oddPairs p).find? (fun pr => pr.1 == x || pr.2 == x) with
        | none =>
          have := List.find?_eq_none.mp hf (p[i - 1], p[i]) hmem
          simp [hpi] at this
        | some pr =>
          have hpr := huniq pr (List.mem_of_find?_eq_some hf) ((List.find?_eq_some_iff_append.mp hf).1)
          subst hpr
          have hne : p[i - 1] ≠ x := by
            intro heq; rw [← hpi] at heq
            have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
          simp only [if_neg hne, boolAnd, iteBits]

theorem augmentAlongPathsBits_enc {m : ℕ} (mate parent : Fin m → Fin m) (u v : Fin m)
    (hndU : (pathToRoot parent (6 * m) u).Nodup)
    (hndV : (pathToRoot parent (6 * m) v).Nodup)
    (hoddU : (pathToRoot parent (6 * m) u).length % 2 = 1)
    (hoddV : (pathToRoot parent (6 * m) v).length % 2 = 1) :
    augmentAlongPathsBits (encNat m) (encTable m mate) (encTable m parent) (encNat u.val) (encNat v.val) =
      encTable m (augmentAlongPaths mate parent u v) := by
  unfold augmentAlongPathsBits
  conv_rhs => unfold encTable
  rw [pathToRootBits_enc, pathToRootBits_enc]
  simp only [encCyc, unpackFst_packPair, unpackSnd_packPair]
  apply concatRows_congr
  intro j hj
  simp only [encNat_length, hj, dite_true]
  congr 1
  set x : Fin m := ⟨j, hj⟩
  rw [oddPairsLookupBits_enc hndU hoddU x, oddPairsLookupBits_enc hndV hoddV x,
      readPaddedIdx_encTable mate x, unaryEq_encNat, unaryEq_encNat]
  unfold augmentAlongPaths applyPairs
  simp only [List.find?_cons, List.find?_append]
  by_cases hxu : j = u.val
  · have hx : x = u := Fin.ext hxu
    simp only [if_pos hxu, iteBits]
    simp [hx]
  · have hxn : x ≠ u := fun h => hxu (congrArg Fin.val h)
    simp only [if_neg hxu, iteBits]
    by_cases hxv : j = v.val
    · have hx : x = v := Fin.ext hxv
      simp only [if_pos hxv, iteBits]
      simp [hx, hxn.symm]; split_ifs <;> simp [*]
    · have hxnv : x ≠ v := fun h => hxv (congrArg Fin.val h)
      simp only [if_neg hxv, iteBits]
      have hne_uv : (u == x || v == x) = false := by
        simp [hxn.symm, hxnv.symm]
      rw [hne_uv]; dsimp only
      cases hfU : (oddPairs (pathToRoot parent (6 * m) u)).find? (fun pr => pr.1 == x || pr.2 == x) with
      | some pr => simp [iteBits]
      | none =>
        simp only [unpackFst_packPair, iteBits, Option.or_none]
        cases hfV : (oddPairs (pathToRoot parent (6 * m) v)).find? (fun pr => pr.1 == x || pr.2 == x) with
        | some pr => simp [iteBits]
        | none => simp [iteBits]

theorem findBlossomCycleBits_enc {m : ℕ} (parent : Fin m → Fin m) (u v : Fin m)
    (hndU : (pathToRoot parent (6 * m) u).Nodup)
    (hndV : (pathToRoot parent (6 * m) v).Nodup)
    (hcommon : ∃ x ∈ pathToRoot parent (6 * m) u, x ∈ pathToRoot parent (6 * m) v) :
    let (b, cyc) := findBlossomCycle parent u v
    findBlossomCycleBits (encNat m) (encTable m parent) (encNat u.val) (encNat v.val) =
      packPair (encNat b.val) (encCyc m cyc) := by
  set pu := pathToRoot parent (6 * m) u
  set pv := pathToRoot parent (6 * m) v
  unfold findBlossomCycleBits findBlossomCycle
  rw [pathToRootBits_enc, pathToRootBits_enc]
  simp only [encCyc, unpackFst_packPair, unpackSnd_packPair]
  have hfindB := firstIdxAux_encNat
    (fun i_u => memCycBits (encNat m) (encNat pv.length) (encCycElems m pv) (readPaddedIdx (encNat m) (encCycElems m pu) i_u))
    (fun i => if h : i < pu.length then decide (pu[i] ∈ pv) else false)
    pu.length
    (fun i hi => by
      rw [readPaddedIdx_encCycElems pu i hi, memCycBits_enc pv pu[i]]
      simp only [hi, dite_true]; by_cases h : pu[i] ∈ pv <;> simp [h])
  rw [hfindB]
  -- For a nodup list, `takeWhile (· != b)` ends at the index of `b`.
  have htakeWhile_eq : ∀ (l : List (Fin m)) (b : Fin m) (idx : ℕ) (hidx : idx < l.length),
      l.Nodup → l[idx] = b → l.takeWhile (fun x => x != b) = l.take idx := by
    intro l b idx hidx hnd hget
    induction l generalizing idx with
    | nil => simp at hidx
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      cases idx with
      | zero => simp at hget; subst hget; simp [List.takeWhile]
      | succ k =>
        simp only [List.getElem_cons_succ] at hget
        have hne : a ≠ b := fun heq => hnd.1 (heq ▸ hget ▸ List.getElem_mem (by simp at hidx; omega))
        simp only [List.takeWhile_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true,
          ite_true, List.take_succ_cons]
        congr 1; exact ih k (by simp at hidx; omega) hnd.2 hget
  have htakeWhile_all : ∀ (l : List (Fin m)) (b : Fin m), b ∉ l → l.takeWhile (fun x => x != b) = l := by
    intro l b hnm
    induction l with
    | nil => rfl
    | cons a as ih =>
      have hne : a ≠ b := fun heq => hnm (by simp [heq])
      simp [List.takeWhile_cons, hne, ih (fun h => hnm (by simp [h]))]
  cases hf : (List.range pu.length).find? (fun i => if h : i < pu.length then decide (pu[i] ∈ pv) else false) with
  | none =>
    exfalso
    have hall := (range_find?_eq_none_iff _ _).mp hf
    rcases hcommon with ⟨x, hxu, hxv⟩
    rcases List.getElem_of_mem hxu with ⟨i, hi, rfl⟩
    have := hall i hi; simp [hi, hxv] at this
  | some i =>
    rcases (range_find?_eq_some_iff _ _ _).mp hf with ⟨hi, hpi, hlt⟩
    simp only [hi, dite_true, decide_eq_true_eq] at hpi
    have hpu_find : pu.find? (fun x => decide (x ∈ pv)) = some pu[i] := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [hpi], pu.take i, pu.drop (i + 1), ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop i pu]
        congr 1
        rw [List.drop_eq_getElem_cons hi]
      · intro x hx
        rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
        have hjlt : j < i := by simp at hj; omega
        have := hlt j hjlt
        simp [show j < pu.length by omega, List.getElem_take] at this ⊢
        exact this
    have hidxV : pv.idxOf? pu[i] ≠ none := by
      intro h; exact List.idxOf?_eq_none_iff.mp h hpi
    cases hjV : pv.idxOf? pu[i] with
    | none => exact absurd hjV hidxV
    | some j =>
      rcases List.idxOf?_eq_some_iff.mp hjV with ⟨hj, hpvj, _⟩
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits]
      rw [readPaddedIdx_encCycElems pu i hi, idxOfCycBits_enc, hjV]
      have hpu_find' : (pathToRoot parent (6 * m) u).find? (fun x => decide (x ∈ pathToRoot parent (6 * m) v)) = some pu[i] := hpu_find
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits, hpu_find', Option.getD_some]
      have hsegU : (pathToRoot parent (6 * m) u).takeWhile (fun x => x != pu[i]) = pu.take i := htakeWhile_eq pu pu[i] i hi hndU rfl
      have hsegV : (pathToRoot parent (6 * m) v).takeWhile (fun x => x != pu[i]) = pv.take j := htakeWhile_eq pv pu[i] j hj hndV hpvj
      rw [hsegU, hsegV]
      congr 1
      · congr 1
        · simp only [List.length_cons, List.length_append, List.length_reverse,
              List.length_take_of_le (Nat.le_of_lt hi), List.length_take_of_le (Nat.le_of_lt hj),
              encNat_succ]; unfold encNat; rw [List.replicate_add, List.replicate_succ]; rfl
        · simp only [encCycElems, List.flatMap_cons, List.flatMap_append, List.append_assoc]
          congr 1
          congr 1
          · rw [concatRows_eq_flatMap]
            have hrev : (pu.take i).reverse = (List.finRange i).map (fun t => pu[i - 1 - t.val]'(by omega)) := by
              apply List.ext_getElem (by simp; omega)
              intro t ht1 ht2
              have ht : t < i := by simp at ht2; exact ht2
              rw [List.getElem_reverse, List.getElem_take, List.getElem_map, List.getElem_finRange]
              simp only [List.length_take_of_le (Nat.le_of_lt hi), Fin.cast_mk]
            rw [hrev, List.flatMap_map]
            have hfr : List.range i = (List.finRange i).map Fin.val := by
              apply List.ext_getElem (by simp); intro t _ _; simp
            rw [hfr, List.flatMap_map]
            have hcongr : ∀ (l : List (Fin i)),
                l.flatMap (fun t => padFalse (encNat m) (readPaddedIdx (encNat m) (encCycElems m pu) (unarySub (encNat i) (true :: encNat t.val)))) =
                l.flatMap (fun t => padFalse (encNat m) (encNat (pu[i - 1 - t.val]'(by omega)).val)) := by
              intro l; induction l with
              | nil => rfl
              | cons a as ih =>
                have hidx_eq : i - (a.val + 1) = i - 1 - a.val := by omega
                simp only [List.flatMap_cons]
                rw [ih, ← encNat_succ, unarySub_encNat, hidx_eq, readPaddedIdx_encCycElems pu (i - 1 - a.val) (by omega)]
            exact hcongr (List.finRange i)
          · rw [concatRows_eq_flatMap]
            have htk : pv.take j = (List.finRange j).map (fun t => pv[t.val]'(by omega)) := by
              apply List.ext_getElem (by simp; omega)
              intro t ht1 ht2
              have ht : t < j := by simp at ht2; exact ht2
              rw [List.getElem_take, List.getElem_map, List.getElem_finRange]; simp [Fin.cast_mk]
            rw [htk, List.flatMap_map]
            have hfr : List.range j = (List.finRange j).map Fin.val := by
              apply List.ext_getElem (by simp); intro t _ _; simp
            rw [hfr, List.flatMap_map]
            have hcongrV : ∀ (l : List (Fin j)),
                l.flatMap (fun t => padFalse (encNat m) (readPaddedIdx (encNat m) (encCycElems m pv) (encNat t.val))) =
                l.flatMap (fun t => padFalse (encNat m) (encNat (pv[t.val]'(by omega)).val)) := by
              intro l; induction l with
              | nil => rfl
              | cons a as ih =>
                simp only [List.flatMap_cons, ih, readPaddedIdx_encCycElems pv a.val (by omega)]
            exact hcongrV (List.finRange j)

/-! ## 4. Contraction, Odd-Cycle Lifting, Blossom Step & Edmonds Alignment -/

theorem contractAdjBits_enc {m : ℕ} (act : Fin m → Bool) (cadj : Fin m → Fin m → Bool)
    (cyc : List (Fin m)) (b : Fin m) :
    contractAdjBits (encNat m) (encMask m act) (encAdj m cadj) (encNat cyc.length) (encCycElems m cyc) (encNat b.val) =
      encAdj m (contractAdj act cadj cyc b) := by
  unfold contractAdjBits
  conv_rhs => unfold encAdj
  apply concatRows_congr
  intro i hi
  apply buildRow_congr
  intro j hj
  simp only [encNat_length, hi, hj, dite_true]
  set x : Fin m := ⟨i, hi⟩
  set y : Fin m := ⟨j, hj⟩
  have hanyX : unpackFst (firstIdxAux (fun i_u =>
      adjGetBits (encNat m) (encAdj m cadj) (readPaddedIdx (encNat m) (encCycElems m cyc) i_u) (encNat j)) (encNat cyc.length)) =
      if cyc.any (fun u => cadj u y) then [true] else [] := by
    rw [firstIdxAux_encNat _ (fun t => if h : t < cyc.length then cadj cyc[t] y else false) cyc.length]
    · cases hf : (List.range cyc.length).find? (fun t => if h : t < cyc.length then cadj cyc[t] y else false) with
      | none =>
        have hall := (range_find?_eq_none_iff _ _).mp hf
        have hfalse : cyc.any (fun u => cadj u y) = false := by
          rw [List.any_eq_false]; intro u hu
          rcases List.getElem_of_mem hu with ⟨t, ht, rfl⟩
          have := hall t ht; simp [ht] at this; simp [this]
        simp [hfalse]
      | some t =>
        rcases (range_find?_eq_some_iff _ _ _).mp hf with ⟨ht, hpt, _⟩
        simp only [ht, dite_true] at hpt
        have htrue : cyc.any (fun u => cadj u y) = true :=
          List.any_eq_true.mpr ⟨cyc[t], List.getElem_mem ht, hpt⟩
        simp [htrue]
    · intro t ht
      rw [readPaddedIdx_encCycElems cyc t ht, adjGetBits_encAdj cadj cyc[t] y]
      simp only [ht, dite_true]; cases cadj cyc[t] y <;> simp
  have hanyY : unpackFst (firstIdxAux (fun i_u =>
      adjGetBits (encNat m) (encAdj m cadj) (encNat i) (readPaddedIdx (encNat m) (encCycElems m cyc) i_u)) (encNat cyc.length)) =
      if cyc.any (fun u => cadj x u) then [true] else [] := by
    rw [firstIdxAux_encNat _ (fun t => if h : t < cyc.length then cadj x cyc[t] else false) cyc.length]
    · cases hf : (List.range cyc.length).find? (fun t => if h : t < cyc.length then cadj x cyc[t] else false) with
      | none =>
        have hall := (range_find?_eq_none_iff _ _).mp hf
        have hfalse : cyc.any (fun u => cadj x u) = false := by
          rw [List.any_eq_false]; intro u hu
          rcases List.getElem_of_mem hu with ⟨t, ht, rfl⟩
          have := hall t ht; simp [ht] at this; simp [this]
        simp [hfalse]
      | some t =>
        rcases (range_find?_eq_some_iff _ _ _).mp hf with ⟨ht, hpt, _⟩
        simp only [ht, dite_true] at hpt
        have htrue : cyc.any (fun u => cadj x u) = true :=
          List.any_eq_true.mpr ⟨cyc[t], List.getElem_mem ht, hpt⟩
        simp [htrue]
    · intro t ht
      rw [readPaddedIdx_encCycElems cyc t ht, adjGetBits_encAdj cadj x cyc[t]]
      simp only [ht, dite_true]; cases cadj x cyc[t] <;> simp
  rw [hanyX, hanyY]
  have hxval : encNat i = encNat x.val := rfl
  have hyval : encNat j = encNat y.val := rfl
  simp only [unaryEq_encNat, hxval, hyval,
      memCycBits_enc cyc x, memCycBits_enc cyc y, nthBit_encMask act x, nthBit_encMask act y,
      adjGetBits_encAdj cadj x y]
  unfold contractAdj
  by_cases hxy : i = j
  · have : x = y := Fin.ext hxy
    simp [hxy, this, iteBits]
  · have hxy' : x ≠ y := fun h => hxy (congrArg Fin.val h)
    simp only [if_neg hxy, iteBits, beq_iff_eq, hxy', ite_false]
    by_cases hxb : i = b.val
    · have hxb' : x = b := Fin.ext hxb
      simp only [if_pos hxb, iteBits, hxb', ite_true]
      have hby : b.val ≠ y.val := fun h => hxy (hxb.trans h)
      cases cyc.any (fun u => cadj u y) <;> by_cases hyc : y ∈ cyc <;> cases act y <;> simp [hyc, hby, boolAnd, boolNot, iteBits] <;> rfl
    · have hxb' : x ≠ b := fun h => hxb (congrArg Fin.val h)
      simp only [if_neg hxb, iteBits, hxb', ite_false]
      by_cases hyb : j = b.val
      · have hyb' : y = b := Fin.ext hyb
        simp only [if_pos hyb, iteBits, hyb', ite_true]
        have hxb2 : x.val ≠ b.val := hxb
        cases cyc.any (fun u => cadj x u) <;> by_cases hxc : x ∈ cyc <;> cases act x <;> simp [hxc, hxb2, boolAnd, boolNot, iteBits] <;> rfl
      · have hyb' : y ≠ b := fun h => hyb (congrArg Fin.val h)
        simp only [if_neg hyb, iteBits, hyb', ite_false]
        have hxy2 : x.val ≠ y.val := hxy; have hxb2 : x.val ≠ b.val := hxb; have hyb2 : y.val ≠ b.val := hyb
        cases cadj x y <;> by_cases hxc : x ∈ cyc <;> by_cases hyc : y ∈ cyc <;> cases act x <;> cases act y <;> simp [hxc, hyc, hxy2, hxb2, hyb2, boolAnd, boolNot, iteBits] <;> rfl

theorem cyclePartnerBits_enc {m : ℕ} (cyc : List (Fin m)) (idx : ℕ) (hidx : idx < cyc.length ∨ cyc.length = 0) (x : Fin m) :
    cyclePartnerBits (encNat m) (encNat cyc.length) (encCycElems m cyc) (encNat idx) (encNat x.val) =
      encNat (cyclePartner cyc idx x).val := by
  unfold cyclePartnerBits cyclePartner
  rw [unaryEq_eq, encNat_length, List.length_nil]
  by_cases hL : cyc.length = 0
  · simp [hL, iteBits]
  · have hLpos : 0 < cyc.length := Nat.pos_of_ne_zero hL
    have hidx_lt : idx < cyc.length := hidx.resolve_right hL
    simp only [if_neg hL, iteBits, dite_false, idxOfCycBits_enc]
    cases hp : cyc.idxOf? x with
    | none => simp [boolNot, iteBits]
    | some p =>
      rcases List.idxOf?_eq_some_iff.mp hp with ⟨hp_lt, _, _⟩
      simp only [unpackFst_packPair, unpackSnd_packPair, boolNot, iteBits]
      have hcat : encNat p ++ encNat cyc.length = encNat (p + cyc.length) := by
        unfold encNat; rw [List.replicate_add]
      rw [hcat, unarySub_encNat, unaryModSmall_encNat (p + cyc.length - idx) cyc.length hLpos (by omega)]
      rw [Nat.mod_eq_of_lt hidx_lt, unaryEq_eq, encNat_length, List.length_nil]
      set d := (p + cyc.length - idx) % cyc.length
      by_cases hd0 : d = 0
      · simp [hd0, iteBits]
      · simp only [if_neg hd0, iteBits, unaryIsOddBits_eq, encNat_length]
        by_cases hodd : d % 2 = 1
        · simp only [if_pos hodd, iteBits, ← encNat_succ]
          rw [unaryModSmall_encNat (p + 1) cyc.length hLpos (by omega),
              readPaddedIdx_encCycElems cyc ((p + 1) % cyc.length) (Nat.mod_lt _ hLpos)]
          simp [hL]
        · simp only [if_neg hodd, iteBits]
          rw [show [true] = encNat 1 from rfl, unarySub_encNat,
              unaryModSmall_encNat (p + cyc.length - 1) cyc.length hLpos (by omega),
              readPaddedIdx_encCycElems cyc ((p + cyc.length - 1) % cyc.length) (Nat.mod_lt _ hLpos)]
          simp [hL]

theorem liftOneBlossomBits_enc {m : ℕ} (r : BlossomRec m) (mate : Fin m → Fin m) :
    liftOneBlossomBits (encNat m) (encBlossomRec m r) (encTable m mate) =
      encTable m (liftOneBlossom r.preAdj r.cyc r.base mate) := by
  unfold liftOneBlossomBits encBlossomRec encCyc
  conv_rhs => unfold encTable
  simp only [unpackFst_packPair, unpackSnd_packPair, readPaddedIdx_encTable, unaryEq_encNat]
  have hfindE := firstIdxAux_encNat
    (fun i_u => adjGetBits (encNat m) (encAdj m r.preAdj)
      (readPaddedIdx (encNat m) (encCycElems m r.cyc) i_u) (encNat (mate r.base).val))
    (fun i => if h : i < r.cyc.length then r.preAdj r.cyc[i] (mate r.base) else false)
    r.cyc.length
    (fun i hi => by
      rw [readPaddedIdx_encCycElems r.cyc i hi, adjGetBits_encAdj r.preAdj r.cyc[i] (mate r.base)]
      simp only [hi, dite_true]; cases r.preAdj r.cyc[i] (mate r.base) <;> simp)
  rw [hfindE]
  -- Align `entryIdx`
  set entryIdx : ℕ :=
    if mate r.base = r.base then 0
    else match r.cyc.findIdx? (fun u => r.preAdj u (mate r.base)) with
      | some i => i
      | none => 0
  have hentry_eq :
      iteBits (if (mate r.base).val = r.base.val then [true] else []) []
        (iteBits (unpackFst (match (List.range r.cyc.length).find?
            (fun i => if h : i < r.cyc.length then r.preAdj r.cyc[i] (mate r.base) else false) with
            | some i => packPair [true] (encNat i)
            | none => packPair [] []))
          (unpackSnd (match (List.range r.cyc.length).find?
            (fun i => if h : i < r.cyc.length then r.preAdj r.cyc[i] (mate r.base) else false) with
            | some i => packPair [true] (encNat i)
            | none => packPair [] [])) []) = encNat entryIdx := by
    by_cases hexp : mate r.base = r.base
    · have hv : (mate r.base).val = r.base.val := congrArg Fin.val hexp
      simp [entryIdx, hexp, hv, iteBits]
    · have hv : (mate r.base).val ≠ r.base.val := fun h => hexp (Fin.ext h)
      simp only [entryIdx, if_neg hexp, if_neg hv, iteBits]
      cases hf : (List.range r.cyc.length).find?
          (fun i => if h : i < r.cyc.length then r.preAdj r.cyc[i] (mate r.base) else false) with
      | none =>
        have hall := (range_find?_eq_none_iff _ _).mp hf
        have hfn : r.cyc.findIdx? (fun u => r.preAdj u (mate r.base)) = none := by
          rw [List.findIdx?_eq_none_iff]; intro u hu
          rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
          have := hall i hi; simp [hi] at this; exact this
        simp [hfn, iteBits]
      | some i =>
        rcases (range_find?_eq_some_iff _ _ _).mp hf with ⟨hi, hpi, hlt⟩
        simp only [hi, dite_true] at hpi
        have hfs : r.cyc.findIdx? (fun u => r.preAdj u (mate r.base)) = some i := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨hi, hpi, fun j hj => ?_⟩
          have := hlt j hj; simp [show j < r.cyc.length by omega] at this; simp [this]
        simp [hfs, iteBits]
  have hentry_lt : entryIdx < r.cyc.length ∨ r.cyc.length = 0 := by
    by_cases h0 : r.cyc.length = 0
    · exact Or.inr h0
    · left; dsimp only [entryIdx]
      split_ifs
      · exact Nat.pos_of_ne_zero h0
      · cases hf : r.cyc.findIdx? (fun u => r.preAdj u (mate r.base)) with
        | none => exact Nat.pos_of_ne_zero h0
        | some i => exact (List.findIdx?_eq_some_iff_getElem.mp hf).1
  rw [hentry_eq, unaryLt_encNat]
  have hentryV_eq :
      iteBits (if entryIdx < r.cyc.length then [true] else [])
        (readPaddedIdx (encNat m) (encCycElems m r.cyc) (encNat entryIdx)) (encNat r.base.val) =
      encNat (r.cyc.getD entryIdx r.base).val := by
    by_cases hlt : entryIdx < r.cyc.length
    · simp only [if_pos hlt, iteBits]; rw [readPaddedIdx_encCycElems r.cyc entryIdx hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · simp only [if_neg hlt, iteBits]
      have hge : r.cyc.length ≤ entryIdx := Nat.le_of_not_lt hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  rw [hentryV_eq]
  apply concatRows_congr
  intro j hj
  simp only [encNat_length, hj, dite_true]
  congr 1
  set x : Fin m := ⟨j, hj⟩
  rw [memCycBits_enc r.cyc x, unaryEq_encNat, unaryEq_encNat,
      cyclePartnerBits_enc r.cyc entryIdx hentry_lt x, readPaddedIdx_encTable mate x]
  unfold liftOneBlossom
  change _ = encNat (if x ∈ r.cyc then
      if x = r.cyc.getD entryIdx r.base then (if mate r.base = r.base then x else mate r.base)
      else cyclePartner r.cyc entryIdx x
    else if mate r.base ≠ r.base ∧ x = mate r.base then r.cyc.getD entryIdx r.base
    else mate x).val
  by_cases hxc : x ∈ r.cyc
  · simp only [if_pos hxc, iteBits]
    by_cases hxe : x = r.cyc.getD entryIdx r.base
    · have hval : j = (r.cyc.getD entryIdx r.base).val := congrArg Fin.val hxe
      simp only [if_pos hxe, if_pos hval, iteBits]
      by_cases hexp : mate r.base = r.base
      · have hv : (mate r.base).val = r.base.val := congrArg Fin.val hexp; simp [hexp, hv, iteBits]; rfl
      · have hv : (mate r.base).val ≠ r.base.val := fun h => hexp (Fin.ext h)
        simp [hexp, hv, iteBits]
    · have hval : j ≠ (r.cyc.getD entryIdx r.base).val := fun h => hxe (Fin.ext h)
      simp only [if_neg hxe, if_neg hval, iteBits]
  · simp only [if_neg hxc, iteBits]
    by_cases hexp : mate r.base = r.base
    · have hv : (mate r.base).val = r.base.val := congrArg Fin.val hexp
      simp [hexp, hv, boolNot, boolAnd, iteBits]
    · have hv : (mate r.base).val ≠ r.base.val := fun h => hexp (Fin.ext h)
      by_cases hxp : x = mate r.base
      · have hxv : j = (mate r.base).val := congrArg Fin.val hxp
        simp [hexp, hv, hxp, hxv, boolNot, boolAnd, iteBits]
      · have hxv : j ≠ (mate r.base).val := fun h => hxp (Fin.ext h)
        simp [hexp, hv, hxp, hxv, boolNot, boolAnd, iteBits]

theorem liftBlossomStackBits_enc {m : ℕ} (blossoms : List (BlossomRec m)) (mate : Fin m → Fin m)
    (hlen : blossoms.length ≤ 3 * m + 1) :
    liftBlossomStackBits (encNat m) (encBlossoms m blossoms) (encTable m mate) =
      encTable m (liftBlossomStack blossoms mate) := by
  unfold liftBlossomStackBits
  have hclock : true :: (encNat m ++ encNat m ++ encNat m) = encNat (3 * m + 1) := by
    unfold encNat; rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_succ]; congr 1; omega
  rw [hclock]
  have hmain : ∀ (k : ℕ) (bs : List (BlossomRec m)) (mt : Fin m → Fin m),
      bs.length ≤ k →
      unpackSnd (iterBits liftStackStep (encNat k) (encNat m) (packPair (encBlossoms m bs) (encTable m mt))) =
        encTable m (liftBlossomStack bs mt) := by
    intro k
    induction k with
    | zero =>
      intro bs mt hbs
      cases bs with
      | nil => simp [iterBits_nil, liftBlossomStack]
      | cons _ _ => simp at hbs
    | succ k' ih =>
      intro bs mt hbs
      rw [iterBits_shift]
      cases bs with
      | nil =>
        unfold liftStackStep encBlossoms
        simp only [unpackFst_packPair, unpackSnd_packPair, unaryEq_encNat, ite_true, iteBits]
        exact ih [] mt (by simp)
      | cons r rest =>
        unfold liftStackStep encBlossoms
        simp only [unpackFst_packPair, unpackSnd_packPair]
        have hne : (packPair (encBlossomRec m r) (encBlossoms m rest)).length ≠ 0 := by
          rw [packPair_length]; omega
        have hneq : unaryEq (packPair (encBlossomRec m r) (encBlossoms m rest)) [] = [] := by
          rw [unaryEq_eq]; simp [hne]
        simp only [hneq, iteBits]; rw [liftOneBlossomBits_enc]
        exact ih rest (liftOneBlossom r.preAdj r.cyc r.base mt) (by simp at hbs; omega)
  exact hmain (3 * m + 1) blossoms mate hlen

theorem findActiveEdgeBits_enc {m : ℕ} (st : BlossomState m) :
    match findActiveEdge st with
    | some (u, v) =>
      findActiveEdgeBits (encNat m) (encMask m st.act) (encAdj m st.cadj) (encMask m st.inS) (encMask m st.inT) =
        packPair [true] (packPair (encNat u.val) (encNat v.val))
    | none =>
      unpackFst (findActiveEdgeBits (encNat m) (encMask m st.act) (encAdj m st.cadj) (encMask m st.inS) (encMask m st.inT)) = [] := by
  have hinner : ∀ u : Fin m,
      firstIdxAux (fun v_u => boolAnd (boolAnd (nthBit (encMask m st.act) v_u)
        (boolNot (nthBit (encMask m st.inT) v_u))) (adjGetBits (encNat m) (encAdj m st.cadj) (encNat u.val) v_u)) (encNat m) =
      match (List.range m).find? (fun j => if h : j < m then st.act ⟨j, h⟩ && !st.inT ⟨j, h⟩ && st.cadj u ⟨j, h⟩ else false) with
      | some j => packPair [true] (encNat j)
      | none => packPair [] [] := by
    intro u
    apply firstIdxAux_encNat
    intro j hj
    rw [nthBit_encMask st.act ⟨j, hj⟩, nthBit_encMask st.inT ⟨j, hj⟩, adjGetBits_encAdj st.cadj u ⟨j, hj⟩]
    simp only [hj, dite_true]
    cases st.act ⟨j, hj⟩ <;> cases st.inT ⟨j, hj⟩ <;> cases st.cadj u ⟨j, hj⟩ <;> simp [boolAnd, boolNot]
  have houter :
      firstIdxAux (fun u_u => boolAnd (boolAnd (nthBit (encMask m st.act) u_u) (nthBit (encMask m st.inS) u_u))
        (unpackFst (firstIdxAux (fun v_u => boolAnd (boolAnd (nthBit (encMask m st.act) v_u)
          (boolNot (nthBit (encMask m st.inT) v_u))) (adjGetBits (encNat m) (encAdj m st.cadj) u_u v_u)) (encNat m)))) (encNat m) =
      match (List.range m).find? (fun i =>
        if hi : i < m then
          st.act ⟨i, hi⟩ && st.inS ⟨i, hi⟩ &&
          ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false)).isSome
        else false) with
      | some i => packPair [true] (encNat i)
      | none => packPair [] [] := by
    apply firstIdxAux_encNat
    intro i hi
    rw [nthBit_encMask st.act ⟨i, hi⟩, nthBit_encMask st.inS ⟨i, hi⟩, hinner ⟨i, hi⟩]
    simp only [hi, dite_true]
    cases st.act ⟨i, hi⟩ <;> cases st.inS ⟨i, hi⟩ <;>
      cases (List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false) <;>
      simp [boolAnd]
  -- Express `findActiveEdge st` with the corresponding `find?` searches.
  have hfae_eq :
      findActiveEdge st =
      match (List.range m).find? (fun i =>
        if hi : i < m then
          st.act ⟨i, hi⟩ && st.inS ⟨i, hi⟩ &&
          ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false)).isSome
        else false) with
      | some i =>
        if hi : i < m then
          match (List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false) with
          | some j => if hj : j < m then some (⟨i, hi⟩, ⟨j, hj⟩) else none
          | none => none
        else none
      | none => none := by
    -- Both searches select the lexicographically first pair satisfying
    -- `act u && inS u && act v && !inT v && cadj u v`.
    unfold findActiveEdge
    have hinner_fm : ∀ u : Fin m,
        ((List.finRange m).filterMap fun v =>
          if st.act v && !st.inT v && st.cadj u v then some (u, v) else none).head? =
        match (List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj u ⟨j, hj⟩ else false) with
        | some j => if hj : j < m then some (u, ⟨j, hj⟩) else none
        | none => none := by
      intro u
      have hfm : ∀ (l : List (Fin m)),
          (l.filterMap fun v => if st.act v && !st.inT v && st.cadj u v then some (u, v) else none).head? =
          (l.find? fun v => st.act v && !st.inT v && st.cadj u v).map (fun v => (u, v)) := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih =>
          by_cases h : (st.act a && !st.inT a && st.cadj u a) = true
          · simp only [List.filterMap_cons, h, ite_true, List.head?_cons, List.find?_cons, Option.map_some]
          · have hf : (st.act a && !st.inT a && st.cadj u a) = false := by
              cases h' : (st.act a && !st.inT a && st.cadj u a) <;> simp_all
            simp only [List.filterMap_cons, hf, Bool.false_eq_true, ite_false, List.find?_cons, ih]
      rw [hfm, range_find?_eq_finRange_find? (fun v => st.act v && !st.inT v && st.cadj u v)]
      cases (List.finRange m).find? (fun v => st.act v && !st.inT v && st.cadj u v) with
      | none => rfl
      | some v => simp [v.isLt]
    have hflat : ∀ (l : List (Fin m)) (f : Fin m → List (Fin m × Fin m)),
        (l.flatMap f).head? = (l.find? (fun u => !(f u).isEmpty)).bind (fun u => (f u).head?) := by
      intro l f; induction l with
      | nil => rfl
      | cons a as ih => cases hfa : f a with | nil => simp [hfa, ih] | cons x xs => simp [hfa]
    rw [hflat, range_find?_eq_finRange_find? (fun u => st.act u && st.inS u &&
      ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj u ⟨j, hj⟩ else false)).isSome)]
    have hpred_eq : (fun u : Fin m => !(if st.act u && st.inS u then
        (List.finRange m).filterMap fun v => if st.act v && !st.inT v && st.cadj u v then some (u, v) else none else []).isEmpty) =
        (fun u : Fin m => st.act u && st.inS u &&
          ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj u ⟨j, hj⟩ else false)).isSome) := by
      funext u
      cases h1 : st.act u && st.inS u
      · simp
      · simp only [ite_true, Bool.true_and]
        have hh := hinner_fm u
        cases h2 : (List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj u ⟨j, hj⟩ else false) with
        | none =>
          rw [h2] at hh
          cases h3 : (List.finRange m).filterMap (fun v => if st.act v && !st.inT v && st.cadj u v then some (u, v) else none) with
          | nil => rfl
          | cons _ _ => rw [h3] at hh; simp at hh
        | some j =>
          have hj := ((range_find?_eq_some_iff _ _ _).mp h2).1
          rw [h2] at hh; simp only [hj, dite_true] at hh
          cases h3 : (List.finRange m).filterMap (fun v => if st.act v && !st.inT v && st.cadj u v then some (u, v) else none) with
          | nil => rw [h3] at hh; simp at hh
          | cons _ _ => rfl
    rw [hpred_eq]
    cases hf : (List.finRange m).find? (fun u => st.act u && st.inS u &&
        ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj u ⟨j, hj⟩ else false)).isSome) with
    | none => rfl
    | some u =>
      have hu := List.find?_some hf
      simp only [Bool.and_eq_true] at hu
      simp only [Option.bind_some, Option.map_some, u.isLt, dite_true, hu.1.1, hu.1.2, Bool.true_and, ite_true]
      exact hinner_fm u
  unfold findActiveEdgeBits
  rw [houter, hfae_eq]
  cases hf : (List.range m).find? (fun i =>
      if hi : i < m then
        st.act ⟨i, hi⟩ && st.inS ⟨i, hi⟩ &&
        ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false)).isSome
      else false) with
  | none =>
    simp only [unpackFst_packPair]
  | some i =>
    have hi := ((range_find?_eq_some_iff _ _ _).mp hf).1
    have hisSome : ((List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false)).isSome = true := by
      have h1 := ((range_find?_eq_some_iff _ _ _).mp hf).2.1
      simp only [hi, dite_true, Bool.and_eq_true] at h1; exact h1.2
    simp only [unpackFst_packPair, unpackSnd_packPair, hi, dite_true, hinner ⟨i, hi⟩]
    cases hf2 : (List.range m).find? (fun j => if hj : j < m then st.act ⟨j, hj⟩ && !st.inT ⟨j, hj⟩ && st.cadj ⟨i, hi⟩ ⟨j, hj⟩ else false) with
    | none => rw [hf2] at hisSome; simp at hisSome
    | some j =>
      have hj := ((range_find?_eq_some_iff _ _ _).mp hf2).1
      simp [hj]

private theorem findActiveEdge_some_local {m : ℕ} {st : BlossomState m} {u v : Fin m}
    (h : findActiveEdge st = some (u, v)) :
    st.act u = true ∧ st.inS u = true ∧ st.act v = true ∧ st.inT v = false ∧ st.cadj u v = true := by
  unfold findActiveEdge at h
  have hmem := List.mem_of_head? h
  simp only [List.mem_flatMap] at hmem
  rcases hmem with ⟨u', _, hu'⟩
  split_ifs at hu' with hactS
  · simp only [List.mem_filterMap] at hu'
    rcases hu' with ⟨v', _, hv'⟩
    split_ifs at hv' with hvcond
    · injection hv' with hpair
      injection hpair with hu hv
      subst hu; subst hv
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hactS hvcond
      exact ⟨hactS.1, hactS.2, hvcond.1.1, hvcond.1.2, hvcond.2⟩
  · simp at hu'

private theorem packBlossomSt_congr {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 g1 g2 h1 h2 i1 i2 : List Bool}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2)
    (hf : f1 = f2) (hg : g1 = g2) (hh : h1 = h2) (hi : i1 = i2) :
    packBlossomSt a1 b1 c1 d1 e1 f1 g1 h1 i1 = packBlossomSt a2 b2 c2 d2 e2 f2 g2 h2 i2 := by
  subst ha hb hc hd he hf hg hh hi; rfl

private theorem blossomContractBits_enc {m : ℕ} (st : BlossomState m) (b : Fin m) (cyc : List (Fin m))
    (u v : Fin m)
    (hbc : findBlossomCycleBits (encNat m) (encTable m st.parent) (encNat u.val) (encNat v.val) =
      packPair (encNat b.val) (encCyc m cyc)) :
    blossomContractBits (encNat m) (encMask m st.act) (encAdj m st.cadj) (encTable m st.cmate)
      (encMask m st.inS) (encMask m st.inT) (encTable m st.parent) (encTable m st.root)
      (encBlossoms m st.blossoms) (encNat u.val) (encNat v.val) =
    encBlossomState m { st with
      status := .running
      act := fun x => st.act x && (x == b || !(x ∈ cyc))
      cadj := contractAdj st.act st.cadj cyc b
      cmate := fun x => if x ∈ cyc ∧ x ≠ b then x else st.cmate x
      inS := fun x => if x ∈ cyc then (x == b) else st.inS x
      inT := fun x => if x ∈ cyc then false else st.inT x
      parent := fun x =>
        if x ∈ cyc then (if x = b then st.parent b else x)
        else if st.inT x && (st.parent x ∈ cyc) then b
        else st.parent x
      owner := fun x => if st.owner x ∈ cyc then b else st.owner x
      blossoms := ⟨b, cyc, st.cadj⟩ :: st.blossoms } := by
  unfold blossomContractBits blossomContractCore encBlossomState
  rw [hbc]
  simp only [encCyc, unpackFst_packPair, unpackSnd_packPair]
  have hcadj_len : (encAdj m st.cadj).length = m * m := by
    unfold encAdj
    rw [concatRows_length_const _ _ m (fun _ => by rw [buildRow_length, encNat_length]), encNat_length]
  rw [padFalse_eq_self_sq hcadj_len, contractAdjBits_enc]
  refine packBlossomSt_congr rfl ?_ rfl ?_ ?_ ?_ ?_ rfl rfl
  · conv_rhs => unfold encMask
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hj, dite_true, nthBit_encMask st.act ⟨j, hj⟩,
      unaryEq_encNat, memCycBits_enc cyc ⟨j, hj⟩]
    cases st.act ⟨j, hj⟩ <;> by_cases hjb : j = b.val <;> by_cases hjc : (⟨j, hj⟩ : Fin m) ∈ cyc
    all_goals first
      | (have hEq : (⟨j, hj⟩ : Fin m) = b := Fin.ext hjb; simp [hjb, hEq, hjc, boolAnd, boolOr, boolNot])
      | (have hNe : (⟨j, hj⟩ : Fin m) ≠ b := fun h => hjb (congrArg Fin.val h); simp [hjb, hNe, hjc, boolAnd, boolOr, boolNot])
  · conv_rhs => unfold encTable
    apply concatRows_congr; intro j hj
    simp only [encNat_length, hj, dite_true, memCycBits_enc cyc ⟨j, hj⟩, unaryEq_encNat,
      readPaddedIdx_encTable st.cmate ⟨j, hj⟩]
    apply congrArg (padFalse (encNat m))
    by_cases hjc : (⟨j, hj⟩ : Fin m) ∈ cyc <;> by_cases hjb : j = b.val
    · have hEq : (⟨j, hj⟩ : Fin m) = b := Fin.ext hjb; rw [hEq] at hjc; simp [hjc, hjb, hEq, boolAnd, boolNot, iteBits]
    · have hNe : (⟨j, hj⟩ : Fin m) ≠ b := fun h => hjb (congrArg Fin.val h); simp [hjc, hjb, hNe, boolAnd, boolNot, iteBits]
    · have hEq : (⟨j, hj⟩ : Fin m) = b := Fin.ext hjb; rw [hEq] at hjc; simp [hjc, hjb, hEq, boolAnd, boolNot, iteBits]
    · have hNe : (⟨j, hj⟩ : Fin m) ≠ b := fun h => hjb (congrArg Fin.val h); simp [hjc, hjb, hNe, boolAnd, boolNot, iteBits]
  · conv_rhs => unfold encMask
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hj, dite_true, memCycBits_enc cyc ⟨j, hj⟩, unaryEq_encNat,
      nthBit_encMask st.inS ⟨j, hj⟩]
    by_cases hjc : (⟨j, hj⟩ : Fin m) ∈ cyc
    · by_cases hjb : j = b.val
      · have hEq : (⟨j, hj⟩ : Fin m) = b := Fin.ext hjb; rw [hEq] at hjc; simp [hjc, hjb, hEq, iteBits]
      · have : (⟨j, hj⟩ : Fin m) ≠ b := fun h => hjb (congrArg Fin.val h); simp [hjc, hjb, this, iteBits]
    · simp only [if_neg hjc, iteBits]; cases st.inS ⟨j, hj⟩ <;> simp
  · conv_rhs => unfold encMask
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hj, dite_true, memCycBits_enc cyc ⟨j, hj⟩,
      nthBit_encMask st.inT ⟨j, hj⟩]
    by_cases hjc : (⟨j, hj⟩ : Fin m) ∈ cyc
    · simp [hjc, iteBits]
    · simp only [if_neg hjc, iteBits]; cases st.inT ⟨j, hj⟩ <;> simp
  · conv_rhs => unfold encTable
    apply concatRows_congr; intro j hj
    simp only [encNat_length, hj, dite_true, memCycBits_enc cyc ⟨j, hj⟩, unaryEq_encNat,
      readPaddedIdx_encTable st.parent ⟨j, hj⟩, readPaddedIdx_encTable st.parent b,
      nthBit_encMask st.inT ⟨j, hj⟩, memCycBits_enc cyc (st.parent ⟨j, hj⟩)]
    apply congrArg (padFalse (encNat m))
    by_cases hjc : (⟨j, hj⟩ : Fin m) ∈ cyc
    · by_cases hjb : j = b.val
      · have hEq : (⟨j, hj⟩ : Fin m) = b := Fin.ext hjb; rw [hEq] at hjc; simp [hjc, hjb, hEq, iteBits]
      · have : (⟨j, hj⟩ : Fin m) ≠ b := fun h => hjb (congrArg Fin.val h); simp [hjc, hjb, this, iteBits]
    · simp only [if_neg hjc, iteBits]
      cases st.inT ⟨j, hj⟩ <;> by_cases hpc : st.parent ⟨j, hj⟩ ∈ cyc <;> simp only [hpc, Bool.false_eq_true, ite_false, ite_true, Bool.true_and, Bool.false_and, boolAnd, iteBits, decide_true, decide_false]

theorem blossomStepBits_enc {m D : ℕ} {origAdj : Fin m → Fin m → Bool} {origMate : Fin m → Fin m}
    (st : BlossomState m) (hinv : BlossomInv origAdj origMate D st) (hD : D ≤ 6 * m) :
    blossomStepBits (encNat m) (encBlossomState m st) = encBlossomState m (blossomStep st) := by
  unfold blossomStepBits encBlossomState blossomStep
  conv_lhs => simp only [packBlossomSt, unpackFst_packPair, unpackSnd_packPair]
  cases hstat : st.status with
  | augment u v =>
    simp only [hstat, encSearchStatus]
    have hne : boolNot (unaryEq (packPair [true] (packPair (encNat u.val) (encNat v.val))) []) = [true] := by
      rw [unaryEq_eq, packPair_length]; simp [boolNot]
    rw [hne]; simp only [iteBits, packBlossomSt]
  | stuck =>
    simp only [hstat, encSearchStatus]
    have hne : boolNot (unaryEq [false] []) = [true] := by decide
    rw [hne]; simp only [iteBits, packBlossomSt]
  | running =>
    simp only [encSearchStatus, show boolNot (unaryEq [] []) = [] from rfl, iteBits]
    have hfae := findActiveEdgeBits_enc st
    cases hfe : findActiveEdge st with
    | none =>
      rw [hfe] at hfae
      rw [hfae]; rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      rw [hfe] at hfae
      rw [hfae]
      simp only [unpackFst_packPair, unpackSnd_packPair, show boolNot [true] = [] from rfl, iteBits,
        nthBit_encMask st.inS v]
      cases hSv : st.inS v with
      | false =>
        simp only [Bool.false_eq_true, ite_false, show boolNot [] = [true] from rfl, iteBits,
          Bool.not_false, ite_true, readPaddedIdx_encTable, maskWithBit_encMask]
        apply packBlossomSt_congr rfl rfl rfl rfl rfl rfl _ _ rfl
        · conv_rhs => unfold encTable
          apply concatRows_congr; intro j hj
          simp only [encNat_length, hj, dite_true, unaryEq_encNat, readPaddedIdx_encTable st.parent ⟨j, hj⟩]
          congr 1
          by_cases hjv : j = v.val
          · have : (⟨j, hj⟩ : Fin m) = v := Fin.ext hjv
            simp [hjv, this, iteBits]
          · have hnv : (⟨j, hj⟩ : Fin m) ≠ v := fun h => hjv (congrArg Fin.val h)
            simp only [if_neg hjv, if_neg hnv, iteBits]
            by_cases hjw : j = (st.cmate v).val
            · have : (⟨j, hj⟩ : Fin m) = st.cmate v := Fin.ext hjw
              simp [hjw, this, iteBits]
            · have hnw : (⟨j, hj⟩ : Fin m) ≠ st.cmate v := fun h => hjw (congrArg Fin.val h)
              simp [hjw, hnw, iteBits]
        · conv_rhs => unfold encTable
          apply concatRows_congr; intro j hj
          simp only [encNat_length, hj, dite_true, unaryEq_encNat, readPaddedIdx_encTable st.root ⟨j, hj⟩]
          congr 1
          by_cases hjv : j = v.val
          · have hv_eq : (⟨j, hj⟩ : Fin m) = v := Fin.ext hjv
            simp only [if_pos hjv, hv_eq, decide_true, Bool.true_or, ite_true]
            by_cases h : j = (st.cmate v).val <;> simp [h, boolOr, iteBits]
          · have hnv : (⟨j, hj⟩ : Fin m) ≠ v := fun h => hjv (congrArg Fin.val h)
            by_cases hjw : j = (st.cmate v).val
            · have : (⟨j, hj⟩ : Fin m) = st.cmate v := Fin.ext hjw
              simp only [hjv, hjw, hnv, this, decide_true, Bool.or_true, ite_true, boolOr, iteBits]
              by_cases h : (st.cmate v).val = v.val <;> simp [h]
            · have hnw : (⟨j, hj⟩ : Fin m) ≠ st.cmate v := fun h => hjw (congrArg Fin.val h)
              simp [hjv, hjw, hnv, hnw, boolOr, iteBits]
      | true =>
        simp only [ite_true, show boolNot [true] = [] from rfl, iteBits, Bool.not_true, ite_false,
          readPaddedIdx_encTable, unaryEq_encNat]
        by_cases hrt : st.root u = st.root v
        · have hval : (st.root u).val = (st.root v).val := congrArg Fin.val hrt
          simp only [if_pos hval, show boolNot [true] = [] from rfl, iteBits, not_true_eq_false, ite_false]
          have hu_inS : st.inS u = true := (findActiveEdge_some_local hfe).2.1
          have hpu := pathToRoot_props hinv (6 * m) u (Or.inl hu_inS) ((hinv.depth_le u).trans hD)
          have hpv := pathToRoot_props hinv (6 * m) v (Or.inl hSv) ((hinv.depth_le v).trans hD)
          have hcommon : ∃ x ∈ pathToRoot st.parent (6 * m) u, x ∈ pathToRoot st.parent (6 * m) v := by
            refine ⟨st.root u, List.mem_of_getLast? hpu.2.2.1, ?_⟩
            rw [hrt]; exact List.mem_of_getLast? hpv.2.2.1
          have hbc := findBlossomCycleBits_enc st.parent u v hpu.2.2.2.2.2.1 hpv.2.2.2.2.2.1 hcommon
          rcases hfc : findBlossomCycle st.parent u v with ⟨b, cyc⟩
          rw [hfc] at hbc; dsimp only at hbc
          have hgoal := blossomContractBits_enc st b cyc u v hbc
          unfold encBlossomState at hgoal
          exact hgoal.trans (by simp only [ne_eq, hrt, not_true_eq_false, ite_false, hfc, hstat, encSearchStatus]; rfl)
        · have hval : (st.root u).val ≠ (st.root v).val := fun h => hrt (Fin.ext h)
          simp only [if_neg hval, if_pos hrt, boolNot, iteBits, encSearchStatus, packBlossomSt]; rfl

theorem initBlossomStateBits_enc {m : ℕ} (adj : Fin m → Fin m → Bool) (mate : Fin m → Fin m) :
    initBlossomStateBits (encNat m) (encAdj m adj) (encTable m mate) =
      encBlossomState m (initBlossomState adj mate) := by
  unfold initBlossomStateBits encBlossomState initBlossomState
  have hconst : ∀ (b : Bool), List.replicate m b = encMask m (fun _ => b) := by
    intro b; unfold encMask
    apply List.ext_getElem (by simp [buildRow_length])
    intro j hj1 hj2
    have hj : j < m := by simpa using hj1
    rw [buildRow_getElem _ m j hj]; simp [hj]
  apply packBlossomSt_congr rfl (by rw [encNat_length, hconst true]) rfl rfl _ (by rw [encNat_length, hconst false]) _ _ rfl
  · conv_rhs => unfold encMask
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hj, dite_true, readPaddedIdx_encTable mate ⟨j, hj⟩, unaryEq_encNat]
    by_cases h : (mate ⟨j, hj⟩).val = j
    · have : mate ⟨j, hj⟩ = ⟨j, hj⟩ := Fin.ext h; simp [h, this]
    · have : mate ⟨j, hj⟩ ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq); simp [h, this]
  · conv_rhs => unfold encTable
    apply concatRows_congr; intro j hj; simp [hj]
  · conv_rhs => unfold encTable
    apply concatRows_congr; intro j hj; simp [hj]

private theorem blossoms_length_le_iter {m : ℕ} (k : ℕ) (st : BlossomState m) :
    (blossomStep^[k] st).blossoms.length ≤ st.blossoms.length + k := by
  induction k generalizing st with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (blossomStep st)
    have h2 : (blossomStep st).blossoms.length ≤ st.blossoms.length + 1 := by
      unfold blossomStep
      cases st.status <;> try simp
      cases findActiveEdge st with
      | none => simp
      | some uv =>
        dsimp only
        split_ifs <;> simp
    omega

private theorem blossomStep_iter_aligned {m : ℕ} {adj : Fin m → Fin m → Bool} {mate : Fin m → Fin m}
    (hsym : SymmIrrefl adj) (hval : ValidMatching adj mate) :
    ∀ k ≤ 3 * m + 1,
      let st := blossomStep^[k] (initBlossomState adj mate)
      (blossomStepBits (encNat m))^[k] (encBlossomState m (initBlossomState adj mate)) = encBlossomState m st ∧
      (∃ D, D ≤ 2 * k ∧ BlossomInv adj mate D st ∧ ∀ x, st.depth x ≤ 6 * m) ∧
      match st.status with
      | .running => blossomPot st + k ≤ 3 * m
      | .augment u v => st.inS u = true ∧ st.inS v = true ∧ st.cadj u v = true ∧ st.root u ≠ st.root v
      | .stuck => True := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, ⟨0, le_rfl, initBlossomState_inv hsym hval, fun _ => Nat.zero_le _⟩, ?_⟩
    exact blossomPot_le _
  | succ j ih =>
    rcases ih (by omega) with ⟨henc, ⟨D, hD, hinv, hdep6⟩, hstat⟩
    set st := blossomStep^[j] (initBlossomState adj mate)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', henc]
    have hD_le : D ≤ 6 * m := by omega
    refine ⟨blossomStepBits_enc st hinv hD_le, ?_, ?_⟩
    · cases hs : st.status with
      | running =>
        have hpres := blossomStep_preserves hinv hD_le hs
        refine ⟨D + 2, by omega, hpres.1, fun x => ?_⟩
        by_cases hj3 : j < 3 * m
        · exact (hpres.1.depth_le x).trans (by omega)
        · -- At `j = 3 * m`, a running state has zero blossom potential, so the next step leaves the running case.
          rw [hs] at hstat
          have hpot0 : blossomPot st = 0 := by omega
          show (blossomStep st).depth x ≤ 6 * m; unfold blossomStep; rw [hs]; dsimp only
          cases hfe : findActiveEdge st with
          | none => exact hdep6 x
          | some uv =>
            rcases uv with ⟨u', v'⟩
            by_cases hSv : st.inS v' = false
            · -- Case 1 would be `.running`, contradicting `blossomPot (blossomStep st) < blossomPot st = 0`!
              have hrun' : (blossomStep st).status = .running := by
                unfold blossomStep; rw [hs, hfe]; simp [hSv]
              have hlt := hpres.2; rw [hrun'] at hlt; omega
            · have hSvT : st.inS v' = true := by cases h' : st.inS v' <;> simp_all
              simp only [hSvT, Bool.not_true, ite_false]
              by_cases hrt : st.root u' ≠ st.root v'
              · simp only [if_pos hrt]; exact hdep6 x
              · simp only [if_neg hrt]; exact hdep6 x
      | augment u v =>
        have hfix : blossomStep st = st := by unfold blossomStep; rw [hs]
        rw [hfix]; exact ⟨D, by omega, hinv, hdep6⟩
      | stuck =>
        have hfix : blossomStep st = st := by unfold blossomStep; rw [hs]
        rw [hfix]; exact ⟨D, by omega, hinv, hdep6⟩
    · cases hs : st.status with
      | running =>
        rw [hs] at hstat
        have hpres := blossomStep_preserves hinv hD_le hs
        cases hs' : (blossomStep st).status with
        | running => have hlt := hpres.2; rw [hs'] at hlt; change blossomPot (blossomStep st) + (j + 1) ≤ 3 * m; omega
        | augment u v => rw [hs'] at hpres; exact hpres.2
        | stuck => trivial
      | augment u v =>
        rw [hs] at hstat
        have hfix : blossomStep st = st := by unfold blossomStep; rw [hs]
        rw [hfix, hs]; exact hstat
      | stuck =>
        have hfix : blossomStep st = st := by unfold blossomStep; rw [hs]
        rw [hfix, hs]; trivial

theorem edmondsAugmentStepBits_enc {m : ℕ} {adj : Fin m → Fin m → Bool} {mate : Fin m → Fin m}
    (hsym : SymmIrrefl adj) (hval : ValidMatching adj mate) :
    edmondsAugmentStepBits (packPair (encNat m) (encAdj m adj)) (encTable m mate) =
      encTable m (match edmondsAugment adj mate with | some mate' => mate' | none => mate) := by
  unfold edmondsAugmentStepBits edmondsAugment
  simp only [unpackFst_packPair, unpackSnd_packPair]
  have hclock : true :: (encNat m ++ encNat m ++ encNat m) = encNat (3 * m + 1) := by
    unfold encNat; rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_succ]; congr 1; omega
  rw [hclock, initBlossomStateBits_enc, iterBits_eq_iterate]
  rcases blossomStep_iter_aligned hsym hval (3 * m + 1) le_rfl with ⟨henc, ⟨D, hD, hinvF, hdepF⟩, hstatF⟩
  rw [henc]
  set stF := blossomStep^[3 * m + 1] (initBlossomState adj mate)
  have hbl_len : stF.blossoms.length ≤ 3 * m + 1 := by
    have hbl := blossoms_length_le_iter (3 * m + 1) (initBlossomState adj mate)
    exact hbl.trans (by simp [initBlossomState])
  unfold encBlossomState packBlossomSt
  simp only [unpackFst_packPair, unpackSnd_packPair]
  cases hstat : stF.status with
  | running => simp [encSearchStatus, unpackFst, leadingTrues, iteBits]
  | stuck => simp [encSearchStatus, unpackFst, leadingTrues, iteBits]
  | augment u v =>
    rw [hstat] at hstatF
    simp only [encSearchStatus, unpackFst_packPair, unpackSnd_packPair, iteBits]
    -- The iteration invariant bounds both augmenting paths by `6 * m`.
    have hpu := pathToRoot_props hinvF (6 * m) u (Or.inl hstatF.1) (hdepF u)
    have hpv := pathToRoot_props hinvF (6 * m) v (Or.inl hstatF.2.1) (hdepF v)
    rw [augmentAlongPathsBits_enc stF.cmate stF.parent u v hpu.2.2.2.2.2.1 hpv.2.2.2.2.2.1 (hpu.2.2.2.1 hstatF.1) (hpv.2.2.2.1 hstatF.2.1),
        liftBlossomStackBits_enc stF.blossoms _ hbl_len]

theorem edmondsMaxMatchingBits_enc {m : ℕ} {adj : Fin m → Fin m → Bool} (hsym : SymmIrrefl adj) :
    edmondsMaxMatchingBits (encNat m) (encAdj m adj) = encTable m (edmondsMaxMatching adj) := by
  unfold edmondsMaxMatchingBits edmondsMaxMatching
  rw [iterBits_eq_iterate]
  have hinit : concatRows (fun x_u => padFalse (encNat m) x_u) (encNat m) = encTable m id := by
    unfold encTable; apply concatRows_congr; intro j hj; simp [hj]
  rw [hinit]
  have hmain : ∀ k,
      (edmondsAugmentStepBits (packPair (encNat m) (encAdj m adj)))^[k] (encTable m id) =
        encTable m ((fun mate => match edmondsAugment adj mate with | some mate' => mate' | none => mate)^[k] id) ∧
      ValidMatching adj ((fun mate => match edmondsAugment adj mate with | some mate' => mate' | none => mate)^[k] id) := by
    intro k
    induction k with
    | zero =>
      exact ⟨rfl, ⟨fun _ => rfl, fun x h => absurd rfl h⟩⟩
    | succ j ih =>
      rcases ih with ⟨henc, hval⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', henc]
      refine ⟨edmondsAugmentStepBits_enc hsym hval, ?_⟩
      have hspec := edmondsAugment_spec hsym hval
      cases haug : edmondsAugment adj _ with
      | none => exact hval
      | some mate' => rw [haug] at hspec; exact hspec.1
  exact (hmain m).1

theorem edmondsHasPerfectMatchingBits_enc {m : ℕ} {adj : Fin m → Fin m → Bool} (hsym : SymmIrrefl adj) :
    edmondsHasPerfectMatchingBits (encNat m) (encAdj m adj) =
      if edmondsHasPerfectMatching adj then [true] else [] := by
  unfold edmondsHasPerfectMatchingBits edmondsHasPerfectMatching
  rw [edmondsMaxMatchingBits_enc hsym]; dsimp only
  rw [firstIdxAux_encNat _ (fun i => if h : i < m then edmondsMaxMatching adj ⟨i, h⟩ == ⟨i, h⟩ else false) m]
  · cases hf : (List.range m).find? (fun i => if h : i < m then edmondsMaxMatching adj ⟨i, h⟩ == ⟨i, h⟩ else false) with
    | none =>
      have hall := (range_find?_eq_none_iff _ _).mp hf
      have htrue : ((List.finRange m).all fun x => edmondsMaxMatching adj x != x) = true := by
        rw [List.all_eq_true]; intro x _
        have := hall x.val x.isLt; simp [x.isLt] at this; simp [this]
      simp [htrue, boolNot]
    | some i =>
      rcases (range_find?_eq_some_iff _ _ _).mp hf with ⟨hi, hpi, _⟩
      simp only [hi, dite_true, beq_iff_eq] at hpi
      have hfalse : ((List.finRange m).all fun x => edmondsMaxMatching adj x != x) = false := by
        rw [List.all_eq_false]; exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp [hpi]⟩
      simp [hfalse, boolNot]
  · intro i hi
    rw [readPaddedIdx_encTable _ ⟨i, hi⟩, unaryEq_encNat]
    simp only [hi, dite_true, beq_iff_eq]
    by_cases h : (edmondsMaxMatching adj ⟨i, hi⟩).val = i
    · rw [if_pos h]; simp [show edmondsMaxMatching adj ⟨i, hi⟩ = ⟨i, hi⟩ from Fin.ext h]
    · rw [if_neg h]; simp [show edmondsMaxMatching adj ⟨i, hi⟩ ≠ ⟨i, hi⟩ from fun heq => h (congrArg Fin.val heq)]

/-! ## 5. Induced-Subgraph Active-Mask Alignment (`edmondsActiveMatchingBits_spec`) -/

/-- Canonical `(k + n) × (k + n)` adjacency matrix of an `EdgeListGraph k n`. -/
def encEdgeListAdj {k n : ℕ} (G : EdgeListGraph k n) : List Bool :=
  encAdj (k + n) (fun x y => if x == y then false else G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))

theorem edmondsActiveMatchingBits_spec {k n : ℕ} (G : EdgeListGraph k n) (active : Finset (Vertex k n)) :
    edmondsActiveMatchingBits (encNat (k + n)) (encEdgeListAdj G)
      (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ active))) =
      if edmondsOracle k n G active then [true] else [] := by
  let v := k + n
  let p : Fin v → Bool := fun x => decide (finSumFinEquiv.symm x ∈ active)
  let actList := (List.finRange v).filter p
  let adjFull : Fin v → Fin v → Bool := fun x y =>
    if x == y then false else G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)
  change edmondsHasPerfectMatchingBits
    (countTrue (buildRow (fun x_u => match nthBit (encMask v p) x_u with | true :: _ => true | _ => false) (encNat v)))
    (concatRows (fun i_u => buildRow (fun j_u =>
      match adjGetBits (encNat v) (encEdgeListAdj G)
        (readPaddedIdx (encNat v) (concatRows (fun x_u => iteBits (nthBit (encMask v p) x_u) (padFalse (encNat v) x_u) []) (encNat v)) i_u)
        (readPaddedIdx (encNat v) (concatRows (fun x_u => iteBits (nthBit (encMask v p) x_u) (padFalse (encNat v) x_u) []) (encNat v)) j_u) with
      | true :: _ => true | _ => false)
      (countTrue (buildRow (fun x_u => match nthBit (encMask v p) x_u with | true :: _ => true | _ => false) (encNat v))))
      (countTrue (buildRow (fun x_u => match nthBit (encMask v p) x_u with | true :: _ => true | _ => false) (encNat v)))) = _
  have hactRow : buildRow (fun x_u => match nthBit (encMask v p) x_u with | true :: _ => true | _ => false) (encNat v) =
      encMask v p := by
    conv_rhs => unfold encMask
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hj, dite_true, nthBit_encMask p ⟨j, hj⟩]
    cases p ⟨j, hj⟩ <;> rfl
  rw [hactRow]
  have hcount_mask : countTrue (encMask v p) = encNat actList.length := by
    have h1 : ∀ (l : List (Fin v)),
        countTrue (l.map p) = encNat (l.filter p).length := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih =>
        cases hpa : p a with
        | false => simp [hpa, countTrue, ih]
        | true => simp [hpa, countTrue, ih, encNat_succ]
    have hmap : encMask v p = (List.finRange v).map p := by
      unfold encMask
      apply List.ext_getElem (by simp [buildRow_length])
      intro j hj1 hj2
      have hj : j < v := by simpa [buildRow_length] using hj1
      rw [buildRow_getElem _ v j hj]; simp [hj]
    rw [hmap, h1]
  rw [hcount_mask]
  have helems : concatRows (fun x_u => iteBits (nthBit (encMask v p) x_u) (padFalse (encNat v) x_u) []) (encNat v) =
      encCycElems v actList := by
    rw [concatRows_eq_flatMap]
    have h1 : ∀ (l : List (Fin v)),
        l.flatMap (fun x => iteBits (nthBit (encMask v p) (encNat x.val)) (padFalse (encNat v) (encNat x.val)) []) =
        encCycElems v (l.filter p) := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.flatMap_cons, List.filter_cons, nthBit_encMask p a]
        cases hpa : p a with
        | false => simp only [Bool.false_eq_true, ite_false, iteBits, List.nil_append]; exact ih
        | true => simp only [ite_true, iteBits, encCycElems, List.flatMap_cons]; exact congrArg _ ih
    have hfr : (List.range v).flatMap (fun i => iteBits (nthBit (encMask v p) (encNat i)) (padFalse (encNat v) (encNat i)) []) =
        (List.finRange v).flatMap (fun x => iteBits (nthBit (encMask v p) (encNat x.val)) (padFalse (encNat v) (encNat x.val)) []) := by
      have hrv : List.range v = (List.finRange v).map Fin.val := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [hrv, List.flatMap_map]
    rw [hfr, h1]
  rw [helems]
  set adjSub : Fin actList.length → Fin actList.length → Bool := fun i j =>
    if i == j then false
    else G.adjacent (finSumFinEquiv.symm actList[i.val]) (finSumFinEquiv.symm actList[j.val])
  have hadjSub_eq : concatRows (fun i_u =>
      buildRow (fun j_u =>
        match adjGetBits (encNat v) (encEdgeListAdj G)
          (readPaddedIdx (encNat v) (encCycElems v actList) i_u)
          (readPaddedIdx (encNat v) (encCycElems v actList) j_u) with
        | true :: _ => true | _ => false) (encNat actList.length)) (encNat actList.length) =
      encAdj actList.length adjSub := by
    unfold encAdj
    apply concatRows_congr; intro i hi
    apply buildRow_congr; intro j hj
    simp only [encNat_length, hi, hj, dite_true]
    rw [readPaddedIdx_encCycElems actList i hi, readPaddedIdx_encCycElems actList j hj]
    unfold encEdgeListAdj
    rw [adjGetBits_encAdj adjFull actList[i] actList[j]]
    have hnd : actList.Nodup := (List.nodup_finRange v).filter p
    have heq_iff : actList[i] = actList[j] ↔ i = j := List.Nodup.getElem_inj_iff hnd
    by_cases hij : i = j
    · subst hij; simp [adjFull, adjSub]
    · have hne : actList[i] ≠ actList[j] := fun h => hij (heq_iff.mp h)
      have hneF : (⟨i, hi⟩ : Fin actList.length) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
      simp only [adjFull, adjSub, beq_iff_eq, hne, hneF, ite_false]
      cases G.adjacent (finSumFinEquiv.symm actList[i]) (finSumFinEquiv.symm actList[j]) <;> rfl
  rw [hadjSub_eq]
  have hsym : SymmIrrefl adjSub := by
    refine ⟨fun x y => ?_, fun x => by simp [adjSub]⟩
    by_cases hxy : x = y
    · subst hxy; simp [adjSub]
    · simp only [adjSub, beq_iff_eq, hxy, Ne.symm hxy, ite_false]
      exact Bool.eq_iff_iff.mpr (by rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, SimpleGraph.adj_comm])
  rw [edmondsHasPerfectMatchingBits_enc hsym]
  rfl

end BitPolyEdmondsCorrect
end MMN.RandomizedQuartic
