/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyStepCore

/-! # BitPoly alignment lemmas

Shared simplification and structural lemmas for `BitPoly` boolean gates, unary
comparisons, `iteBits`, `nthBit`, `buildRow`, `concatRows`, `firstIdxAux`,
`fixedLoop`, signed-bit bounds, and `List.finRange` searches.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyAlignKit

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils

/-! ## Truthiness and boolean-gate normalization -/

@[simp] theorem boolNot_nil : boolNot [] = [true] := rfl
@[simp] theorem boolNot_true_cons (xs : List Bool) : boolNot (true :: xs) = [] := rfl
@[simp] theorem boolNot_false_cons (xs : List Bool) : boolNot (false :: xs) = [true] := rfl

@[simp] theorem boolAnd_nil_left (y : List Bool) : boolAnd [] y = [] := rfl
@[simp] theorem boolAnd_nil_right (x : List Bool) : boolAnd x [] = [] := by
  cases x with | nil => rfl | cons b _ => cases b <;> rfl

@[simp] theorem boolOr_true_cons (xs y : List Bool) : boolOr (true :: xs) y = [true] := rfl

@[simp] theorem boolNot_ite (p : Prop) [Decidable p] :
    boolNot (if p then [true] else []) = if ¬p then [true] else [] := by
  by_cases h : p <;> simp [h, boolNot]

@[simp] theorem boolAnd_ite (p q : Prop) [Decidable p] [Decidable q] :
    boolAnd (if p then [true] else []) (if q then [true] else []) =
      if p ∧ q then [true] else [] := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, boolAnd]

@[simp] theorem boolOr_ite (p q : Prop) [Decidable p] [Decidable q] :
    boolOr (if p then [true] else []) (if q then [true] else []) =
      if p ∨ q then [true] else [] := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, boolOr]

@[simp] theorem iteBits_ite (p : Prop) [Decidable p] (t e : List Bool) :
    iteBits (if p then [true] else []) t e = if p then t else e := by
  by_cases h : p <;> simp [h, iteBits]

theorem iteBits_cases (c t e : List Bool) {P : List Bool → Prop}
    (ht : c.head? = some true → P t) (hf : c.head? ≠ some true → P e) :
    P (iteBits c t e) := by
  cases c with
  | nil => exact hf (by simp)
  | cons b bs =>
    cases b with
    | false => exact hf (by simp)
    | true => exact ht (by simp)

theorem iteBits_eq_of_head (c t e : List Bool) :
    iteBits c t e = if c.head? = some true then t else e := by
  cases c with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-! ## Binary value and signed-bit bounds -/

theorem binaryValue_lt_two_pow (l : List Bool) : Binary.value l < 2 ^ l.length := by
  induction l with
  | nil => simp [Binary.value]
  | cons b tl ih =>
    simp only [Binary.value, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

theorem signedBitsVal_abs_lt_pow (s : List Bool) (w : ℕ) (hs : s.length ≤ w + 1) :
    (signedBitsVal s).natAbs < 2 ^ w := by
  cases s with
  | nil => simp [signedBitsVal]
  | cons sg mag =>
    have hm : mag.length ≤ w := by simp at hs; omega
    have hbv : Binary.value mag < 2 ^ mag.length := binaryValue_lt_two_pow mag
    have hpow : 2 ^ mag.length ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hm
    cases sg <;> simp [signedBitsVal] <;> omega

/-! ## Loops, `countTrue`, and unary bit indexing -/

theorem fixedLoop_const_eq_iterate (cap init : List Bool) (f : List Bool → List Bool)
    (cl : List Bool) (hlen : ∀ t ≤ cl.length, (f^[t] init).length ≤ cap.length) :
    fixedLoop cap init (fun _ s => f s) cl = f^[cl.length] init := by
  induction cl with
  | nil =>
    simp only [fixedLoop, List.length_nil, Function.iterate_zero, id_eq]
    exact List.take_of_length_le (hlen 0 (le_refl 0))
  | cons _ cs ih =>
    have hcs := ih (fun t ht => hlen t (Nat.le_succ_of_le ht))
    simp only [fixedLoop, hcs, List.length_cons]
    rw [← Function.iterate_succ_apply' f cs.length init]
    exact List.take_of_length_le (hlen (cs.length + 1) (le_refl _))

theorem countTrue_allTrue (xs : List Bool) (h : ∀ b ∈ xs, b = true) :
    (countTrue xs).length = xs.length := by
  rw [countTrue_length]
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hb : b = true := h b (by simp)
    have hbs : ∀ c ∈ bs, c = true := fun c hc => h c (List.mem_cons_of_mem b hc)
    simp [hb, ih hbs]

theorem nthBit_eq_of_getElem (xs idx : List Bool) (h : idx.length < xs.length) :
    nthBit xs idx = if xs[idx.length]'h then [true] else [] := by
  rw [nthBit_eq, List.getElem?_eq_getElem h, Option.getD_some]

theorem nthBit_len_inv (xs a b : List Bool) (h : a.length = b.length) :
    nthBit xs a = nthBit xs b := by
  simp [nthBit, h]

theorem nthBit_buildRow_eq (pred : List Bool → Bool) (cols u : List Bool)
    (hdep : ∀ a b, a.length = b.length → pred a = pred b)
    (hu : u.length < cols.length) :
    nthBit (buildRow pred cols) u = if pred u = true then [true] else [] := by
  have haux : ∀ (l : List Bool) (j : ℕ) (hj : j < l.length),
      (buildRowAux pred l)[j]'(by rw [buildRowAux_length]; exact hj) =
        pred (List.replicate (l.length - 1 - j) true) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons _ cs ih =>
      intro j hj; cases j with
      | zero =>
        simp only [buildRowAux, List.getElem_cons_zero, List.length_cons]
        exact hdep cs _ (by simp)
      | succ j' =>
        simp only [buildRowAux, List.getElem_cons_succ, List.length_cons]
        rw [ih j' (by simp at hj; omega)]
        exact hdep _ _ (by simp; omega)
  have hlen : u.length < (buildRow pred cols).length := by rw [buildRow_length]; exact hu
  have hget : (buildRow pred cols)[u.length]'hlen = pred u := by
    have h1 : (buildRowAux pred cols).reverse[u.length]'(by simpa [buildRow] using hlen) =
        (buildRowAux pred cols)[(buildRowAux pred cols).length - 1 - u.length]'(by rw [buildRowAux_length]; omega) :=
      List.getElem_reverse (by simpa [buildRow] using hlen)
    change (buildRowAux pred cols).reverse[u.length]'(by simpa [buildRow] using hlen) = pred u
    rw [h1, haux cols _ (by rw [buildRowAux_length]; omega), buildRowAux_length]
    exact hdep _ u (by simp; omega)
  rw [nthBit_eq_of_getElem _ _ hlen, hget]

theorem concatRows_length_of_lt {w : ℕ} (rowFn : List Bool → List Bool) (cl : List Bool)
    (h : ∀ x, x.length < cl.length → (rowFn x).length = w) :
    (concatRows rowFn cl).length = cl.length * w := by
  induction cl with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    simp only [concatRows, List.length_append, List.length_cons]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx)), h cs (Nat.lt_succ_self _)]
    ring

theorem nthBit_concatRows_eq (w_u : List Bool) (rowFn : List Bool → List Bool) (cl : List Bool)
    (hlen : ∀ x_u, (rowFn x_u).length = w_u.length)
    (hcongr : ∀ x1 x2, x1.length = x2.length → rowFn x1 = rowFn x2)
    (i j : ℕ) (idx_u : List Bool) (hi : i < cl.length) (hj : j < w_u.length)
    (hidx : idx_u.length = i * w_u.length + j) :
    nthBit (concatRows rowFn cl) idx_u = nthBit (rowFn (List.replicate i true)) (List.replicate j true) := by
  have hslice := sliceAt_concatRows w_u rowFn cl (List.replicate i true) hlen hcongr (by simp [hi])
  have hrow_lt : j < (rowFn (List.replicate i true)).length := by rw [hlen]; exact hj
  have htot_lt : idx_u.length < (concatRows rowFn cl).length := by
    rw [concatRows_length_of_lt _ cl (fun x _ => hlen x), hidx]
    have := Nat.mul_le_mul_right w_u.length (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this; omega
  have hget : (concatRows rowFn cl)[idx_u.length]'htot_lt = (rowFn (List.replicate i true))[j]'hrow_lt := by
    have hopt := congrArg (fun l : List Bool => l[j]?) hslice
    rw [List.getElem?_eq_getElem (by rw [hslice]; exact hrow_lt), List.getElem?_eq_getElem hrow_lt] at hopt
    have h1 := Option.some.inj hopt
    rw [← h1]; unfold sliceAt
    simp only [List.length_replicate, List.getElem_take, List.getElem_drop, hidx]
  rw [nthBit_eq_of_getElem _ _ htot_lt, nthBit_eq_of_getElem _ _ (by simp [hrow_lt]), hget]
  simp only [List.length_replicate]

/-! ## `firstIdxAux` and `List.finRange` search equivalences -/

theorem firstIdxAux_snd_allTrue (pred : List Bool → List Bool) (cl : List Bool)
    (hcl : ∀ b ∈ cl, b = true) :
    ∀ b ∈ unpackSnd (firstIdxAux pred cl), b = true := by
  induction cl with
  | nil => simp [firstIdxAux]
  | cons x xs ih =>
    have hxs : ∀ b ∈ xs, b = true := fun b hb => hcl b (List.mem_cons_of_mem x hb)
    simp only [firstIdxAux]
    refine iteBits_cases (P := fun y => ∀ b ∈ unpackSnd y, b = true) _ _ _ (fun _ => ih hxs) (fun _ => ?_)
    refine iteBits_cases (P := fun y => ∀ b ∈ unpackSnd y, b = true) _ _ _
      (fun _ => by simp only [unpackSnd_packPair]; intro b hb; exact List.eq_of_mem_replicate hb)
      (fun _ => by simp)

theorem firstIdxAux_spec_eq (pred : List Bool → List Bool) (p : ℕ → Bool)
    (cl : List Bool) {m : ℕ} (hcl_len : cl.length = m)
    (hp : ∀ u, u.length < m → (match pred u with | true :: _ => true | _ => false) = p u.length) :
    match (List.finRange m).find? (fun i => p i.val) with
    | none => unpackFst (firstIdxAux pred cl) = []
    | some i =>
      unpackFst (firstIdxAux pred cl) = [true] ∧
      (unpackSnd (firstIdxAux pred cl)).length = i.val := by
  subst hcl_len
  have h := firstIdxAux_spec pred p cl hp
  cases hf : (List.finRange cl.length).find? (fun i => p i.val) <;> simpa [hf] using h

theorem firstIdxAux_spec_allTrue_eq (pred : List Bool → List Bool) (p : ℕ → Bool)
    (cl : List Bool) {m : ℕ} (hcl_len : cl.length = m) (hcl : ∀ b ∈ cl, b = true)
    (hp : ∀ u, u.length < m → (∀ b ∈ u, b = true) →
      (match pred u with | true :: _ => true | _ => false) = p u.length) :
    match (List.finRange m).find? (fun i => p i.val) with
    | none => unpackFst (firstIdxAux pred cl) = []
    | some i =>
      unpackFst (firstIdxAux pred cl) = [true] ∧
      (unpackSnd (firstIdxAux pred cl)).length = i.val := by
  subst hcl_len
  let pred' : List Bool → List Bool := fun u => pred (List.replicate u.length true)
  have heq : firstIdxAux pred cl = firstIdxAux pred' cl := by
    clear hp
    induction cl with
    | nil => rfl
    | cons _ cs ih =>
      have hcs : ∀ x ∈ cs, x = true := fun x hx => hcl x (List.mem_cons_of_mem _ hx)
      have hrep : cs = List.replicate cs.length true :=
        List.ext_getElem (by simp) (fun i hi _ => by rw [List.getElem_replicate]; exact hcs _ (List.getElem_mem hi))
      simp only [firstIdxAux, ih hcs, pred', ← hrep]
  rw [heq]
  have h := firstIdxAux_spec pred' p cl (fun u hu => by
    have h1 := hp (List.replicate u.length true) (by simp [hu]) (fun _ hb => (List.mem_replicate.mp hb).2)
    rw [List.length_replicate] at h1
    exact h1)
  cases hf : (List.finRange cl.length).find? (fun i => p i.val) <;> simpa [hf] using h

theorem finRange_find?_eq_some_iff {m : ℕ} (p : Fin m → Bool) (i : Fin m) :
    (List.finRange m).find? p = some i ↔ p i = true ∧ ∀ j : Fin m, j.val < i.val → p j = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, k, hk, hik, hprev⟩
    have hki : k = i.val := by simpa using congrArg Fin.val hik
    refine ⟨hp, fun j hj => ?_⟩
    simpa [List.getElem_finRange] using hprev j.val (hki ▸ hj)
  · rintro ⟨hp, hprev⟩
    refine ⟨hp, i.val, by simp, by simp, fun j hj => ?_⟩
    simpa [List.getElem_finRange] using hprev ⟨j, by omega⟩ hj

theorem finRange_find?_eq_none_iff {m : ℕ} (p : Fin m → Bool) :
    (List.finRange m).find? p = none ↔ ∀ i : Fin m, p i = false := by
  simp [List.find?_eq_none, List.mem_finRange]

theorem finRange_find?_isSome_of_true {m : ℕ} (p : Fin m → Bool) (x : Fin m) (hx : p x = true) :
    ((List.finRange m).find? p).isSome = true := by
  cases hf : (List.finRange m).find? p with
  | some _ => rfl
  | none => exact absurd ((finRange_find?_eq_none_iff p).mp hf x) (by simp [hx])

theorem finRange_find?_eq_val {m k : ℕ} (hk : k < m) :
    (List.finRange m).find? (fun i => decide (i.val = k)) = some ⟨k, hk⟩ :=
  (finRange_find?_eq_some_iff _ ⟨k, hk⟩).mpr ⟨by simp, fun j hj => by simp [Nat.ne_of_lt hj]⟩

theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (hnodup : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ i' =>
      have hne : (a == tl[i']'(by simp at hi; exact hi)) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; exact hnodup.1 (heq ▸ List.getElem_mem _)
      simp [List.idxOf_cons, hne, ih hnodup.2 i' (by simp at hi; omega)]

end BitPolyAlignKit
end MMN.RandomizedQuartic
