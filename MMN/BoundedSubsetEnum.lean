/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyEdmonds
import MMN.BitPolyEdmondsCorrect
import MMN.BitPolyTactic
import MMN.ConstructionCost

/-!
# Bounded-cardinality subset enumeration

A lexicographic successor on k-bit masks visits subsets of size at most the cutoff using linear mask space.
-/

namespace MMN.RandomizedQuartic
namespace BoundedSubsetEnum

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds BitPolyEdmondsCorrect

private theorem lift1 {p : ℕ} {f : (Fin p → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun u : Fin (p + 1) → List Bool => f (Fin.tail u)) :=
  BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)

/-! ## 1. `BitPoly` Definition of `nextBoundedSubsetBits` -/

/-- Find the rightmost index `i < k` where `pred (encNat i)` is true:
returns `packPair found idx_u`. -/
def lastIdxBits (pred : List Bool → List Bool) (k_u : List Bool) : List Bool :=
  let res := firstIdxAux (fun i_u => pred (unarySub k_u (true :: i_u))) k_u
  iteBits (unpackFst res)
    (packPair [true] (unarySub k_u (true :: unpackSnd res)))
    (packPair [] [])

@[bitpoly] theorem lastIdxBits_bitPoly {m : ℕ} {fpred : (Fin (m + 1) → List Bool) → List Bool}
    {fk : (Fin m → List Bool) → List Bool}
    (hpred : BitPoly fpred) (hk : BitPoly fk) :
    BitPoly (fun v => lastIdxBits (fun i_u => fpred (Fin.cons i_u v)) (fk v)) := by
  have hsub : BitPoly (fun u : Fin (m + 1) → List Bool => unarySub (fk (Fin.tail u)) (true :: u 0)) :=
    unarySub_bitPoly (lift1 hk) (BitPoly.cons true (BitPoly.proj 0))
  have hpred' : BitPoly (fun u : Fin (m + 1) → List Bool =>
      fpred (Fin.cons (unarySub (fk (Fin.tail u)) (true :: u 0)) (Fin.tail u))) := by
    refine BitPoly.comp hpred
      (hs := fun j u => Fin.cases (unarySub (fk (Fin.tail u)) (true :: u 0)) (fun i => u i.succ) j) ?_
    intro j
    refine Fin.cases ?_ ?_ j
    · exact hsub
    · intro i; exact BitPoly.proj i.succ
  have hres := firstIdxAux_bitPoly hpred' hk
  exact iteBits_bitPoly (BitPoly.unpackFst hres)
    (BitPoly.packPair (BitPoly.const [true]) (unarySub_bitPoly hk (BitPoly.cons true (BitPoly.unpackSnd hres))))
    (BitPoly.packPair BitPoly.nil BitPoly.nil)

/-- Advance a `k`-bit mask of weight `≤ b` to the next `k`-bit mask of weight `≤ b`
in MSB-first binary order. Returns `packPair [true] nextMask` or `packPair [] []`. -/
def nextBoundedSubsetBits (k_u b_u mask : List Bool) : List Bool :=
  let w := countTrue (padFalse k_u mask)
  let qRes :=
    iteBits (unaryLt w b_u)
      -- Case 1: w < b, find rightmost 0 in [0 .. k-1]
      (lastIdxBits (fun i_u => boolNot (nthBit mask i_u)) k_u)
      -- Case 2: w ≥ b, find rightmost 1 at p, then rightmost 0 at q < p
      (let pRes := lastIdxBits (fun i_u => nthBit mask i_u) k_u
       iteBits (unpackFst pRes)
         (lastIdxBits (fun i_u => boolNot (nthBit mask i_u)) (unpackSnd pRes))
         (packPair [] []))
  iteBits (unpackFst qRes)
    (let q := unpackSnd qRes
     let nextMask := buildRow (fun i_u =>
       match iteBits (unaryLt i_u q) (nthBit mask i_u)
               (iteBits (unaryEq i_u q) [true] []) with
       | true :: _ => true | _ => false) k_u
     packPair [true] nextMask)
    (packPair [] [])

theorem nextBoundedSubsetBits_bitPoly {m : ℕ} {fk fb fmask : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hb : BitPoly fb) (hmask : BitPoly fmask) :
    BitPoly (fun v => nextBoundedSubsetBits (fk v) (fb v) (fmask v)) := by
  have hw := countTrue_bitPoly (padFalse_bitPoly hk hmask)
  have hzeroPred : BitPoly (fun u : Fin (m + 1) → List Bool => boolNot (nthBit (fmask (Fin.tail u)) (u 0))) :=
    BitPoly.boolNot (BitPoly.nthBit (lift1 hmask) (BitPoly.proj 0))
  have honePred : BitPoly (fun u : Fin (m + 1) → List Bool => nthBit (fmask (Fin.tail u)) (u 0)) :=
    BitPoly.nthBit (lift1 hmask) (BitPoly.proj 0)
  have hcase1 := lastIdxBits_bitPoly hzeroPred hk
  have hpRes := lastIdxBits_bitPoly honePred hk
  have hcase2 := iteBits_bitPoly (BitPoly.unpackFst hpRes)
    (lastIdxBits_bitPoly hzeroPred (BitPoly.unpackSnd hpRes))
    (BitPoly.packPair BitPoly.nil BitPoly.nil)
  have hqRes := iteBits_bitPoly (BitPoly.unaryLt hw hb) hcase1 hcase2
  have hq := BitPoly.unpackSnd hqRes
  have hnext := buildRow_bitPoly
    (iteBits_bitPoly (BitPoly.unaryLt (BitPoly.proj 0) (lift1 hq))
      (BitPoly.nthBit (lift1 hmask) (BitPoly.proj 0))
      (iteBits_bitPoly (BitPoly.unaryEq (BitPoly.proj 0) (lift1 hq)) (BitPoly.const [true]) BitPoly.nil)) hk
  exact iteBits_bitPoly (BitPoly.unpackFst hqRes)
    (BitPoly.packPair (BitPoly.const [true]) hnext)
    (BitPoly.packPair BitPoly.nil BitPoly.nil)

/-! ## 2. MSB-First Binary Value & Weight Properties -/

/-- MSB-first binary value of a bitstring. -/
def maskVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + maskVal bs

theorem maskVal_lt (xs : List Bool) : maskVal xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [maskVal]
  | cons b bs ih =>
    simp only [maskVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem maskVal_append (xs ys : List Bool) :
    maskVal (xs ++ ys) = maskVal xs * 2 ^ ys.length + maskVal ys := by
  induction xs with
  | nil => simp [maskVal]
  | cons b bs ih =>
    simp only [List.cons_append, maskVal, List.length_append, pow_add, ih]
    cases b <;> simp <;> ring

theorem maskVal_replicate_false (n : ℕ) : maskVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, maskVal, ih]

theorem maskVal_inj {xs ys : List Bool} (hlen : xs.length = ys.length) (hval : maskVal xs = maskVal ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : as.length = bs.length := by omega
      have ha := maskVal_lt as; rw [hlen'] at ha
      have hb := maskVal_lt bs
      simp only [maskVal, hlen'] at hval
      cases a <;> cases b
      · simp at hval; exact congrArg (false :: ·) (ih hlen' hval)
      · simp at hval; omega
      · simp at hval; omega
      · simp at hval; exact congrArg (true :: ·) (ih hlen' (by omega))

/-- Hamming weight (number of `true`s) of a bitstring. -/
def maskWeight (xs : List Bool) : ℕ := (countTrue xs).length

theorem maskWeight_append (xs ys : List Bool) :
    maskWeight (xs ++ ys) = maskWeight xs + maskWeight ys := by
  unfold maskWeight
  induction xs with
  | nil => simp [countTrue]
  | cons b bs ih => cases b <;> simp [countTrue, ih] <;> omega

theorem maskWeight_replicate_false (n : ℕ) : maskWeight (List.replicate n false) = 0 := by
  unfold maskWeight
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countTrue, ih]

theorem maskWeight_replicate_true (n : ℕ) : maskWeight (List.replicate n true) = n := by
  unfold maskWeight
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countTrue, ih]

theorem maskWeight_eq_card_finset {k : ℕ} (S : Finset (Fin k)) :
    maskWeight (encMask k (fun i => decide (i ∈ S))) = S.card := by
  unfold maskWeight
  have h1 : ∀ (l : List (Fin k)),
      (countTrue (l.map (fun i => decide (i ∈ S)))).length = (l.filter (fun i => decide (i ∈ S))).length := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a ∈ S <;> simp [h, countTrue, ih]
  have hmap : encMask k (fun i => decide (i ∈ S)) = (List.finRange k).map (fun i => decide (i ∈ S)) := by
    unfold encMask
    apply List.ext_getElem (by simp [buildRow_length])
    intro j hj1 hj2
    have hj : j < k := by simpa [buildRow_length] using hj1
    rw [buildRow_getElem _ k j hj]; simp [hj]
  rw [hmap, h1]
  have hnd : ((List.finRange k).filter (fun i => decide (i ∈ S))).Nodup := (List.nodup_finRange k).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Decode a `k`-bit mask to a `Finset (Fin k)`. -/
def maskToFinset (k : ℕ) (mask : List Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i => mask[i.val]?.getD false = true

theorem encMask_maskToFinset {k : ℕ} {mask : List Bool} (hlen : mask.length = k) :
    encMask k (fun i => decide (i ∈ maskToFinset k mask)) = mask := by
  unfold encMask
  apply List.ext_getElem (by simp [buildRow_length, hlen])
  intro j hj1 hj2
  have hj : j < k := by simpa [buildRow_length] using hj1
  rw [buildRow_getElem _ k j hj]
  simp only [encNat_length, hj, dite_true, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getElem?_eq_getElem (by omega : j < mask.length), Option.getD_some]
  cases mask[j] <;> rfl

theorem maskToFinset_encMask {k : ℕ} (S : Finset (Fin k)) :
    maskToFinset k (encMask k (fun i => decide (i ∈ S))) = S := by
  ext i
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : i.val < (encMask k (fun i => decide (i ∈ S))).length := by
    unfold encMask; rw [buildRow_length, encNat_length]; exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  have hbr : (encMask k (fun i => decide (i ∈ S)))[i.val]'hi = decide (i ∈ S) := by
    unfold encMask at hi ⊢
    rw [buildRow_getElem _ k i.val i.isLt]
    simp [i.isLt]
  rw [hbr]; simp

/-! ## 3. Exact Specification of `lastIdxBits` & `nextBoundedSubsetBits` -/

private theorem maskVal_replicate_true (n : ℕ) : maskVal (List.replicate n true) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, maskVal, List.length_replicate, ite_true, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

private theorem maskVal_eq_zero_of_weight_zero {xs : List Bool} (hw : maskWeight xs = 0) :
    maskVal xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases a
    · simp only [maskVal, Bool.false_eq_true, ite_false, zero_add]
      exact ih (by simpa [maskWeight, countTrue] using hw)
    · simp [maskWeight, countTrue] at hw

private theorem range_reverse_eq (k : ℕ) :
    (List.range k).reverse = (List.range k).map (fun i => k - 1 - i) := by
  apply List.ext_getElem (by simp)
  intro t ht1 ht2
  simp [List.getElem_reverse, List.getElem_map]

private theorem range_reverse_find?_eq_some {k q : ℕ} {p : ℕ → Bool}
    (h : (List.range k).reverse.find? p = some q) :
    q < k ∧ p q = true ∧ ∀ j, q < j → j < k → p j = false := by
  have hmem : q ∈ (List.range k).reverse := List.mem_of_find?_eq_some h
  have hq : q < k := by simpa using hmem
  have hpq : p q = true := (List.find?_eq_some_iff_append.mp h).1
  refine ⟨hq, hpq, fun j hqj hjk => ?_⟩
  rw [range_reverse_eq] at h
  have hmap : ((List.range k).map (fun i => k - 1 - i)).find? p =
      ((List.range k).find? (fun i => p (k - 1 - i))).map (fun i => k - 1 - i) := by
    clear * -
    induction (List.range k) with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.find?_cons]
      cases p (k - 1 - a) <;> simp [ih]
  rw [hmap] at h
  cases hf : (List.range k).find? (fun i => p (k - 1 - i)) with
  | none => rw [hf] at h; simp at h
  | some t =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    rcases (range_find?_eq_some_iff k (fun i => p (k - 1 - i)) t).mp hf with ⟨ht, _, hlt⟩
    have h1 := hlt (k - 1 - j) (by omega)
    have h2 : k - 1 - (k - 1 - j) = j := by omega
    rw [h2] at h1; exact h1

theorem lastIdxBits_encNat (pred : List Bool → List Bool) (p : ℕ → Bool) (k : ℕ)
    (hp : ∀ i < k, (pred (encNat i)).head? = some true ↔ p i = true) :
    match (List.range k).reverse.find? p with
    | some q => lastIdxBits pred (encNat k) = packPair [true] (encNat q)
    | none => lastIdxBits pred (encNat k) = packPair [] [] := by
  unfold lastIdxBits
  rw [firstIdxAux_encNat _ (fun i => if i < k then p (k - 1 - i) else false) k]
  · have hmap : (List.range k).reverse.find? p =
        ((List.range k).find? (fun i => if i < k then p (k - 1 - i) else false)).map (fun i => k - 1 - i) := by
      rw [range_reverse_eq]
      have h1 : ∀ (l : List ℕ), (∀ i ∈ l, i < k) →
          (l.map (fun i => k - 1 - i)).find? p =
          (l.find? (fun i => if i < k then p (k - 1 - i) else false)).map (fun i => k - 1 - i) := by
        intro l hl; induction l with
        | nil => rfl
        | cons a as ih =>
          have ha : a < k := hl a (by simp)
          simp only [List.map_cons, List.find?_cons, ha, ite_true]
          cases p (k - 1 - a) <;> simp [ih (fun b hb => hl b (by simp [hb]))]
      exact h1 (List.range k) (fun i hi => List.mem_range.mp hi)
    rw [hmap]
    cases hf : (List.range k).find? (fun i => if i < k then p (k - 1 - i) else false) with
    | none => simp [iteBits]
    | some i =>
      have hi : i < k := ((range_find?_eq_some_iff _ _ _).mp hf).1
      simp only [Option.map_some, unpackFst_packPair, unpackSnd_packPair, iteBits, ← encNat_succ, unarySub_encNat]
      congr 2; omega
  · intro i hi
    rw [← encNat_succ, unarySub_encNat]
    have h1 : k - (i + 1) = k - 1 - i := by omega
    rw [h1, hp (k - 1 - i) (by omega)]
    simp [hi]

/-- Core step theorem for `nextBoundedSubsetBits`:
either returns `packPair [true] nextMask` with `nextMask.length = k`, `maskWeight nextMask ≤ b`,
`maskVal mask < maskVal nextMask`, and every `k`-bit mask strictly between `mask` and `nextMask`
has weight `> b`; or returns `packPair [] []` and every `k`-bit mask with larger value has weight `> b`. -/
theorem nextBoundedSubsetBits_spec {k b : ℕ} {mask : List Bool}
    (hlen : mask.length = k) (hw : maskWeight mask ≤ b) :
    (∃ nextMask : List Bool,
      nextBoundedSubsetBits (encNat k) (encNat b) mask = packPair [true] nextMask ∧
      nextMask.length = k ∧
      maskWeight nextMask ≤ b ∧
      maskVal mask < maskVal nextMask ∧
      ∀ m' : List Bool, m'.length = k → maskVal mask < maskVal m' → maskVal m' < maskVal nextMask →
        b < maskWeight m') ∨
    (nextBoundedSubsetBits (encNat k) (encNat b) mask = packPair [] [] ∧
      ∀ m' : List Bool, m'.length = k → maskVal mask < maskVal m' → b < maskWeight m') := by
  have hflip_spec : ∀ (q : ℕ) (hq : q < k) (hmq : mask[q]'(by omega) = false),
      let nextMask := buildRow (fun i_u =>
        match iteBits (unaryLt i_u (encNat q)) (nthBit mask i_u)
                (iteBits (unaryEq i_u (encNat q)) [true] []) with
        | true :: _ => true | _ => false) (encNat k)
      nextMask = mask.take q ++ [true] ++ List.replicate (k - q - 1) false ∧
      nextMask.length = k ∧
      maskVal nextMask = maskVal (mask.take q) * 2 ^ (k - q) + 2 ^ (k - q - 1) ∧
      maskVal mask < maskVal nextMask := by
    intro q hq hmq
    set nextMask := buildRow (fun i_u =>
      match iteBits (unaryLt i_u (encNat q)) (nthBit mask i_u)
              (iteBits (unaryEq i_u (encNat q)) [true] []) with
      | true :: _ => true | _ => false) (encNat k)
    have hnm_eq : nextMask = mask.take q ++ [true] ++ List.replicate (k - q - 1) false := by
      rw [List.append_assoc, List.singleton_append]
      apply List.ext_getElem (by simp [nextMask, buildRow_length, hlen]; omega)
      intro j hj1 hj2
      have hj : j < k := by simpa [nextMask, buildRow_length] using hj1
      have hbr := buildRow_getElem (fun i_u =>
        match iteBits (unaryLt i_u (encNat q)) (nthBit mask i_u)
                (iteBits (unaryEq i_u (encNat q)) [true] []) with
        | true :: _ => true | _ => false) k j hj
      change nextMask[j]'(by simpa [nextMask, buildRow_length] using hj) = _
      rw [hbr, unaryLt_encNat, unaryEq_encNat]
      by_cases hlt : j < q
      · simp only [if_pos hlt, iteBits, nthBit_eq, encNat_length,
          List.getElem?_eq_getElem (by omega : j < mask.length), Option.getD_some]
        rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
        cases mask[j] <;> rfl
      · by_cases heq : j = q
        · simp only [if_neg hlt, if_pos heq, iteBits]
          rw [List.getElem_append_right (by simp [hlen]; omega)]
          have hsub : j - (mask.take q).length = 0 := by
            rw [List.length_take_of_le (by omega : q ≤ mask.length)]; omega
          simp only [hsub, List.getElem_cons_zero]
        · simp only [if_neg hlt, if_neg heq, iteBits]
          rw [List.getElem_append_right (by simp [hlen]; omega)]
          have hsub : j - (mask.take q).length = (j - q - 1) + 1 := by
            rw [List.length_take_of_le (by omega : q ≤ mask.length)]; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]
    have hnm_len : nextMask.length = k := by rw [buildRow_length, encNat_length]
    have hnm_val : maskVal nextMask = maskVal (mask.take q) * 2 ^ (k - q) + 2 ^ (k - q - 1) := by
      rw [hnm_eq, List.append_assoc, List.singleton_append, maskVal_append]
      simp only [List.length_cons, List.length_replicate, maskVal, maskVal_replicate_false,
        ite_true, add_zero]
      have : k - q - 1 + 1 = k - q := by omega
      rw [this]
    have hm_split : mask = mask.take q ++ false :: mask.drop (q + 1) := by
      conv_lhs => rw [← List.take_append_drop q mask]
      rw [List.drop_eq_getElem_cons (by omega : q < mask.length), hmq]
    have hm_val : maskVal mask = maskVal (mask.take q) * 2 ^ (k - q) + maskVal (mask.drop (q + 1)) := by
      conv_lhs => rw [hm_split]
      rw [maskVal_append]
      simp only [List.length_cons, List.length_drop, hlen, maskVal, Bool.false_eq_true, ite_false, zero_add]
      have : k - (q + 1) + 1 = k - q := by omega
      rw [this]
    have hdrop_lt : maskVal (mask.drop (q + 1)) < 2 ^ (k - q - 1) := by
      have := maskVal_lt (mask.drop (q + 1))
      simpa [List.length_drop, hlen, show k - (q + 1) = k - q - 1 by omega] using this
    exact ⟨hnm_eq, hnm_len, hnm_val, by omega⟩
  have hprefix_eq : ∀ (q : ℕ) (hq : q < k) (m' : List Bool) (hm' : m'.length = k),
      maskVal (mask.take q) * 2 ^ (k - q) ≤ maskVal m' →
      maskVal m' < maskVal (mask.take q) * 2 ^ (k - q) + 2 ^ (k - q - 1) →
      m'.take q = mask.take q ∧ m'[q]'(by omega) = false := by
    intro q hq m' hm' hlo hhi
    have hm'_split : m' = m'.take q ++ m'.drop q := (List.take_append_drop q m').symm
    have hm'_val : maskVal m' = maskVal (m'.take q) * 2 ^ (k - q) + maskVal (m'.drop q) := by
      conv_lhs => rw [hm'_split]; rw [maskVal_append, List.length_drop, hm']
    have hdrop_lt : maskVal (m'.drop q) < 2 ^ (k - q) := by
      have := maskVal_lt (m'.drop q); simpa [List.length_drop, hm'] using this
    have hpow_pos : 0 < 2 ^ (k - q) := Nat.two_pow_pos _
    have hpow_half : 2 ^ (k - q - 1) ≤ 2 ^ (k - q) := Nat.pow_le_pow_right (by omega) (by omega)
    have hval_take : maskVal (m'.take q) = maskVal (mask.take q) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (maskVal (m'.take q) + 1) * 2 ^ (k - q) ≤ maskVal (mask.take q) * 2 ^ (k - q) :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (maskVal (mask.take q) + 1) * 2 ^ (k - q) ≤ maskVal (m'.take q) * 2 ^ (k - q) :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    have htake : m'.take q = mask.take q :=
      maskVal_inj (by simp [hlen, hm']) hval_take
    have hdrop_val : maskVal (m'.drop q) < 2 ^ (k - q - 1) := by rw [hm'_val, hval_take] at hhi; omega
    have hmq' : m'[q]'(by omega) = false := by
      rw [List.drop_eq_getElem_cons (by omega : q < m'.length)] at hdrop_val
      simp only [maskVal, List.length_drop, hm', show k - (q + 1) = k - q - 1 by omega] at hdrop_val
      cases hbit : m'[q]'(by omega)
      · rfl
      · rw [hbit] at hdrop_val; simp at hdrop_val
    exact ⟨htake, hmq'⟩
  unfold nextBoundedSubsetBits; dsimp only
  rw [padFalse_eq_self hlen]
  have hw_eq : (countTrue mask).length = maskWeight mask := rfl
  rw [unaryLt_eq, hw_eq, encNat_length]
  by_cases hlt_b : maskWeight mask < b
  · simp only [if_pos hlt_b, iteBits]
    have hlast := lastIdxBits_encNat (fun i_u => boolNot (nthBit mask i_u))
      (fun i => if h : i < k then !mask[i]'(by omega) else false) k (by
        intro i hi
        rw [nthBit_eq, encNat_length, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp only [hi, dite_true]; cases mask[i]'(by omega) <;> simp [boolNot])
    cases hfind : (List.range k).reverse.find? (fun i => if h : i < k then !mask[i]'(by omega) else false) with
    | none =>
      right
      rw [hfind] at hlast; rw [hlast]; simp only [unpackFst_packPair, iteBits, true_and]
      intro m' hm' hgt
      exfalso
      have hall_true : ∀ i (hi : i < k), mask[i]'(by omega) = true := by
        intro i hi
        have hmem : i ∈ (List.range k).reverse := by simp [hi]
        have := List.find?_eq_none.mp hfind i hmem
        simp only [hi, dite_true] at this
        cases h : mask[i]'(by omega) <;> simp [h] at this ⊢
      have hmask_all : mask = List.replicate k true :=
        List.eq_replicate_iff.mpr ⟨hlen, fun x hx => by
          rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
          exact hall_true j (by omega)⟩
      have hlt_m' := maskVal_lt m'
      rw [hm'] at hlt_m'; rw [hmask_all, maskVal_replicate_true] at hgt; omega
    | some q =>
      left
      rw [hfind] at hlast; rw [hlast]
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits]
      rcases range_reverse_find?_eq_some hfind with ⟨hq, hqp, hright⟩
      simp only [hq, dite_true, Bool.not_eq_true'] at hqp
      have hright_true : ∀ j, q < j → ∀ (hjk : j < k), mask[j]'(by omega) = true := by
        intro j hqj hjk
        have h1 := hright j hqj hjk; simp only [hjk, dite_true, Bool.not_eq_false'] at h1; exact h1
      obtain ⟨hnm_eq, hnm_len, hnm_val, hlt_val⟩ := hflip_spec q hq hqp
      refine ⟨buildRow (fun i_u => match iteBits (unaryLt i_u (encNat q)) (nthBit mask i_u) (iteBits (unaryEq i_u (encNat q)) [true] []) with | true :: _ => true | _ => false) (encNat k), rfl, hnm_len, ?_, hlt_val, ?_⟩
      · rw [hnm_eq, maskWeight_append, maskWeight_append, maskWeight_replicate_false]
        have htake_le : maskWeight (mask.take q) ≤ maskWeight mask := by
          conv_rhs => rw [← List.take_append_drop q mask]
          rw [maskWeight_append]; omega
        have h1 : maskWeight [true] = 1 := rfl
        omega
      · intro m' hm' hgt_m hlt_n
        exfalso
        have hdrop_all : mask.drop (q + 1) = List.replicate (k - q - 1) true := by
          apply List.ext_getElem (by simp [hlen]; omega)
          intro t ht1 ht2
          rw [List.getElem_drop, List.getElem_replicate]
          exact hright_true (q + 1 + t) (by omega) (by simp [hlen] at ht1; omega)
        have hm_split : mask = mask.take q ++ false :: mask.drop (q + 1) := by
          conv_lhs => rw [← List.take_append_drop q mask]
          rw [List.drop_eq_getElem_cons (by omega : q < mask.length), hqp]
        have hm_val : maskVal mask = maskVal (mask.take q) * 2 ^ (k - q) + (2 ^ (k - q - 1) - 1) := by
          conv_lhs => rw [hm_split]
          rw [maskVal_append, hdrop_all]
          simp only [List.length_cons, List.length_replicate, maskVal, Bool.false_eq_true, ite_false, zero_add,
            maskVal_replicate_true]
          have : k - q - 1 + 1 = k - q := by omega
          rw [this]
        have hpow_pos : 1 ≤ 2 ^ (k - q - 1) := Nat.one_le_two_pow
        rw [hnm_val] at hlt_n; omega
  · have hw_eq_b : maskWeight mask = b := by omega
    simp only [if_neg hlt_b, iteBits]
    have hlastP := lastIdxBits_encNat (fun i_u => nthBit mask i_u)
      (fun i => if h : i < k then mask[i]'(by omega) else false) k (by
        intro i hi
        rw [nthBit_eq, encNat_length, List.getElem?_eq_getElem (by omega), Option.getD_some]
        simp only [hi, dite_true]; cases mask[i]'(by omega) <;> simp)
    cases hfindP : (List.range k).reverse.find? (fun i => if h : i < k then mask[i]'(by omega) else false) with
    | none =>
      right
      rw [hfindP] at hlastP; rw [hlastP]; simp only [unpackFst_packPair, iteBits, true_and]
      intro m' hm' hgt
      have hmask_zero : mask = List.replicate k false := by
        apply List.ext_getElem (by simp [hlen])
        intro j hj1 hj2
        have hmem : j ∈ (List.range k).reverse := by simp [show j < k by omega]
        have := List.find?_eq_none.mp hfindP j hmem
        simp only [show j < k by omega, dite_true] at this
        simp; cases h : mask[j]'(by omega) <;> simp [h] at this ⊢
      have hb0 : b = 0 := by rw [← hw_eq_b, hmask_zero, maskWeight_replicate_false]
      rw [hb0]
      by_contra hle0
      have := maskVal_eq_zero_of_weight_zero (by omega : maskWeight m' = 0)
      rw [hmask_zero, maskVal_replicate_false, this] at hgt; omega
    | some p =>
      rw [hfindP] at hlastP; rw [hlastP]
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits]
      rcases range_reverse_find?_eq_some hfindP with ⟨hp, hpp, hrightP⟩
      simp only [hp, dite_true] at hpp
      have hright_false : ∀ j, p < j → ∀ (hjk : j < k), mask[j]'(by omega) = false := by
        intro j hpj hjk
        have := hrightP j hpj hjk; simp only [hjk, dite_true] at this; exact this
      have hlastQ := lastIdxBits_encNat (fun i_u => boolNot (nthBit mask i_u))
        (fun i => if h : i < p then !mask[i]'(by omega) else false) p (by
          intro i hi
          rw [nthBit_eq, encNat_length, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hi, dite_true]; cases mask[i]'(by omega) <;> simp [boolNot])
      cases hfindQ : (List.range p).reverse.find? (fun i => if h : i < p then !mask[i]'(by omega) else false) with
      | none =>
        right
        rw [hfindQ] at hlastQ; rw [hlastQ]; simp only [unpackFst_packPair, iteBits, true_and]
        intro m' hm' hgt
        have hall_left : ∀ j (hjp : j ≤ p), mask[j]'(by omega) = true := by
          intro j hjp
          by_cases hjeq : j = p
          · subst hjeq; exact hpp
          · have hmem : j ∈ (List.range p).reverse := by simp [show j < p by omega]
            have := List.find?_eq_none.mp hfindQ j hmem
            simp only [show j < p by omega, dite_true] at this
            cases h : mask[j]'(by omega) <;> simp [h] at this ⊢
        have hmask_eq : mask = List.replicate (p + 1) true ++ List.replicate (k - (p + 1)) false := by
          apply List.ext_getElem (by simp [hlen]; omega)
          intro j hj1 hj2
          by_cases hjp : j < p + 1
          · rw [List.getElem_append_left (by simp [hjp]), List.getElem_replicate]
            exact hall_left j (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            exact hright_false j (by omega) (by omega)
        have hb_eq : b = p + 1 := by
          rw [← hw_eq_b, hmask_eq, maskWeight_append, maskWeight_replicate_true, maskWeight_replicate_false, add_zero]
        have hmask_val : maskVal mask = (2 ^ (p + 1) - 1) * 2 ^ (k - (p + 1)) := by
          rw [hmask_eq, maskVal_append, maskVal_replicate_false, maskVal_replicate_true, List.length_replicate, add_zero]
        have hm'_split : m' = m'.take (p + 1) ++ m'.drop (p + 1) := (List.take_append_drop (p + 1) m').symm
        have hm'_val : maskVal m' = maskVal (m'.take (p + 1)) * 2 ^ (k - (p + 1)) + maskVal (m'.drop (p + 1)) := by
          conv_lhs => rw [hm'_split]; rw [maskVal_append, List.length_drop, hm']
        have htake_lt : maskVal (m'.take (p + 1)) < 2 ^ (p + 1) := by
          have := maskVal_lt (m'.take (p + 1))
          simpa [List.length_take_of_le (by omega : p + 1 ≤ m'.length)] using this
        have hdrop_lt : maskVal (m'.drop (p + 1)) < 2 ^ (k - (p + 1)) := by
          have := maskVal_lt (m'.drop (p + 1)); simpa [List.length_drop, hm'] using this
        have htake_val : maskVal (m'.take (p + 1)) = 2 ^ (p + 1) - 1 := by
          have hpow_pos : 0 < 2 ^ (k - (p + 1)) := Nat.two_pow_pos _
          by_contra hne
          have hle : maskVal (m'.take (p + 1)) + 1 ≤ 2 ^ (p + 1) - 1 := by omega
          have hmul := Nat.mul_le_mul_right (2 ^ (k - (p + 1))) hle
          nlinarith
        have htake_ones : m'.take (p + 1) = List.replicate (p + 1) true :=
          maskVal_inj (by simp [hm']; omega) (by rw [htake_val, maskVal_replicate_true])
        have hdrop_pos : 0 < maskVal (m'.drop (p + 1)) := by rw [hmask_val, hm'_val, htake_val] at hgt; omega
        have hdrop_w : 0 < maskWeight (m'.drop (p + 1)) := by
          by_contra h0
          have := maskVal_eq_zero_of_weight_zero (by omega : maskWeight (m'.drop (p + 1)) = 0)
          omega
        rw [hm'_split, maskWeight_append, htake_ones, maskWeight_replicate_true]; omega
      | some q =>
        left
        rw [hfindQ] at hlastQ; rw [hlastQ]
        simp only [unpackFst_packPair, unpackSnd_packPair, iteBits]
        rcases range_reverse_find?_eq_some hfindQ with ⟨hqp_lt, hmq, hrightQ⟩
        have hq : q < k := by omega
        simp only [hqp_lt, dite_true, Bool.not_eq_true'] at hmq
        have hmid_true : ∀ j, q < j → ∀ (hjp : j ≤ p), mask[j]'(by omega) = true := by
          intro j hqj hjp
          by_cases hjeq : j = p
          · subst hjeq; exact hpp
          · have := hrightQ j hqj (by omega)
            simp only [show j < p by omega, dite_true, Bool.not_eq_false'] at this; exact this
        have hmask_decomp : mask = (mask.take q ++ false :: List.replicate (p - q) true) ++ List.replicate (k - (p + 1)) false := by
          apply List.ext_getElem (by simp [hlen]; omega)
          intro j hj1 hj2
          by_cases h3 : j < p + 1
          · rw [List.getElem_append_left (by simp [hlen]; omega)]
            by_cases h1 : j < q
            · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
            · rw [List.getElem_append_right (by simp [hlen]; omega)]
              by_cases h2 : j = q
              · subst h2
                have hsub : j - (mask.take j).length = 0 := by
                  rw [List.length_take_of_le (by omega : j ≤ mask.length)]; omega
                simp only [hsub, List.getElem_cons_zero, hmq]
              · have hsub : j - (mask.take q).length = (j - q - 1) + 1 := by
                  rw [List.length_take_of_le (by omega : q ≤ mask.length)]; omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]
                exact hmid_true j (by omega) (by omega)
          · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_replicate]
            exact hright_false j (by omega) (by omega)
        obtain ⟨hnm_eq, hnm_len, hnm_val, hlt_val⟩ := hflip_spec q hq hmq
        refine ⟨buildRow (fun i_u => match iteBits (unaryLt i_u (encNat q)) (nthBit mask i_u) (iteBits (unaryEq i_u (encNat q)) [true] []) with | true :: _ => true | _ => false) (encNat k), rfl, hnm_len, ?_, hlt_val, ?_⟩
        · rw [hnm_eq, maskWeight_append, maskWeight_append, maskWeight_replicate_false]
          have hw_decomp : maskWeight mask = maskWeight (mask.take q) + (p - q) := by
            conv_lhs => rw [hmask_decomp]
            rw [maskWeight_append, maskWeight_append, maskWeight_replicate_false]
            have hcons : maskWeight (false :: List.replicate (p - q) true) = p - q :=
              maskWeight_replicate_true (p - q)
            omega
          have h1 : maskWeight [true] = 1 := rfl
          omega
        · intro m' hm' hgt_m hlt_n
          have hm_val_ge : maskVal (mask.take q) * 2 ^ (k - q) ≤ maskVal mask := by
            conv_rhs => rw [← List.take_append_drop q mask]
            rw [maskVal_append, List.length_drop, hlen]; omega
          have ⟨htake_q, hmq'⟩ := hprefix_eq q hq m' hm' (by omega) (by rw [hnm_val] at hlt_n; omega)
          have hm'_qsplit : m' = m'.take (p + 1) ++ m'.drop (p + 1) := (List.take_append_drop (p + 1) m').symm
          have hmask_psplit : mask.take (p + 1) = mask.take q ++ false :: List.replicate (p - q) true := by
            conv_lhs => rw [hmask_decomp]
            have hlen3 : (mask.take q ++ false :: List.replicate (p - q) true).length = p + 1 := by
              simp [hlen]; omega
            rw [List.take_append_of_le_length (by omega), show p + 1 = (mask.take q ++ false :: List.replicate (p - q) true).length from hlen3.symm, List.take_length]
          have hm'_take_decomp : m'.take (p + 1) = mask.take q ++ false :: (m'.drop (q + 1)).take (p - q) := by
            apply List.ext_getElem (by simp [hlen, hm']; omega)
            intro j hj1 hj2
            have hj : j < p + 1 := by simp [hm'] at hj1; omega
            rw [List.getElem_take]
            by_cases h1 : j < q
            · rw [List.getElem_append_left (by simp [hlen]; omega)]
              have heq_t : (m'.take q)[j]'(by simp [hm']; omega) = (mask.take q)[j]'(by simp [hlen]; omega) := by
                simp [htake_q]
              rw [← heq_t, List.getElem_take]
            · rw [List.getElem_append_right (by simp [hlen]; omega)]
              by_cases h2 : j = q
              · subst h2
                have hsub : j - (mask.take j).length = 0 := by
                  rw [List.length_take_of_le (by omega : j ≤ mask.length)]; omega
                simp only [hsub, List.getElem_cons_zero, hmq']
              · have hsub : j - (mask.take q).length = (j - q - 1) + 1 := by
                  rw [List.length_take_of_le (by omega : q ≤ mask.length)]; omega
                simp only [hsub, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
                congr 1; omega
          have hm_pval : maskVal mask = maskVal (mask.take (p + 1)) * 2 ^ (k - (p + 1)) := by
            conv_lhs => rw [hmask_decomp]
            rw [← hmask_psplit, maskVal_append, maskVal_replicate_false, List.length_replicate, add_zero]
          have hm'_pval : maskVal m' = maskVal (m'.take (p + 1)) * 2 ^ (k - (p + 1)) + maskVal (m'.drop (p + 1)) := by
            conv_lhs => rw [hm'_qsplit]; rw [maskVal_append, List.length_drop, hm']
          have hmid_val_le : maskVal ((m'.drop (q + 1)).take (p - q)) ≤ 2 ^ (p - q) - 1 := by
            have := maskVal_lt ((m'.drop (q + 1)).take (p - q))
            have hlen_mid : ((m'.drop (q + 1)).take (p - q)).length = p - q := by simp [hm']; omega
            rw [hlen_mid] at this; omega
          have htake_le : maskVal (m'.take (p + 1)) ≤ maskVal (mask.take (p + 1)) := by
            rw [hm'_take_decomp, hmask_psplit, maskVal_append, maskVal_append]
            simp only [List.length_cons, List.length_take_of_le (by simp [hm']; omega : p - q ≤ (m'.drop (q + 1)).length),
              List.length_replicate, maskVal, Bool.false_eq_true, ite_false, zero_add, maskVal_replicate_true]
            omega
          have hdrop_lt : maskVal (m'.drop (p + 1)) < 2 ^ (k - (p + 1)) := by
            have := maskVal_lt (m'.drop (p + 1)); simpa [List.length_drop, hm'] using this
          have htake_eq_val : maskVal (m'.take (p + 1)) = maskVal (mask.take (p + 1)) := by
            by_contra hne
            have hlt1 : maskVal (m'.take (p + 1)) + 1 ≤ maskVal (mask.take (p + 1)) := by omega
            have := Nat.mul_le_mul_right (2 ^ (k - (p + 1))) hlt1
            nlinarith
          have htake_eq : m'.take (p + 1) = mask.take (p + 1) :=
            maskVal_inj (by simp [hlen, hm']) htake_eq_val
          have hdrop_pos : 0 < maskVal (m'.drop (p + 1)) := by rw [hm_pval, hm'_pval, htake_eq_val] at hgt_m; omega
          have hdrop_w : 0 < maskWeight (m'.drop (p + 1)) := by
            by_contra h0
            have := maskVal_eq_zero_of_weight_zero (by omega : maskWeight (m'.drop (p + 1)) = 0)
            omega
          have hw_take_mask : maskWeight (mask.take (p + 1)) = b := by
            rw [← hw_eq_b]; conv_rhs => rw [hmask_decomp]
            rw [← hmask_psplit, maskWeight_append, maskWeight_replicate_false]; omega
          rw [hm'_qsplit, maskWeight_append, htake_eq, hw_take_mask]; omega

/-! ## 4. Complete Enumeration in Exact `choosePrefix k b` Steps -/

/-- Step function for bounded-subset iteration: `some mask ↦ next mask`. -/
def nextBoundedMaskOpt (k b : ℕ) (mask : List Bool) : Option (List Bool) :=
  let res := nextBoundedSubsetBits (encNat k) (encNat b) mask
  match unpackFst res with
  | true :: _ => some (unpackSnd res)
  | _ => none

/-- Collect the list of all masks visited starting from `cur` with fuel `t`. -/
def collectMasks (k b : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | t + 1, cur =>
    match nextBoundedMaskOpt k b cur with
    | none => [cur]
    | some nxt => cur :: collectMasks k b t nxt

/-- Cardinality of all `k`-bit masks of weight `≤ b` equals `choosePrefix k b`. -/
theorem card_subsets_le (k b : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ b)).card = choosePrefix k b := by
  induction b with
  | zero =>
    have h1 : (Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ 0)) = {∅} := by
      ext S; simp
    rw [h1, Finset.card_singleton]; rfl
  | succ b' ih =>
    have hdisj : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ b'))
        (Finset.univ.filter (fun S : Finset (Fin k) => S.card = b' + 1)) := by
      rw [Finset.disjoint_filter]; intro S _ h1 h2; omega
    have hunion : Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ b' + 1) =
        Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ b') ∪
        Finset.univ.filter (fun S : Finset (Fin k) => S.card = b' + 1) := by
      ext S; simp; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih]
    have hpow : Finset.univ.filter (fun S : Finset (Fin k) => S.card = b' + 1) =
        Finset.powersetCard (b' + 1) (Finset.univ : Finset (Fin k)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl

/-- Starting from `0^k`, `nextBoundedMaskOpt k b` visits every `Z : Finset (Fin k)`
with `Z.card ≤ b` in strictly increasing `maskVal` order and halts within
`choosePrefix k b` steps. -/
theorem boundedSubsetEnum_complete (k b : ℕ) :
    let init := List.replicate k false
    let seq := collectMasks k b (choosePrefix k b) init
    (∀ m ∈ seq, m.length = k ∧ maskWeight m ≤ b) ∧
    (∀ Z : Finset (Fin k), Z.card ≤ b → encMask k (fun i => decide (i ∈ Z)) ∈ seq) ∧
    seq.length = choosePrefix k b ∧
    (∀ hne : seq ≠ [], nextBoundedMaskOpt k b (seq.getLast hne) = none) := by
  -- The induction measure counts admissible masks whose encodings are at least the current mask.
  set validSet : Finset (Finset (Fin k)) := Finset.univ.filter (fun S => S.card ≤ b)
  let rem (v : ℕ) : Finset (Finset (Fin k)) :=
    validSet.filter (fun S => v ≤ maskVal (encMask k (fun i => decide (i ∈ S))))
  have hmain : ∀ (cnt : ℕ) (cur : List Bool),
      cur.length = k → maskWeight cur ≤ b → (rem (maskVal cur)).card = cnt →
      let seq := collectMasks k b cnt cur
      (∀ m ∈ seq, m.length = k ∧ maskWeight m ≤ b) ∧
      (∀ S ∈ rem (maskVal cur), encMask k (fun i => decide (i ∈ S)) ∈ seq) ∧
      seq.length = cnt ∧
      (∀ hne : seq ≠ [], nextBoundedMaskOpt k b (seq.getLast hne) = none) := by
    intro cnt
    induction cnt with
    | zero =>
      intro cur hlen hw hcard
      exfalso
      have hmem : maskToFinset k cur ∈ rem (maskVal cur) := by
        simp only [rem, validSet, Finset.mem_filter, Finset.mem_univ, true_and,
          encMask_maskToFinset hlen, le_rfl, and_true]
        rw [← maskWeight_eq_card_finset, encMask_maskToFinset hlen]; exact hw
      have hpos : 0 < (rem (maskVal cur)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    | succ c ih =>
      intro cur hlen hw hcard
      have hcur_mem : maskToFinset k cur ∈ rem (maskVal cur) := by
        simp only [rem, validSet, Finset.mem_filter, Finset.mem_univ, true_and,
          encMask_maskToFinset hlen, le_rfl, and_true]
        rw [← maskWeight_eq_card_finset, encMask_maskToFinset hlen]; exact hw
      rcases nextBoundedSubsetBits_spec hlen hw with
        ⟨nxt, hnxt_eq, hnxt_len, hnxt_w, hnxt_gt, hnxt_gap⟩ | ⟨hnone_eq, hnone_max⟩
      · have hopt : nextBoundedMaskOpt k b cur = some nxt := by
          unfold nextBoundedMaskOpt; rw [hnxt_eq]; simp
        have hrem_eq : rem (maskVal cur) = insert (maskToFinset k cur) (rem (maskVal nxt)) := by
          ext S
          simp only [rem, validSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hSc, hSval⟩
            by_cases heq : maskVal (encMask k (fun i => decide (i ∈ S))) = maskVal cur
            · left
              have hm_eq := maskVal_inj (by unfold encMask; rw [buildRow_length, encNat_length, hlen]) heq
              rw [← maskToFinset_encMask S, hm_eq]
            · right
              refine ⟨hSc, ?_⟩
              by_contra hlt
              have hgt_w := hnxt_gap (encMask k (fun i => decide (i ∈ S)))
                (by unfold encMask; rw [buildRow_length, encNat_length]) (by omega) (by omega)
              rw [maskWeight_eq_card_finset] at hgt_w; omega
          · rintro (rfl | ⟨hSc, hSval⟩)
            · rw [encMask_maskToFinset hlen]
              exact ⟨by rw [← maskWeight_eq_card_finset, encMask_maskToFinset hlen]; exact hw, le_rfl⟩
            · exact ⟨hSc, by omega⟩
        have hnotmem : maskToFinset k cur ∉ rem (maskVal nxt) := by
          simp only [rem, Finset.mem_filter, encMask_maskToFinset hlen]; omega
        have hcard_nxt : (rem (maskVal nxt)).card = c := by
          rw [hrem_eq, Finset.card_insert_of_notMem hnotmem] at hcard; omega
        have ih_res := ih nxt hnxt_len hnxt_w hcard_nxt
        have hseq_eq : collectMasks k b (c + 1) cur = cur :: collectMasks k b c nxt := by
          simp [collectMasks, hopt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m hm; rw [hseq_eq] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hlen, hw⟩
          · exact ih_res.1 m hm'
        · intro S hS; rw [hseq_eq]
          rw [hrem_eq, Finset.mem_insert] at hS
          rcases hS with rfl | hS'
          · rw [encMask_maskToFinset hlen]; simp
          · exact List.mem_cons_of_mem _ (ih_res.2.1 S hS')
        · rw [hseq_eq, List.length_cons, ih_res.2.2.1]
        · intro hne
          have hc_pos : 0 < c := by
            have hnxt_mem : maskToFinset k nxt ∈ rem (maskVal nxt) := by
              simp only [rem, validSet, Finset.mem_filter, Finset.mem_univ, true_and,
                encMask_maskToFinset hnxt_len, le_rfl, and_true]
              rw [← maskWeight_eq_card_finset, encMask_maskToFinset hnxt_len]; exact hnxt_w
            have := Finset.card_pos.mpr ⟨_, hnxt_mem⟩; omega
          have hne_tail : collectMasks k b c nxt ≠ [] := by
            intro h; have := ih_res.2.2.1; rw [h] at this; simp at this; omega
          have hlast : (collectMasks k b (c + 1) cur).getLast hne =
              (collectMasks k b c nxt).getLast hne_tail := by
            simp [hseq_eq, List.getLast_cons hne_tail]
          rw [hlast]; exact ih_res.2.2.2 hne_tail
      · have hopt : nextBoundedMaskOpt k b cur = none := by
          unfold nextBoundedMaskOpt; rw [hnone_eq]; simp
        have hrem_sing : rem (maskVal cur) = {maskToFinset k cur} := by
          ext S
          simp only [rem, validSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hSc, hSval⟩
            by_cases heq : maskVal (encMask k (fun i => decide (i ∈ S))) = maskVal cur
            · have hm_eq := maskVal_inj (by unfold encMask; rw [buildRow_length, encNat_length, hlen]) heq
              rw [← maskToFinset_encMask S, hm_eq]
            · exfalso
              have hgt_w := hnone_max (encMask k (fun i => decide (i ∈ S)))
                (by unfold encMask; rw [buildRow_length, encNat_length]) (by omega)
              rw [maskWeight_eq_card_finset] at hgt_w; omega
          · rintro rfl
            rw [encMask_maskToFinset hlen]
            exact ⟨by rw [← maskWeight_eq_card_finset, encMask_maskToFinset hlen]; exact hw, le_rfl⟩
        have hc0 : c = 0 := by rw [hrem_sing, Finset.card_singleton] at hcard; omega
        subst hc0
        have hseq_eq : collectMasks k b 1 cur = [cur] := by simp [collectMasks, hopt]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m hm; rw [hseq_eq] at hm; simp at hm; subst hm; exact ⟨hlen, hw⟩
        · intro S hS; rw [hrem_sing, Finset.mem_singleton] at hS; subst hS
          rw [hseq_eq, encMask_maskToFinset hlen]; simp
        · rw [hseq_eq]; rfl
        · intro hne
          have hlast : (collectMasks k b 1 cur).getLast hne = cur := by simp [hseq_eq]
          rw [hlast]; exact hopt
  have hinit_len : (List.replicate k false).length = k := List.length_replicate
  have hinit_w : maskWeight (List.replicate k false) ≤ b := by rw [maskWeight_replicate_false]; omega
  have hrem_init : rem (maskVal (List.replicate k false)) = validSet := by
    ext S; simp [rem, maskVal_replicate_false]
  have hcard_init : (rem (maskVal (List.replicate k false))).card = choosePrefix k b := by
    rw [hrem_init]; exact card_subsets_le k b
  have hres := hmain (choosePrefix k b) (List.replicate k false) hinit_len hinit_w hcard_init
  exact ⟨hres.1, fun Z hZ => hres.2.1 Z (by rw [hrem_init]; simp [validSet, hZ]), hres.2.2.1, hres.2.2.2⟩

end BoundedSubsetEnum
end MMN.RandomizedQuartic
