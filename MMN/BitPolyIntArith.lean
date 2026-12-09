/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyGraphRestore
import MMN.DualDeterminant
import MMN.BitPolyTactic

/-!
# Binary integer and dual-number arithmetic

Fixed-width representations, arithmetic operations and their value semantics.
-/
namespace MMN.RandomizedQuartic
namespace Binary
/-- Little-endian unsigned integer value of a bit list. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * value bs
end Binary

namespace BitPolyArith

open BitPolyAlgebra

private theorem word_value_lt_pow (xs : List Bool) : Binary.value xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [Binary.value]
  | cons b bs ih =>
    cases b <;> simp only [Binary.value, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem nthBit_eq_of_getElem (xs idx : List Bool) (h : idx.length < xs.length) :
    nthBit xs idx = if xs[idx.length]'h then [true] else [] := by
  unfold nthBit
  have hd : xs.drop idx.length = xs[idx.length]'h :: xs.drop (idx.length + 1) :=
    List.drop_eq_getElem_cons h
  rw [hd]
  cases xs[idx.length]'h <;> rfl

/-! ## Fixed-width padding and array slicing -/

/-- Pad or truncate `xs` with trailing `false` bits to exact length `w.length`. -/
def padFalse (w xs : List Bool) : List Bool :=
  (xs ++ List.replicate w.length false).take w.length

theorem padFalse_length (w xs : List Bool) : (padFalse w xs).length = w.length := by
  unfold padFalse
  rw [List.length_take, List.length_append, List.length_replicate]
  omega

private theorem value_append_replicate_false (xs : List Bool) (d : ℕ) :
    Binary.value (xs ++ List.replicate d false) = Binary.value xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ]; simp [Binary.value, ih]
  | cons b bs ih =>
    simp only [List.cons_append, Binary.value, ih]

theorem padFalse_value (w xs : List Bool) (h : xs.length ≤ w.length) :
    Binary.value (padFalse w xs) = Binary.value xs := by
  unfold padFalse
  have htake : (xs ++ List.replicate w.length false).take w.length =
      xs ++ List.replicate (w.length - xs.length) false := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_take]
      by_cases hi : i < xs.length
      · simp [List.getElem_append_left hi]
      · simp [List.getElem_append_right (Nat.le_of_not_lt hi)]
  rw [htake, value_append_replicate_false]

@[bitpoly] theorem padFalse_bitPoly {m : ℕ} {fw fx : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hx : BitPoly fx) :
    BitPoly (fun v => padFalse (fw v) (fx v)) := by
  have hrep : BitPoly (fun v => List.replicate (fw v).length false) := by
    have hcore : BitPoly (fun v : Fin 1 → List Bool => List.replicate (v 0).length false) := by
      have hrec : BitPoly (fun v : Fin 1 → List Bool =>
          recBits (fun _ : Fin 0 → List Bool => [])
            (fun w : Fin 2 → List Bool => false :: w 1)
            (fun w : Fin 2 → List Bool => false :: w 1)
            (v 0) (Fin.tail v)) := by
        apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0))
          (BitPoly.cons false (BitPoly.proj 1)) (BitPoly.cons false (BitPoly.proj 1))
        intro clock env
        have hEq : recBits (fun _ : Fin 0 → List Bool => [])
            (fun w : Fin 2 → List Bool => false :: w 1)
            (fun w : Fin 2 → List Bool => false :: w 1) clock env =
            List.replicate clock.length false := by
          induction clock with
          | nil => rfl
          | cons b bs ih =>
            cases b <;> (change false :: recBits _ _ _ bs env = _; rw [ih, List.length_cons, List.replicate_succ])
        rw [hEq, List.length_replicate]
        simp only [pow_one, one_mul]; omega
      refine hrec.of_eq fun v => ?_
      generalize v 0 = clock
      induction clock with
      | nil => rfl
      | cons b bs ih =>
        cases b <;> (change false :: recBits _ _ _ bs (Fin.tail v) = _; rw [ih, List.length_cons, List.replicate_succ])
    exact (BitPoly.comp1 hcore hw).of_eq fun _ => rfl
  exact BitPoly.take hw (BitPoly.append hx hrep)

/-- Extract the `idx.length`-th fixed-width `w.length` slice from flat array `arr`. -/
def sliceAt (w arr idx : List Bool) : List Bool :=
  (arr.drop (idx.length * w.length)).take w.length

@[bitpoly] theorem sliceAt_bitPoly {m : ℕ} {fw fa fi : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ha : BitPoly fa) (hi : BitPoly fi) :
    BitPoly (fun v => sliceAt (fw v) (fa v) (fi v)) := by
  have hoff := BitPoly.unaryMul hi hw
  have hdrop := BitPoly.drop hoff ha
  have htake := BitPoly.take hw hdrop
  refine htake.of_eq fun v => ?_
  simp only [sliceAt, List.length_replicate]

/-! ## Binary zero test and LSB-first unsigned addition -/

/-- Returns `[true]` iff all bits of `xs` are `false` (i.e., `Binary.value xs = 0`). -/
def binIsZero (xs : List Bool) : List Bool :=
  boolNot (countTrue xs)

theorem binIsZero_eq (xs : List Bool) :
    binIsZero xs = if Binary.value xs = 0 then [true] else [] := by
  have hzero : Binary.value xs = 0 ↔ xs.count true = 0 := by
    induction xs with
    | nil => simp [Binary.value]
    | cons b bs ih =>
      cases b <;> simp [Binary.value, List.count_cons, ih]
  unfold binIsZero
  have hlen : (countTrue xs).length = xs.count true := countTrue_length xs
  cases hc : countTrue xs with
  | nil =>
    rw [hc, List.length_nil] at hlen
    have hz : Binary.value xs = 0 := hzero.mpr hlen.symm
    simp [boolNot, hz]
  | cons b bs =>
    have hpos : 0 < xs.count true := by rw [← hlen, hc]; simp
    have hne : Binary.value xs ≠ 0 := fun h => by have := hzero.mp h; omega
    have hb : b = true := by
      -- Every element of countTrue is true
      have hall : ∀ l, ∀ x ∈ countTrue l, x = true := by
        intro l
        induction l with
        | nil => intro x hx; simp [countTrue] at hx
        | cons c cs ih =>
          intro x hx
          cases c with
          | false => exact ih x (by simpa [countTrue] using hx)
          | true =>
            simp only [countTrue, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rfl
            · exact ih x hx
      exact hall xs b (by rw [hc]; simp)
    subst hb
    simp [boolNot, hne]

@[bitpoly] theorem binIsZero_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool} (hx : BitPoly fx) :
    BitPoly (fun v => binIsZero (fx v)) := by bitpoly

/-- Ripple-carry addition on the first `cl.length` bits of `xs` and `ys`,
returning `packPair carry sumBits` (in reverse order during recursion). -/
def binAddAux (xs ys : List Bool) : List Bool → List Bool
  | [] => packPair [] []
  | _ :: cs =>
    let st := binAddAux xs ys cs
    let carry := unpackFst st
    let acc := unpackSnd st
    let a := nthBit xs cs
    let b := nthBit ys cs
    let cBit : Bool := match carry with | true :: _ => true | _ => false
    let aBit : Bool := match a with | true :: _ => true | _ => false
    let bBit : Bool := match b with | true :: _ => true | _ => false
    let sumBit : Bool := xor (xor aBit bBit) cBit
    let nextCarry : Bool := (aBit && bBit) || (cBit && (aBit || bBit))
    packPair (if nextCarry then [true] else []) (sumBit :: acc)

/-- Full LSB-first binary addition of `xs` and `ys`, returning a list of length
`max xs.length ys.length + 1` (or `w.length + 1` when called with `w`). -/
def binAddWithClock (w xs ys : List Bool) : List Bool :=
  let st := binAddAux xs ys w
  let carry := unpackFst st
  let acc := unpackSnd st
  let cBit : Bool := match carry with | true :: _ => true | _ => false
  (cBit :: acc).reverse

private theorem binAddAux_spec (xs ys cl : List Bool) :
    let st := binAddAux xs ys cl
    let carry := match unpackFst st with | true :: _ => true | _ => false
    let acc := unpackSnd st
    acc.length = cl.length ∧
    Binary.value acc.reverse + 2 ^ cl.length * carry.toNat =
      Binary.value (xs.take cl.length) + Binary.value (ys.take cl.length) := by
  induction cl with
  | nil =>
    simp [binAddAux, Binary.value]
  | cons _ cs ih =>
    rcases ih with ⟨hlen, hval⟩
    dsimp only [binAddAux]
    simp only [unpackFst_packPair, unpackSnd_packPair, List.length_cons, List.reverse_cons]
    have hval_app : ∀ (l : List Bool) (d : Bool),
        Binary.value (l ++ [d]) = Binary.value l + 2 ^ l.length * d.toNat := by
      intro l d
      induction l with
      | nil => simp [Binary.value]
      | cons a as ihl =>
        simp only [List.cons_append, Binary.value, ihl, List.length_cons, pow_succ]
        ring
    have htake_step : ∀ (l : List Bool) (k : ℕ),
        Binary.value (l.take (k + 1)) = Binary.value (l.take k) + 2 ^ k * (l[k]?.getD false).toNat := by
      intro l k
      by_cases hk : k < l.length
      · have ht : l.take (k + 1) = l.take k ++ [l[k]'hk] := List.take_succ_eq_append_getElem hk
        rw [ht, hval_app, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
          List.getElem?_eq_getElem hk, Option.getD_some]
      · have hge : l.length ≤ k := Nat.le_of_not_lt hk
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
          List.getElem?_eq_none hge, Option.getD_none]
        simp
    have hxa : (match nthBit xs cs with | true :: _ => true | _ => false) = xs[cs.length]?.getD false := by
      unfold nthBit
      by_cases hk : cs.length < xs.length
      · rw [List.drop_eq_getElem_cons hk, List.getElem?_eq_getElem hk, Option.getD_some]
        cases xs[cs.length]'hk <;> rfl
      · have hge : xs.length ≤ cs.length := Nat.le_of_not_lt hk
        rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge, Option.getD_none]
    have hyb : (match nthBit ys cs with | true :: _ => true | _ => false) = ys[cs.length]?.getD false := by
      unfold nthBit
      by_cases hk : cs.length < ys.length
      · rw [List.drop_eq_getElem_cons hk, List.getElem?_eq_getElem hk, Option.getD_some]
        cases ys[cs.length]'hk <;> rfl
      · have hge : ys.length ≤ cs.length := Nat.le_of_not_lt hk
        rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge, Option.getD_none]
    refine ⟨by omega, ?_⟩
    rw [hval_app, List.length_reverse, hlen, htake_step xs cs.length, htake_step ys cs.length,
      hxa, hyb, pow_succ]
    generalize (match unpackFst (binAddAux xs ys cs) with | true :: _ => true | _ => false) = c at hval ⊢
    generalize xs[cs.length]?.getD false = a
    generalize ys[cs.length]?.getD false = b
    have hcar : ∀ p : Bool, (match (if p then [true] else []) with | true :: _ => true | _ => false) = p := fun p => by cases p <;> rfl
    rw [hcar]
    cases a <;> cases b <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.xor_false, Bool.xor_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true, mul_zero, mul_one, add_zero, zero_add] at hval ⊢ <;> linarith

theorem binAddWithClock_length (w xs ys : List Bool) :
    (binAddWithClock w xs ys).length = w.length + 1 := by
  unfold binAddWithClock
  have h := (binAddAux_spec xs ys w).1
  simp [h]

theorem binAddWithClock_value (w xs ys : List Bool)
    (hx : xs.length ≤ w.length) (hy : ys.length ≤ w.length) :
    Binary.value (binAddWithClock w xs ys) = Binary.value xs + Binary.value ys := by
  unfold binAddWithClock
  rcases binAddAux_spec xs ys w with ⟨hlen, hval⟩
  rw [List.take_of_length_le hx, List.take_of_length_le hy] at hval
  have hval_app : ∀ (l : List Bool) (d : Bool),
      Binary.value (l ++ [d]) = Binary.value l + 2 ^ l.length * d.toNat := by
    intro l d
    induction l with
    | nil => simp [Binary.value]
    | cons a as ihl =>
      simp only [List.cons_append, Binary.value, ihl, List.length_cons, pow_succ]
      ring
  rw [List.reverse_cons, hval_app, List.length_reverse, hlen]
  exact hval

@[bitpoly] theorem binAddWithClock_bitPoly {m : ℕ} {fw fx fy : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binAddWithClock (fw v) (fx v) (fy v)) := by
  have hstep : BitPoly (fun u : Fin 4 → List Bool =>
      let carry := unpackFst (u 1)
      let acc := unpackSnd (u 1)
      let a := nthBit (u 2) (u 0)
      let b := nthBit (u 3) (u 0)
      let cBit : Bool := match carry with | true :: _ => true | _ => false
      let aBit : Bool := match a with | true :: _ => true | _ => false
      let bBit : Bool := match b with | true :: _ => true | _ => false
      let sumBit : Bool := xor (xor aBit bBit) cBit
      let nextCarry : Bool := (aBit && bBit) || (cBit && (aBit || bBit))
      packPair (if nextCarry then [true] else []) (sumBit :: acc)) := by
    have hc := BitPoly.unpackFst (BitPoly.proj (m := 4) 1)
    have hacc := BitPoly.unpackSnd (BitPoly.proj (m := 4) 1)
    have ha := BitPoly.nthBit (BitPoly.proj (m := 4) 2) (BitPoly.proj (m := 4) 0)
    have hb := BitPoly.nthBit (BitPoly.proj (m := 4) 3) (BitPoly.proj (m := 4) 0)
    have hsum_b (aBit bBit cBit : Bool) : BitPoly (fun u : Fin 4 → List Bool =>
        packPair (if ((aBit && bBit) || (cBit && (aBit || bBit))) then [true] else [])
          (xor (xor aBit bBit) cBit :: unpackSnd (u 1))) :=
      BitPoly.packPair (BitPoly.const _) (BitPoly.cons _ hacc)
    have hinner (aBit bBit : Bool) :=
      BitPoly.cond hc (hsum_b aBit bBit false) (hsum_b aBit bBit false) (hsum_b aBit bBit true)
    have hmid (aBit : Bool) :=
      BitPoly.cond hb (hinner aBit false) (hinner aBit false) (hinner aBit true)
    have houter :=
      BitPoly.cond ha (hmid false) (hmid false) (hmid true)
    refine houter.of_eq fun u => ?_
    dsimp only
    cases nthBit (u 2) (u 0) with
    | nil =>
      cases nthBit (u 3) (u 0) with
      | nil => cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
      | cons b _ => cases b <;> cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
    | cons a _ =>
      cases a <;>
        (cases nthBit (u 3) (u 0) with
         | nil => cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
         | cons b _ => cases b <;> cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl)
  have hrec : BitPoly (fun u : Fin 3 → List Bool =>
      recBits (fun _ : Fin 2 → List Bool => packPair [] [])
        (fun w : Fin 4 → List Bool =>
          let carry := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let cBit : Bool := match carry with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((aBit && bBit) || (cBit && (aBit || bBit))) then [true] else [])
            (xor (xor aBit bBit) cBit :: acc))
        (fun w : Fin 4 → List Bool =>
          let carry := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let cBit : Bool := match carry with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((aBit && bBit) || (cBit && (aBit || bBit))) then [true] else [])
            (xor (xor aBit bBit) cBit :: acc))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 4 1 (BitPoly.const (packPair [] [])) hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun _ : Fin 2 → List Bool => packPair [] [])
        (fun w : Fin 4 → List Bool =>
          let carry := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let cBit : Bool := match carry with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((aBit && bBit) || (cBit && (aBit || bBit))) then [true] else [])
            (xor (xor aBit bBit) cBit :: acc))
        (fun w : Fin 4 → List Bool =>
          let carry := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let cBit : Bool := match carry with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((aBit && bBit) || (cBit && (aBit || bBit))) then [true] else [])
            (xor (xor aBit bBit) cBit :: acc))
        cl env = binAddAux (env 0) (env 1) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock]
    cases clock with
    | nil => simp [binAddAux, packPair_length]; omega
    | cons _ cs =>
      have hlen := (binAddAux_spec (env 0) (env 1) cs).1
      unfold binAddAux
      simp only [packPair_length, List.length_cons]
      have hc : (if (((match nthBit (env 0) cs with | true :: _ => true | _ => false) &&
          (match nthBit (env 1) cs with | true :: _ => true | _ => false)) ||
          ((match unpackFst (binAddAux (env 0) (env 1) cs) with | true :: _ => true | _ => false) &&
          ((match nthBit (env 0) cs with | true :: _ => true | _ => false) ||
          (match nthBit (env 1) cs with | true :: _ => true | _ => false)))) = true
          then [true] else []).length ≤ 1 := by split_ifs <;> simp
      simp only [pow_one]
      omega
  have hcomp : BitPoly (fun v : Fin m → List Bool => binAddAux (fx v) (fy v) (fw v)) := by
    refine (BitPoly.comp hrec (hs := fun (i : Fin 3) v => match i with | 0 => fw v | 1 => fx v | 2 => fy v) ?_).of_eq fun v => ?_
    · intro i; fin_cases i
      · exact hw
      · exact hx
      · exact hy
    · have htail : Fin.tail (fun i : Fin 3 => match i with | 0 => fw v | 1 => fx v | 2 => fy v) =
          ![fx v, fy v] := by funext j; fin_cases j <;> rfl
      rw [htail]
      generalize fw v = clock
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
  have hcar := BitPoly.unpackFst hcomp
  have hacc := BitPoly.unpackSnd hcomp
  have hfin := BitPoly.reverse (BitPoly.cond hcar (BitPoly.cons false hacc) (BitPoly.cons false hacc) (BitPoly.cons true hacc))
  refine hfin.of_eq fun v => ?_
  unfold binAddWithClock
  dsimp only
  cases unpackFst (binAddAux (fx v) (fy v) (fw v)) with
  | nil => rfl
  | cons c _ => cases c <;> rfl

/-- Standard binary addition `xs + ys` using clock `xs ++ ys`. -/
def binAdd (xs ys : List Bool) : List Bool :=
  binAddWithClock (xs ++ ys) xs ys

theorem binAdd_value (xs ys : List Bool) :
    Binary.value (binAdd xs ys) = Binary.value xs + Binary.value ys :=
  binAddWithClock_value (xs ++ ys) xs ys (by simp) (by simp)

@[bitpoly] theorem binAdd_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binAdd (fx v) (fy v)) := by bitpoly

/-! ## LSB-first unsigned subtraction with borrow -/

/-- Ripple-borrow subtraction `xs - ys` on the first `cl.length` bits,
returning `packPair borrow diffBits` (accumulated in reverse). -/
def binSubAux (xs ys : List Bool) : List Bool → List Bool
  | [] => packPair [] []
  | _ :: cs =>
    let st := binSubAux xs ys cs
    let borrow := unpackFst st
    let acc := unpackSnd st
    let a := nthBit xs cs
    let b := nthBit ys cs
    let bwBit : Bool := match borrow with | true :: _ => true | _ => false
    let aBit : Bool := match a with | true :: _ => true | _ => false
    let bBit : Bool := match b with | true :: _ => true | _ => false
    let diffBit : Bool := xor (xor aBit bBit) bwBit
    let nextBorrow : Bool := (!aBit && (bBit || bwBit)) || (bBit && bwBit)
    packPair (if nextBorrow then [true] else []) (diffBit :: acc)

private theorem binSubAux_spec (xs ys cl : List Bool) :
    let st := binSubAux xs ys cl
    let bw := match unpackFst st with | true :: _ => true | _ => false
    let acc := unpackSnd st
    acc.length = cl.length ∧
    Binary.value acc.reverse + Binary.value (ys.take cl.length) =
      Binary.value (xs.take cl.length) + 2 ^ cl.length * bw.toNat := by
  induction cl with
  | nil => simp [binSubAux, Binary.value]
  | cons _ cs ih =>
    rcases ih with ⟨hlen, hval⟩
    dsimp only [binSubAux]
    simp only [unpackFst_packPair, unpackSnd_packPair, List.length_cons, List.reverse_cons]
    have hval_app : ∀ (l : List Bool) (d : Bool),
        Binary.value (l ++ [d]) = Binary.value l + 2 ^ l.length * d.toNat := by
      intro l d
      induction l with
      | nil => simp [Binary.value]
      | cons a as ihl =>
        simp only [List.cons_append, Binary.value, ihl, List.length_cons, pow_succ]
        ring
    have htake_step : ∀ (l : List Bool) (k : ℕ),
        Binary.value (l.take (k + 1)) = Binary.value (l.take k) + 2 ^ k * (l[k]?.getD false).toNat := by
      intro l k
      by_cases hk : k < l.length
      · have ht : l.take (k + 1) = l.take k ++ [l[k]'hk] := List.take_succ_eq_append_getElem hk
        rw [ht, hval_app, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
          List.getElem?_eq_getElem hk, Option.getD_some]
      · have hge : l.length ≤ k := Nat.le_of_not_lt hk
        rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
          List.getElem?_eq_none hge, Option.getD_none]
        simp
    have hxa : (match nthBit xs cs with | true :: _ => true | _ => false) = xs[cs.length]?.getD false := by
      unfold nthBit
      by_cases hk : cs.length < xs.length
      · rw [List.drop_eq_getElem_cons hk, List.getElem?_eq_getElem hk, Option.getD_some]
        cases xs[cs.length]'hk <;> rfl
      · have hge : xs.length ≤ cs.length := Nat.le_of_not_lt hk
        rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge, Option.getD_none]
    have hyb : (match nthBit ys cs with | true :: _ => true | _ => false) = ys[cs.length]?.getD false := by
      unfold nthBit
      by_cases hk : cs.length < ys.length
      · rw [List.drop_eq_getElem_cons hk, List.getElem?_eq_getElem hk, Option.getD_some]
        cases ys[cs.length]'hk <;> rfl
      · have hge : ys.length ≤ cs.length := Nat.le_of_not_lt hk
        rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge, Option.getD_none]
    refine ⟨by omega, ?_⟩
    rw [hval_app, List.length_reverse, hlen, htake_step xs cs.length, htake_step ys cs.length,
      hxa, hyb, pow_succ]
    generalize (match unpackFst (binSubAux xs ys cs) with | true :: _ => true | _ => false) = c at hval ⊢
    generalize xs[cs.length]?.getD false = a
    generalize ys[cs.length]?.getD false = b
    have hcar : ∀ p : Bool, (match (if p then [true] else []) with | true :: _ => true | _ => false) = p := fun p => by cases p <;> rfl
    rw [hcar]
    cases a <;> cases b <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.xor_false, Bool.xor_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true, mul_zero, mul_one, add_zero, zero_add] at hval ⊢ <;> linarith

/-- Returns `[true]` iff `Binary.value xs < Binary.value ys`. -/
def binLt (xs ys : List Bool) : List Bool :=
  unpackFst (binSubAux xs ys (xs ++ ys))

/-- Truncated unsigned difference `xs - ys` (exact when `Binary.value ys ≤ Binary.value xs`). -/
def binSub (xs ys : List Bool) : List Bool :=
  (unpackSnd (binSubAux xs ys (xs ++ ys))).reverse

theorem binLt_eq (xs ys : List Bool) :
    binLt xs ys = if Binary.value xs < Binary.value ys then [true] else [] := by
  unfold binLt
  rcases binSubAux_spec xs ys (xs ++ ys) with ⟨hlen, hval⟩
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hval
  have hlt_pow : Binary.value (unpackSnd (binSubAux xs ys (xs ++ ys))).reverse < 2 ^ (xs ++ ys).length := by
    have h := word_value_lt_pow (unpackSnd (binSubAux xs ys (xs ++ ys))).reverse
    rwa [List.length_reverse, hlen] at h
  have hval_xs : Binary.value xs < 2 ^ (xs ++ ys).length :=
    (word_value_lt_pow xs).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
  have hval_ys : Binary.value ys < 2 ^ (xs ++ ys).length :=
    (word_value_lt_pow ys).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
  have hbw_form : unpackFst (binSubAux xs ys (xs ++ ys)) = [] ∨
      unpackFst (binSubAux xs ys (xs ++ ys)) = [true] := by
    cases hcl : xs ++ ys with
    | nil => left; simp [binSubAux]
    | cons _ cs =>
      unfold binSubAux
      simp only [unpackFst_packPair]
      split_ifs <;> simp
  rcases hbw_form with h0 | h1
  · rw [h0] at hval ⊢
    simp only [Bool.toNat_false, mul_zero, add_zero] at hval
    have hge : ¬ Binary.value xs < Binary.value ys := by omega
    rw [if_neg hge]
  · rw [h1] at hval ⊢
    simp only [Bool.toNat_true, mul_one] at hval
    have hlt : Binary.value xs < Binary.value ys := by omega
    rw [if_pos hlt]

theorem binSub_value (xs ys : List Bool) (h : Binary.value ys ≤ Binary.value xs) :
    Binary.value (binSub xs ys) = Binary.value xs - Binary.value ys := by
  unfold binSub
  rcases binSubAux_spec xs ys (xs ++ ys) with ⟨_, hval⟩
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hval
  have hlt := binLt_eq xs ys
  unfold binLt at hlt
  have hnot : ¬ Binary.value xs < Binary.value ys := Nat.not_lt.mpr h
  rw [if_neg hnot] at hlt
  rw [hlt] at hval
  simp only [Bool.toNat_false, mul_zero, add_zero] at hval
  omega

@[bitpoly] theorem binSubAux_bitPoly {m : ℕ} {fw fx fy : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binSubAux (fx v) (fy v) (fw v)) := by
  have hstep : BitPoly (fun u : Fin 4 → List Bool =>
      let bw := unpackFst (u 1)
      let acc := unpackSnd (u 1)
      let a := nthBit (u 2) (u 0)
      let b := nthBit (u 3) (u 0)
      let bwBit : Bool := match bw with | true :: _ => true | _ => false
      let aBit : Bool := match a with | true :: _ => true | _ => false
      let bBit : Bool := match b with | true :: _ => true | _ => false
      let diffBit : Bool := xor (xor aBit bBit) bwBit
      let nextBw : Bool := (!aBit && (bBit || bwBit)) || (bBit && bwBit)
      packPair (if nextBw then [true] else []) (diffBit :: acc)) := by
    have hc := BitPoly.unpackFst (BitPoly.proj (m := 4) 1)
    have hacc := BitPoly.unpackSnd (BitPoly.proj (m := 4) 1)
    have ha := BitPoly.nthBit (BitPoly.proj (m := 4) 2) (BitPoly.proj (m := 4) 0)
    have hb := BitPoly.nthBit (BitPoly.proj (m := 4) 3) (BitPoly.proj (m := 4) 0)
    have hsub_b (aBit bBit bwBit : Bool) : BitPoly (fun u : Fin 4 → List Bool =>
        packPair (if ((!aBit && (bBit || bwBit)) || (bBit && bwBit)) then [true] else [])
          (xor (xor aBit bBit) bwBit :: unpackSnd (u 1))) :=
      BitPoly.packPair (BitPoly.const _) (BitPoly.cons _ hacc)
    have hinner (aBit bBit : Bool) :=
      BitPoly.cond hc (hsub_b aBit bBit false) (hsub_b aBit bBit false) (hsub_b aBit bBit true)
    have hmid (aBit : Bool) :=
      BitPoly.cond hb (hinner aBit false) (hinner aBit false) (hinner aBit true)
    have houter :=
      BitPoly.cond ha (hmid false) (hmid false) (hmid true)
    refine houter.of_eq fun u => ?_
    dsimp only
    cases nthBit (u 2) (u 0) with
    | nil =>
      cases nthBit (u 3) (u 0) with
      | nil => cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
      | cons b _ => cases b <;> cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
    | cons a _ =>
      cases a <;>
        (cases nthBit (u 3) (u 0) with
         | nil => cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl
         | cons b _ => cases b <;> cases unpackFst (u 1) with | nil => rfl | cons c _ => cases c <;> rfl)
  have hrec : BitPoly (fun u : Fin 3 → List Bool =>
      recBits (fun _ : Fin 2 → List Bool => packPair [] [])
        (fun w : Fin 4 → List Bool =>
          let bw := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let bwBit : Bool := match bw with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((!aBit && (bBit || bwBit)) || (bBit && bwBit)) then [true] else [])
            (xor (xor aBit bBit) bwBit :: acc))
        (fun w : Fin 4 → List Bool =>
          let bw := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let bwBit : Bool := match bw with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((!aBit && (bBit || bwBit)) || (bBit && bwBit)) then [true] else [])
            (xor (xor aBit bBit) bwBit :: acc))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 4 1 (BitPoly.const (packPair [] [])) hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun _ : Fin 2 → List Bool => packPair [] [])
        (fun w : Fin 4 → List Bool =>
          let bw := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let bwBit : Bool := match bw with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((!aBit && (bBit || bwBit)) || (bBit && bwBit)) then [true] else [])
            (xor (xor aBit bBit) bwBit :: acc))
        (fun w : Fin 4 → List Bool =>
          let bw := unpackFst (w 1)
          let acc := unpackSnd (w 1)
          let a := nthBit (w 2) (w 0)
          let b := nthBit (w 3) (w 0)
          let bwBit : Bool := match bw with | true :: _ => true | _ => false
          let aBit : Bool := match a with | true :: _ => true | _ => false
          let bBit : Bool := match b with | true :: _ => true | _ => false
          packPair (if ((!aBit && (bBit || bwBit)) || (bBit && bwBit)) then [true] else [])
            (xor (xor aBit bBit) bwBit :: acc))
        cl env = binSubAux (env 0) (env 1) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock]
    cases clock with
    | nil => simp [binSubAux, packPair_length]; omega
    | cons _ cs =>
      have hlen := (binSubAux_spec (env 0) (env 1) cs).1
      unfold binSubAux
      simp only [packPair_length, List.length_cons]
      have hc : (if ((! (match nthBit (env 0) cs with | true :: _ => true | _ => false) &&
          ((match nthBit (env 1) cs with | true :: _ => true | _ => false) ||
           (match unpackFst (binSubAux (env 0) (env 1) cs) with | true :: _ => true | _ => false))) ||
          ((match nthBit (env 1) cs with | true :: _ => true | _ => false) &&
           (match unpackFst (binSubAux (env 0) (env 1) cs) with | true :: _ => true | _ => false))) = true
          then [true] else []).length ≤ 1 := by split_ifs <;> simp
      simp only [pow_one]
      omega
  refine (BitPoly.comp hrec (hs := fun (i : Fin 3) v => match i with | 0 => fw v | 1 => fx v | 2 => fy v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hw
    · exact hx
    · exact hy
  · have htail : Fin.tail (fun i : Fin 3 => match i with | 0 => fw v | 1 => fx v | 2 => fy v) =
        ![fx v, fy v] := by funext j; fin_cases j <;> rfl
    rw [htail]
    generalize fw v = clock
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;> (unfold recBits; rw [ih]; rfl)

@[bitpoly] theorem binLt_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binLt (fx v) (fy v)) := by bitpoly

@[bitpoly] theorem binSub_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binSub (fx v) (fy v)) := by bitpoly

/-! ## LSB-first unsigned multiplication (`binMul`) -/

/-- Shift-and-add multiplication of `xs` and `ys`, returning a fixed-width
result of length `xs.length + ys.length + 1`. -/
def binMulAux (xs ys : List Bool) : List Bool → List Bool
  | [] => List.replicate (xs.length + ys.length + 1) false
  | _ :: cs =>
    let acc := binMulAux xs ys cs
    match nthBit xs cs with
    | true :: _ =>
      let shifted := List.replicate cs.length false ++ ys
      (binAddWithClock (xs ++ ys) acc shifted).take (xs.length + ys.length + 1)
    | _ => acc

def binMul (xs ys : List Bool) : List Bool :=
  binMulAux xs ys xs

private theorem value_replicate_false_append (k : ℕ) (ys : List Bool) :
    Binary.value (List.replicate k false ++ ys) = 2 ^ k * Binary.value ys := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, Binary.value, ih, pow_succ]
    simp; ring

private theorem binMulAux_spec (xs ys cl : List Bool) (hcl : cl.length ≤ xs.length) :
    (binMulAux xs ys cl).length = xs.length + ys.length + 1 ∧
    Binary.value (binMulAux xs ys cl) = Binary.value (xs.take cl.length) * Binary.value ys := by
  induction cl with
  | nil =>
    refine ⟨List.length_replicate, ?_⟩
    have h0 := value_append_replicate_false [] (xs.length + ys.length + 1)
    simpa [binMulAux, Binary.value] using h0
  | cons _ cs ih =>
    have hcs : cs.length < xs.length := by simp only [List.length_cons] at hcl; omega
    rcases ih (Nat.le_of_lt hcs) with ⟨hlen, hval⟩
    have htake : xs.take (cs.length + 1) = xs.take cs.length ++ [xs[cs.length]'hcs] :=
      List.take_succ_eq_append_getElem hcs
    have hval_app : ∀ (l : List Bool) (d : Bool),
        Binary.value (l ++ [d]) = Binary.value l + 2 ^ l.length * d.toNat := by
      intro l d
      induction l with
      | nil => simp [Binary.value]
      | cons a as ihl =>
        simp only [List.cons_append, Binary.value, ihl, List.length_cons, pow_succ]
        ring
    have hxs_step : Binary.value (xs.take (cs.length + 1)) =
        Binary.value (xs.take cs.length) + 2 ^ cs.length * (xs[cs.length]'hcs).toNat := by
      rw [htake, hval_app, List.length_take, Nat.min_eq_left (Nat.le_of_lt hcs)]
    have hnb : nthBit xs cs = if xs[cs.length]'hcs then [true] else [] :=
      nthBit_eq_of_getElem xs cs hcs
    dsimp only [binMulAux]
    rw [hnb]
    cases hxbit : xs[cs.length]'hcs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, hxs_step, hxbit,
        Bool.toNat_false, mul_zero, add_zero]
      exact ⟨hlen, hval⟩
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hsh_len : (List.replicate cs.length false ++ ys).length ≤ (xs ++ ys).length := by
        simp; omega
      have hsum_val : Binary.value (binAddWithClock (xs ++ ys) (binMulAux xs ys cs)
          (List.replicate cs.length false ++ ys)) =
          Binary.value (xs.take (cs.length + 1)) * Binary.value ys := by
        -- The accumulator has one padding bit; the value bound forces that bit to be false.
        have hlt_acc : Binary.value (binMulAux xs ys cs) < 2 ^ (xs.length + ys.length) := by
          rw [hval]
          have h1 : Binary.value (xs.take cs.length) < 2 ^ xs.length :=
            (word_value_lt_pow _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
          have h2 : Binary.value ys < 2 ^ ys.length := word_value_lt_pow ys
          rw [pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
        -- Truncating the padding bit preserves the accumulator's value.
        have htake_acc : Binary.value ((binMulAux xs ys cs).take (xs ++ ys).length) =
            Binary.value (binMulAux xs ys cs) := by
          have hsplit : binMulAux xs ys cs =
              (binMulAux xs ys cs).take (xs ++ ys).length ++
              [(binMulAux xs ys cs)[(xs ++ ys).length]'(by simp [hlen])] := by
            have h1 := List.take_succ_eq_append_getElem (l := binMulAux xs ys cs)
              (i := (xs ++ ys).length) (by simp [hlen])
            have h2 : (binMulAux xs ys cs).take ((xs ++ ys).length + 1) = binMulAux xs ys cs :=
              List.take_of_length_le (by simp [hlen])
            rwa [h2] at h1
          have htop_false : (binMulAux xs ys cs)[(xs ++ ys).length]'(by simp [hlen]) = false := by
            by_contra hne
            have ht : (binMulAux xs ys cs)[(xs ++ ys).length]'(by simp [hlen]) = true := by
              cases h : (binMulAux xs ys cs)[(xs ++ ys).length]'(by simp [hlen])
              · exact absurd h hne
              · rfl
            have hv := congrArg Binary.value hsplit
            rw [hval_app, ht, Bool.toNat_true, mul_one, List.length_take,
              Nat.min_eq_left (by simp [hlen]), List.length_append] at hv
            omega
          have hv := congrArg Binary.value hsplit
          rw [hval_app, htop_false, Bool.toNat_false, mul_zero, add_zero] at hv
          exact hv.symm
        unfold binAddWithClock
        rcases binAddAux_spec (binMulAux xs ys cs) (List.replicate cs.length false ++ ys) (xs ++ ys) with ⟨hl2, hv2⟩
        rw [List.reverse_cons, hval_app, List.length_reverse, hl2, hv2, htake_acc,
          List.take_of_length_le hsh_len, hval, value_replicate_false_append, hxs_step, hxbit]
        simp only [Bool.toNat_true, mul_one]
        ring
      have hadd_len : (binAddWithClock (xs ++ ys) (binMulAux xs ys cs)
          (List.replicate cs.length false ++ ys)).length = xs.length + ys.length + 1 := by
        rw [binAddWithClock_length, List.length_append]
      rw [List.take_of_length_le (by omega)]
      exact ⟨hadd_len, hsum_val⟩

theorem binMul_value (xs ys : List Bool) :
    Binary.value (binMul xs ys) = Binary.value xs * Binary.value ys := by
  have h := (binMulAux_spec xs ys xs le_rfl).2
  simpa [binMul] using h

theorem binMul_length (xs ys : List Bool) :
    (binMul xs ys).length = xs.length + ys.length + 1 :=
  (binMulAux_spec xs ys xs le_rfl).1

@[bitpoly] theorem binMul_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binMul (fx v) (fy v)) := by
  have hstep : BitPoly (fun u : Fin 4 → List Bool =>
      match nthBit (u 2) (u 0) with
      | true :: _ =>
        let shifted := List.replicate (u 0).length false ++ u 3
        (binAddWithClock (u 2 ++ u 3) (u 1) shifted).take ((u 2).length + (u 3).length + 1)
      | _ => u 1) := by
    have hcond := BitPoly.nthBit (BitPoly.proj (m := 4) 2) (BitPoly.proj (m := 4) 0)
    have hzeros := padFalse_bitPoly (BitPoly.proj (m := 4) 0) (BitPoly.nil (m := 4))
    have hsh : BitPoly (fun u : Fin 4 → List Bool => List.replicate (u 0).length false ++ u 3) := by
      refine (BitPoly.append hzeros (BitPoly.proj (m := 4) 3)).of_eq fun u => ?_
      simp [padFalse]
    have hclk := BitPoly.append (BitPoly.proj (m := 4) 2) (BitPoly.proj (m := 4) 3)
    have hadd := binAddWithClock_bitPoly hclk (BitPoly.proj (m := 4) 1) hsh
    have hlim := BitPoly.cons true hclk
    have htake : BitPoly (fun u : Fin 4 → List Bool =>
        (binAddWithClock (u 2 ++ u 3) (u 1) (List.replicate (u 0).length false ++ u 3)).take
          ((u 2).length + (u 3).length + 1)) := by
      refine (BitPoly.take hlim hadd).of_eq fun u => ?_
      simp [List.length_cons, List.length_append]
    refine (BitPoly.cond hcond (BitPoly.proj (m := 4) 1) (BitPoly.proj (m := 4) 1) htake).of_eq fun u => ?_
    cases nthBit (u 2) (u 0) with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  have hbase : BitPoly (fun env : Fin 2 → List Bool =>
      List.replicate ((env 0).length + (env 1).length + 1) false) := by
    have hlim := BitPoly.cons true (BitPoly.append (BitPoly.proj (m := 2) 0) (BitPoly.proj (m := 2) 1))
    refine (padFalse_bitPoly hlim (BitPoly.nil (m := 2))).of_eq fun env => ?_
    simp [padFalse, List.length_cons, List.length_append]
  have hrec : BitPoly (fun u : Fin 3 → List Bool =>
      recBits (fun env : Fin 2 → List Bool => List.replicate ((env 0).length + (env 1).length + 1) false)
        (fun w : Fin 4 → List Bool =>
          match nthBit (w 2) (w 0) with
          | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
          | _ => w 1)
        (fun w : Fin 4 → List Bool =>
          match nthBit (w 2) (w 0) with
          | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
          | _ => w 1)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 1 1 hbase hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun env : Fin 2 → List Bool => List.replicate ((env 0).length + (env 1).length + 1) false)
        (fun w : Fin 4 → List Bool =>
          match nthBit (w 2) (w 0) with
          | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
          | _ => w 1)
        (fun w : Fin 4 → List Bool =>
          match nthBit (w 2) (w 0) with
          | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
          | _ => w 1)
        cl env = binMulAux (env 0) (env 1) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock]
    have hlen : (binMulAux (env 0) (env 1) clock).length ≤ (env 0).length + (env 1).length + 1 := by
      induction clock with
      | nil => simp [binMulAux]
      | cons _ cs ihc =>
        dsimp only [binMulAux]
        cases nthBit (env 0) cs with
        | nil => exact ihc
        | cons b _ =>
          cases b with
          | false => exact ihc
          | true => exact List.length_take_le _ _
    have h0 : (env 0).length ≤ tupleLen env := length_le_tupleLen env 0
    have h1 : (env 1).length ≤ tupleLen env := length_le_tupleLen env 1
    have hsum : (env 0).length + (env 1).length = tupleLen env := by
      unfold tupleLen
      simp [Fin.sum_univ_two]
    simp only [pow_one, one_mul]
    omega
  refine (BitPoly.comp hrec (hs := fun (i : Fin 3) v => match i with | 0 => fx v | 1 => fx v | 2 => fy v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hx
    · exact hx
    · exact hy
  · have htail : Fin.tail (fun i : Fin 3 => match i with | 0 => fx v | 1 => fx v | 2 => fy v) =
        ![fx v, fy v] := by funext j; fin_cases j <;> rfl
    rw [htail]
    unfold binMul
    have hEq2 : ∀ cl,
        recBits (fun env : Fin 2 → List Bool => List.replicate ((env 0).length + (env 1).length + 1) false)
          (fun w : Fin 4 → List Bool =>
            match nthBit (w 2) (w 0) with
            | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
            | _ => w 1)
          (fun w : Fin 4 → List Bool =>
            match nthBit (w 2) (w 0) with
            | true :: _ => (binAddWithClock (w 2 ++ w 3) (w 1) (List.replicate (w 0).length false ++ w 3)).take ((w 2).length + (w 3).length + 1)
            | _ => w 1)
          cl ![fx v, fy v] = binMulAux (fx v) (fy v) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    exact hEq2 (fx v)

/-! ## Signed integer representation (`sign :: mag`) and `BitPoly` arithmetic -/

/-- Decode a bitstring `s` as an integer: `[] ↦ 0`, `false :: mag ↦ value mag`,
`true :: mag ↦ -(value mag)`. -/
def signedBitsVal : List Bool → ℤ
  | [] => 0
  | false :: mag => (Binary.value mag : ℤ)
  | true :: mag => -(Binary.value mag : ℤ)

/-- Pad a signed word `sign :: mag` to exact length `w.length + 1` preserving `signedBitsVal`. -/
def padSigned (w s : List Bool) : List Bool :=
  match s with
  | [] => false :: List.replicate w.length false
  | neg :: mag => neg :: padFalse w mag

theorem padSigned_length (w s : List Bool) : (padSigned w s).length = w.length + 1 := by
  cases s with
  | nil => simp [padSigned]
  | cons neg mag => simp [padSigned, padFalse_length]

theorem padSigned_val (w s : List Bool) (h : s.tail.length ≤ w.length) :
    signedBitsVal (padSigned w s) = signedBitsVal s := by
  cases s with
  | nil =>
    simp only [padSigned, signedBitsVal]
    have h0 := value_append_replicate_false [] w.length
    simp only [List.nil_append, Binary.value] at h0
    rw [h0]; rfl
  | cons neg mag =>
    cases neg <;> simp [padSigned, signedBitsVal, padFalse_value w mag h]

@[bitpoly] theorem padSigned_bitPoly {m : ℕ} {fw fs : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hs : BitPoly fs) :
    BitPoly (fun v => padSigned (fw v) (fs v)) := by
  have hnil : BitPoly (fun v => false :: List.replicate (fw v).length false) := by
    refine (BitPoly.cons false (padFalse_bitPoly hw (BitPoly.nil (m := m)))).of_eq fun v => ?_
    simp [padFalse]
  have hpad := padFalse_bitPoly hw (BitPoly.tail hs)
  refine (BitPoly.cond hs hnil (BitPoly.cons false hpad) (BitPoly.cons true hpad)).of_eq fun v => ?_
  cases fs v with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Negate a signed word in `BitPoly`. -/
def signedNegBits : List Bool → List Bool
  | [] => []
  | neg :: mag => (!neg) :: mag

theorem signedNegBits_val (s : List Bool) : signedBitsVal (signedNegBits s) = -signedBitsVal s := by
  cases s with
  | nil => simp [signedNegBits, signedBitsVal]
  | cons neg mag => cases neg <;> simp [signedNegBits, signedBitsVal]

@[bitpoly] theorem signedNegBits_bitPoly {m : ℕ} {fs : (Fin m → List Bool) → List Bool} (hs : BitPoly fs) :
    BitPoly (fun v => signedNegBits (fs v)) := by
  refine (BitPoly.cond hs (BitPoly.nil (m := m))
    (BitPoly.cons true (BitPoly.tail hs)) (BitPoly.cons false (BitPoly.tail hs))).of_eq fun v => ?_
  cases fs v with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Add two signed words in `BitPoly`. -/
def signedAddBits (x y : List Bool) : List Bool :=
  let nx : Bool := match x with | true :: _ => true | _ => false
  let ny : Bool := match y with | true :: _ => true | _ => false
  let mx := x.tail
  let my := y.tail
  if nx == ny then
    nx :: binAdd mx my
  else
    match binLt mx my with
    | true :: _ => ny :: binSub my mx
    | _ => nx :: binSub mx my

theorem signedAddBits_val (x y : List Bool) :
    signedBitsVal (signedAddBits x y) = signedBitsVal x + signedBitsVal y := by
  have hsign : ∀ s : List Bool,
      signedBitsVal s =
        if (match s with | true :: _ => true | _ => false) then -(Binary.value s.tail : ℤ)
        else (Binary.value s.tail : ℤ) := by
    intro s
    cases s with
    | nil => simp [signedBitsVal, Binary.value]
    | cons b bs =>
    cases b with
    | false =>
      by_cases h : Binary.value bs = 0
      · simp [signedBitsVal, h]
      · have h' : (Binary.value bs : ℤ) ≠ 0 := by omega
        simp [signedBitsVal, h, h']
    | true =>
      by_cases h : Binary.value bs = 0
      · simp [signedBitsVal, h]
      · have h' : -(Binary.value bs : ℤ) ≠ 0 := by omega
        simp [signedBitsVal, h, h']
  rw [hsign x, hsign y]
  unfold signedAddBits
  dsimp only
  generalize (match x with | true :: _ => true | _ => false) = nx
  generalize (match y with | true :: _ => true | _ => false) = ny
  cases nx <;> cases ny
  · simp only [beq_self_eq_true, ↓reduceIte, signedBitsVal, binAdd_value]; push_cast; ring
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, beq_iff_eq, binLt_eq]
    by_cases hlt : Binary.value x.tail < Binary.value y.tail
    · rw [if_pos hlt]
      simp only [signedBitsVal, binSub_value y.tail x.tail (Nat.le_of_lt hlt)]
      omega
    · rw [if_neg hlt]
      simp only [signedBitsVal, binSub_value x.tail y.tail (Nat.le_of_not_lt hlt)]
      omega
  · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, beq_iff_eq, binLt_eq]
    by_cases hlt : Binary.value x.tail < Binary.value y.tail
    · rw [if_pos hlt]
      simp only [signedBitsVal, binSub_value y.tail x.tail (Nat.le_of_lt hlt)]
      omega
    · rw [if_neg hlt]
      simp only [signedBitsVal, binSub_value x.tail y.tail (Nat.le_of_not_lt hlt)]
      omega
  · simp only [beq_self_eq_true, ↓reduceIte, signedBitsVal, binAdd_value]; push_cast; ring

@[bitpoly] theorem signedAddBits_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => signedAddBits (fx v) (fy v)) := by
  have hmx := BitPoly.tail hx
  have hmy := BitPoly.tail hy
  have hadd := binAdd_bitPoly hmx hmy
  have hlt := binLt_bitPoly hmx hmy
  have hsubXY := binSub_bitPoly hmx hmy
  have hsubYX := binSub_bitPoly hmy hmx
  have hFF := BitPoly.cons false hadd
  have hTT := BitPoly.cons true hadd
  have hFT := BitPoly.cond hlt (BitPoly.cons false hsubXY) (BitPoly.cons false hsubXY) (BitPoly.cons true hsubYX)
  have hTF := BitPoly.cond hlt (BitPoly.cons true hsubXY) (BitPoly.cons true hsubXY) (BitPoly.cons false hsubYX)
  have hxF := BitPoly.cond hy hFF hFF hFT
  have hxT := BitPoly.cond hy hTF hTF hTT
  refine (BitPoly.cond hx hxF hxF hxT).of_eq fun v => ?_
  unfold signedAddBits
  dsimp only
  cases fx v with
  | nil =>
    cases fy v with
    | nil => rfl
    | cons ny _ =>
      cases ny with
      | false => rfl
      | true =>
        simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
        cases binLt [].tail _ with | nil => rfl | cons c _ => cases c <;> rfl
  | cons nx _ =>
    cases nx with
    | false =>
      cases fy v with
      | nil => rfl
      | cons ny _ =>
        cases ny with
        | false => rfl
        | true =>
          simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
          cases binLt _ _ with | nil => rfl | cons c _ => cases c <;> rfl
    | true =>
      cases fy v with
      | nil =>
        simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
        cases binLt _ _ with | nil => rfl | cons c _ => cases c <;> rfl
      | cons ny _ =>
        cases ny with
        | false =>
          simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
          cases binLt _ _ with | nil => rfl | cons c _ => cases c <;> rfl
        | true => rfl

/-- Multiply two signed words in `BitPoly`. -/
def signedMulBits (x y : List Bool) : List Bool :=
  let nx : Bool := match x with | true :: _ => true | _ => false
  let ny : Bool := match y with | true :: _ => true | _ => false
  xor nx ny :: binMul x.tail y.tail

theorem signedMulBits_val (x y : List Bool) :
    signedBitsVal (signedMulBits x y) = signedBitsVal x * signedBitsVal y := by
  have hsign : ∀ s : List Bool,
      signedBitsVal s =
        if (match s with | true :: _ => true | _ => false) then -(Binary.value s.tail : ℤ)
        else (Binary.value s.tail : ℤ) := by
    intro s
    cases s with
    | nil => simp [signedBitsVal, Binary.value]
    | cons b bs => cases b <;> simp [signedBitsVal]
  rw [hsign x, hsign y]
  unfold signedMulBits
  dsimp only
  generalize (match x with | true :: _ => true | _ => false) = nx
  generalize (match y with | true :: _ => true | _ => false) = ny
  cases nx <;> cases ny <;> simp [signedBitsVal, binMul_value]

@[bitpoly] theorem signedMulBits_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => signedMulBits (fx v) (fy v)) := by
  have hmul := binMul_bitPoly (BitPoly.tail hx) (BitPoly.tail hy)
  have hF := BitPoly.cons false hmul
  have hT := BitPoly.cons true hmul
  have hxF := BitPoly.cond hy hF hF hT
  have hxT := BitPoly.cond hy hT hT hF
  refine (BitPoly.cond hx hxF hxF hxT).of_eq fun v => ?_
  unfold signedMulBits
  dsimp only
  cases fx v with
  | nil => cases fy v with | nil => rfl | cons b _ => cases b <;> rfl
  | cons a _ => cases a <;> cases fy v with | nil => rfl | cons b _ => cases b <;> rfl

/-- Returns `[true]` iff `signedBitsVal s = 0`. -/
def signedIsZeroBits (s : List Bool) : List Bool :=
  binIsZero s.tail

theorem signedIsZeroBits_eq (s : List Bool) :
    signedIsZeroBits s = if signedBitsVal s = 0 then [true] else [] := by
  unfold signedIsZeroBits
  rw [binIsZero_eq]
  cases s with
  | nil => simp [signedBitsVal, Binary.value]
  | cons b bs =>
    cases b with
    | false =>
      by_cases h : Binary.value bs = 0
      · simp only [List.tail_cons, signedBitsVal, h, Nat.cast_zero, ↓reduceIte]
      · have h' : (Binary.value bs : ℤ) ≠ 0 := by omega
        simp only [List.tail_cons, signedBitsVal, h, h', ↓reduceIte]
    | true =>
      by_cases h : Binary.value bs = 0
      · simp only [List.tail_cons, signedBitsVal, h, Nat.cast_zero, neg_zero, ↓reduceIte]
      · have h' : -(Binary.value bs : ℤ) ≠ 0 := by omega
        simp only [List.tail_cons, signedBitsVal, h, h', ↓reduceIte]

@[bitpoly] theorem signedIsZeroBits_bitPoly {m : ℕ} {fs : (Fin m → List Bool) → List Bool} (hs : BitPoly fs) :
    BitPoly (fun v => signedIsZeroBits (fs v)) := by bitpoly

/-! ## Dual-number representation (`packPair real eps`) and `BitPoly` arithmetic -/


end BitPolyArith
end MMN.RandomizedQuartic
