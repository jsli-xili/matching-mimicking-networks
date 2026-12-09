/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyIntArith
import MMN.TabulatedDeterminant
import MMN.BitPolyTactic

/-!
# Division-free determinants over integers and dual numbers

Bird’s determinant recurrence on fixed-width binary words, with equality to `Matrix.det`.
-/
namespace MMN.RandomizedQuartic
namespace BitPolyBird

open BitPolyAlgebra BitPolyArith

/-! ## Value-preserving truncation/padding (`padFalse_value_of_lt`) -/

private theorem value_append (a b : List Bool) :
    Binary.value (a ++ b) = Binary.value a + 2 ^ a.length * Binary.value b := by
  induction a with
  | nil => simp [Binary.value]
  | cons x xs ih =>
    simp only [List.cons_append, Binary.value, ih, List.length_cons, pow_succ]
    ring

theorem value_take_eq_of_lt (xs : List Bool) (W : ℕ) (h : Binary.value xs < 2 ^ W) :
    Binary.value (xs.take W) = Binary.value xs := by
  by_cases hlen : xs.length ≤ W
  · rw [List.take_of_length_le hlen]
  · have hlt : W < xs.length := Nat.lt_of_not_le hlen
    have hsplit : xs = xs.take W ++ xs.drop W := (List.take_append_drop W xs).symm
    have hv := congrArg Binary.value hsplit
    rw [value_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] at hv
    have hdrop0 : Binary.value (xs.drop W) = 0 := by
      by_contra hne
      have hpos : 1 ≤ Binary.value (xs.drop W) := Nat.pos_of_ne_zero hne
      have hge : 2 ^ W ≤ 2 ^ W * Binary.value (xs.drop W) := Nat.le_mul_of_pos_right _ hpos
      omega
    rw [hdrop0, mul_zero, add_zero] at hv
    exact hv.symm

theorem padFalse_value_of_lt (w xs : List Bool) (h : Binary.value xs < 2 ^ w.length) :
    Binary.value (padFalse w xs) = Binary.value xs := by
  by_cases hlen : xs.length ≤ w.length
  · exact padFalse_value w xs hlen
  · unfold padFalse
    have hlt : w.length ≤ xs.length := Nat.le_of_not_le hlen
    rw [List.take_append_of_le_length hlt]
    exact value_take_eq_of_lt xs w.length h

theorem padSigned_val_of_lt (w s : List Bool) (h : (signedBitsVal s).natAbs < 2 ^ w.length) :
    signedBitsVal (padSigned w s) = signedBitsVal s := by
  cases s with
  | nil => exact padSigned_val w [] (by simp)
  | cons neg mag =>
    have hmag : Binary.value mag < 2 ^ w.length := by
      cases neg <;> simpa [signedBitsVal] using h
    cases neg <;> simp [padSigned, signedBitsVal, padFalse_value_of_lt w mag hmag]

/-! ## Fixed-width padded dual words (`real ++ eps`, length `2 * (W + 1)`) -/

/-- Pack a dual word `(real, eps)` into fixed width `2 * (w.length + 1)` bits. -/
def padDual (w r e : List Bool) : List Bool :=
  padSigned w r ++ padSigned w e

theorem padDual_length (w r e : List Bool) : (padDual w r e).length = 2 * (w.length + 1) := by
  simp [padDual, padSigned_length]; omega

/-- Decode a fixed-width padded dual word of cell width `w.length` as an `IntegerDual`. -/
def padDualVal (w d : List Bool) : IntegerDual :=
  (signedBitsVal (d.take (w.length + 1)), signedBitsVal (d.drop (w.length + 1)))

theorem padDual_val_of_lt (w r e : List Bool)
    (hr : (signedBitsVal r).natAbs < 2 ^ w.length)
    (he : (signedBitsVal e).natAbs < 2 ^ w.length) :
    padDualVal w (padDual w r e) = (signedBitsVal r, signedBitsVal e) := by
  unfold padDualVal padDual
  have hl : (padSigned w r).length = w.length + 1 := padSigned_length w r
  rw [List.take_left' hl, List.drop_left' hl, padSigned_val_of_lt w r hr, padSigned_val_of_lt w e he]

@[bitpoly] theorem padDual_bitPoly {m : ℕ} {fw fr fe : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hr : BitPoly fr) (he : BitPoly fe) :
    BitPoly (fun v => padDual (fw v) (fr v) (fe v)) := by bitpoly

/-- Fixed-width padded dual zero (`2 * (w.length + 1)` bits). -/
def padDualZero (w : List Bool) : List Bool :=
  padDual w [] []

theorem padDualZero_val (w : List Bool) : padDualVal w (padDualZero w) = (0 : IntegerDual) := by
  unfold padDualZero
  rw [padDual_val_of_lt w [] [] (by simp [signedBitsVal]) (by simp [signedBitsVal])]
  rfl

/-- Fixed-width padded dual negation. -/
def padDualNeg (w d : List Bool) : List Bool :=
  padDual w (signedNegBits (d.take (w.length + 1))) (signedNegBits (d.drop (w.length + 1)))

theorem padDualNeg_val_of_lt (w d : List Bool)
    (hr : (padDualVal w d).fst.natAbs < 2 ^ w.length)
    (he : (padDualVal w d).snd.natAbs < 2 ^ w.length) :
    padDualVal w (padDualNeg w d) = -padDualVal w d := by
  unfold padDualNeg
  rw [padDual_val_of_lt w _ _ (by rw [signedNegBits_val, Int.natAbs_neg]; exact hr)
      (by rw [signedNegBits_val, Int.natAbs_neg]; exact he)]
  ext <;> simp [padDualVal, signedNegBits_val] <;> rfl

@[bitpoly] theorem padDualNeg_bitPoly {m : ℕ} {fw fd : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hd : BitPoly fd) :
    BitPoly (fun v => padDualNeg (fw v) (fd v)) := by
  have hw1 := BitPoly.cons true hw
  exact padDual_bitPoly hw
    (signedNegBits_bitPoly (BitPoly.take hw1 hd))
    (signedNegBits_bitPoly (BitPoly.drop hw1 hd))

/-- Fixed-width padded dual addition. -/
def padDualAdd (w a b : List Bool) : List Bool :=
  let ar := a.take (w.length + 1)
  let ae := a.drop (w.length + 1)
  let br := b.take (w.length + 1)
  let be := b.drop (w.length + 1)
  padDual w (signedAddBits ar br) (signedAddBits ae be)

theorem padDualAdd_val_of_lt (w a b : List Bool)
    (hr : ((padDualVal w a).fst + (padDualVal w b).fst).natAbs < 2 ^ w.length)
    (he : ((padDualVal w a).snd + (padDualVal w b).snd).natAbs < 2 ^ w.length) :
    padDualVal w (padDualAdd w a b) = padDualVal w a + padDualVal w b := by
  unfold padDualAdd
  dsimp only
  rw [padDual_val_of_lt w _ _ (by rw [signedAddBits_val]; exact hr) (by rw [signedAddBits_val]; exact he)]
  ext <;> simp [padDualVal, signedAddBits_val] <;> rfl

@[bitpoly] theorem padDualAdd_bitPoly {m : ℕ} {fw fa fb : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => padDualAdd (fw v) (fa v) (fb v)) := by
  have hw1 := BitPoly.cons true hw
  exact padDual_bitPoly hw
    (signedAddBits_bitPoly (BitPoly.take hw1 ha) (BitPoly.take hw1 hb))
    (signedAddBits_bitPoly (BitPoly.drop hw1 ha) (BitPoly.drop hw1 hb))

/-- Fixed-width padded dual multiplication. -/
def padDualMul (w a b : List Bool) : List Bool :=
  let ar := a.take (w.length + 1)
  let ae := a.drop (w.length + 1)
  let br := b.take (w.length + 1)
  let be := b.drop (w.length + 1)
  padDual w (signedMulBits ar br) (signedAddBits (signedMulBits ar be) (signedMulBits ae br))

theorem padDualMul_val_of_lt (w a b : List Bool)
    (hr : ((padDualVal w a * padDualVal w b).fst).natAbs < 2 ^ w.length)
    (he : ((padDualVal w a * padDualVal w b).snd).natAbs < 2 ^ w.length) :
    padDualVal w (padDualMul w a b) = padDualVal w a * padDualVal w b := by
  unfold padDualMul
  dsimp only
  have hfst : signedBitsVal (signedMulBits (a.take (w.length + 1)) (b.take (w.length + 1))) =
      (padDualVal w a * padDualVal w b).fst := by
    simp [signedMulBits_val, padDualVal]; rfl
  have hsnd : signedBitsVal (signedAddBits (signedMulBits (a.take (w.length + 1)) (b.drop (w.length + 1)))
      (signedMulBits (a.drop (w.length + 1)) (b.take (w.length + 1)))) =
      (padDualVal w a * padDualVal w b).snd := by
    rw [TrivSqZeroExt.snd_mul]
    simp only [signedAddBits_val, signedMulBits_val, padDualVal, smul_eq_mul, op_smul_eq_mul]
    rfl
  rw [padDual_val_of_lt w _ _ (by rw [hfst]; exact hr) (by rw [hsnd]; exact he)]
  ext
  · exact hfst
  · exact hsnd

@[bitpoly] theorem padDualMul_bitPoly {m : ℕ} {fw fa fb : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => padDualMul (fw v) (fa v) (fb v)) := by
  have hw1 := BitPoly.cons true hw
  have har := BitPoly.take hw1 ha
  have hae := BitPoly.drop hw1 ha
  have hbr := BitPoly.take hw1 hb
  have hbe := BitPoly.drop hw1 hb
  exact padDual_bitPoly hw
    (signedMulBits_bitPoly har hbr)
    (signedAddBits_bitPoly (signedMulBits_bitPoly har hbe) (signedMulBits_bitPoly hae hbr))

/-! ## Flat matrix lookup and Bird step in `BitPoly` -/

/-- Read entry `(i_u.length, j_u.length)` from a flat `n × n` matrix of width-`2*(w.length+1)` duals. -/
def matGet (n_u w M i_u j_u : List Bool) : List Bool :=
  let cell2W := (true :: w) ++ (true :: w)
  let idx := List.replicate (i_u.length * n_u.length) true ++ j_u
  sliceAt cell2W M idx

@[bitpoly] theorem matGet_bitPoly {m : ℕ} {fn fw fM fi fj : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hM : BitPoly fM) (hi : BitPoly fi) (hj : BitPoly fj) :
    BitPoly (fun v => matGet (fn v) (fw v) (fM v) (fi v) (fj v)) := by bitpoly

/-- Sum `f k` over `k` from `0` to `cl.length - 1` using `padDualAdd`, starting at `padDualZero w`. -/
def dualSumLoop (w : List Bool) (f : List Bool → List Bool) : List Bool → List Bool
  | [] => padDualZero w
  | _ :: cs => padDualAdd w (dualSumLoop w f cs) (f cs)

theorem dualSumLoop_length (w : List Bool) (f : List Bool → List Bool) (cl : List Bool) :
    (dualSumLoop w f cl).length = 2 * (w.length + 1) := by
  cases cl with
  | nil => exact padDual_length w [] []
  | cons _ _ => exact padDual_length w _ _

@[bitpoly] theorem dualSumLoop_bitPoly {m : ℕ} {fw fcl : (Fin m → List Bool) → List Bool}
    {ff : (Fin (m + 1) → List Bool) → List Bool}
    (hw : BitPoly fw) (hf : BitPoly ff) (hcl : BitPoly fcl) :
    BitPoly (fun v => dualSumLoop (fw v) (fun k_u => ff (Fin.cons k_u v)) (fcl v)) := by
  have hbase : BitPoly (fun env : Fin m → List Bool => padDualZero (fw env)) :=
    padDual_bitPoly hw (BitPoly.nil (m := m)) (BitPoly.nil (m := m))
  have hstep : BitPoly (fun u : Fin (m + 2) → List Bool =>
      padDualAdd (fw (Fin.tail (Fin.tail u))) (u 1) (ff (Fin.cons (u 0) (Fin.tail (Fin.tail u))))) := by
    have hw' : BitPoly (fun u : Fin (m + 2) → List Bool => fw (Fin.tail (Fin.tail u))) :=
      BitPoly.comp hw (hs := fun j u => u ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
    have hf' : BitPoly (fun u : Fin (m + 2) → List Bool => ff (Fin.cons (u 0) (Fin.tail (Fin.tail u)))) := by
      refine (BitPoly.comp hf (hs := fun i u => match i with
        | ⟨0, _⟩ => u 0
        | ⟨j + 1, hj⟩ => u ⟨j + 2, by omega⟩) ?_).of_eq fun u => ?_
      · intro i
        cases i using Fin.cases with
        | zero => exact BitPoly.proj 0
        | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
      · congr 1; funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
    exact padDualAdd_bitPoly hw' (BitPoly.proj 1) hf'
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun env : Fin m → List Bool => padDualZero (fw env))
        (fun w : Fin (m + 2) → List Bool =>
          padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (fun w : Fin (m + 2) → List Bool =>
          padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (u 0) (Fin.tail u)) := by
    obtain ⟨Cw, Dw, hwl⟩ := BitPoly.length_poly hw
    apply BitPoly.boundedRec (2 * Cw + 2) Dw hbase hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun env : Fin m → List Bool => padDualZero (fw env))
        (fun w : Fin (m + 2) → List Bool =>
          padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (fun w : Fin (m + 2) → List Bool =>
          padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        cl env = dualSumLoop (fw env) (fun k_u => ff (Fin.cons k_u env)) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock, dualSumLoop_length]
    have hw_le : (fw env).length ≤ Cw * (clock.length + tupleLen env + 1) ^ Dw := (hwl env).trans (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw))
    have hpow1 : 1 ≤ (clock.length + tupleLen env + 1) ^ Dw := Nat.one_le_pow Dw _ (by omega)
    nlinarith
  have hcomp := BitPoly.comp hrec
    (hs := fun i (v : Fin m → List Bool) => (Fin.cons (fcl v) v : Fin (m + 1) → List Bool) i)
    (fun i => by cases i using Fin.cases with | zero => exact hcl | succ j => exact BitPoly.proj j)
  refine hcomp.of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hEq : ∀ cl, recBits (fun env : Fin m → List Bool => padDualZero (fw env))
      (fun w : Fin (m + 2) → List Bool =>
        padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
      (fun w : Fin (m + 2) → List Bool =>
        padDualAdd (fw (Fin.tail (Fin.tail w))) (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
      cl v = dualSumLoop (fw v) (fun k_u => ff (Fin.cons k_u v)) cl := by
    intro cl
    induction cl with
    | nil => rfl
    | cons b cs ih =>
      cases b <;> (unfold recBits; rw [ih]; rfl)
  exact hEq (fcl v)

/-- Single entry `(i, j)` of Bird's step `stepEntry A F` in `BitPoly`:
`-(∑_{k > i} F_{k,k}) * A_{i,j} + ∑_{k > i} F_{i,k} * A_{k,j}`. -/
def birdStepEntryBits (n_u w A F i_u j_u : List Bool) : List Bool :=
  let diagSum := dualSumLoop w (fun k_u =>
    match unaryLt i_u k_u with
    | true :: _ => matGet n_u w F k_u k_u
    | _ => padDualZero w) n_u
  let prodSum := dualSumLoop w (fun k_u =>
    match unaryLt i_u k_u with
    | true :: _ => padDualMul w (matGet n_u w F i_u k_u) (matGet n_u w A k_u j_u)
    | _ => padDualZero w) n_u
  let aij := matGet n_u w A i_u j_u
  padDualAdd w (padDualMul w (padDualNeg w diagSum) aij) prodSum

theorem birdStepEntryBits_length (n_u w A F i_u j_u : List Bool) :
    (birdStepEntryBits n_u w A F i_u j_u).length = 2 * (w.length + 1) :=
  padDual_length w _ _

@[bitpoly] theorem birdStepEntryBits_bitPoly {m : ℕ} {fn fw fA fF fi fj : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hA : BitPoly fA) (hF : BitPoly fF)
    (hi : BitPoly fi) (hj : BitPoly fj) :
    BitPoly (fun v => birdStepEntryBits (fn v) (fw v) (fA v) (fF v) (fi v) (fj v)) := by
  have hdiag : BitPoly (fun v => dualSumLoop (fw v) (fun k_u =>
      match unaryLt (fi v) k_u with
      | true :: _ => matGet (fn v) (fw v) (fF v) k_u k_u
      | _ => padDualZero (fw v)) (fn v)) := by
    have hf : BitPoly (fun u : Fin (m + 1) → List Bool =>
        match unaryLt (fi (Fin.tail u)) (u 0) with
        | true :: _ => matGet (fn (Fin.tail u)) (fw (Fin.tail u)) (fF (Fin.tail u)) (u 0) (u 0)
        | _ => padDualZero (fw (Fin.tail u))) := by
      have hn' := BitPoly.comp hn (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hw' := BitPoly.comp hw (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hF' := BitPoly.comp hF (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hi' := BitPoly.comp hi (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hcond := BitPoly.unaryLt hi' (BitPoly.proj 0)
      have hzero := padDual_bitPoly hw' (BitPoly.nil (m := m + 1)) (BitPoly.nil (m := m + 1))
      have hval := matGet_bitPoly hn' hw' hF' (BitPoly.proj 0) (BitPoly.proj 0)
      refine (BitPoly.cond hcond hzero hzero hval).of_eq fun u => ?_
      unfold Fin.tail; cases unaryLt (fi fun i => u i.succ) (u 0) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    exact dualSumLoop_bitPoly hw hf hn
  have hprod : BitPoly (fun v => dualSumLoop (fw v) (fun k_u =>
      match unaryLt (fi v) k_u with
      | true :: _ => padDualMul (fw v) (matGet (fn v) (fw v) (fF v) (fi v) k_u) (matGet (fn v) (fw v) (fA v) k_u (fj v))
      | _ => padDualZero (fw v)) (fn v)) := by
    have hf : BitPoly (fun u : Fin (m + 1) → List Bool =>
        match unaryLt (fi (Fin.tail u)) (u 0) with
        | true :: _ => padDualMul (fw (Fin.tail u))
            (matGet (fn (Fin.tail u)) (fw (Fin.tail u)) (fF (Fin.tail u)) (fi (Fin.tail u)) (u 0))
            (matGet (fn (Fin.tail u)) (fw (Fin.tail u)) (fA (Fin.tail u)) (u 0) (fj (Fin.tail u)))
        | _ => padDualZero (fw (Fin.tail u))) := by
      have hn' := BitPoly.comp hn (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hw' := BitPoly.comp hw (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hA' := BitPoly.comp hA (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hF' := BitPoly.comp hF (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hi' := BitPoly.comp hi (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hj' := BitPoly.comp hj (hs := fun j (u : Fin (m + 1) → List Bool) => u j.succ) (fun _ => BitPoly.proj _)
      have hcond := BitPoly.unaryLt hi' (BitPoly.proj 0)
      have hzero := padDual_bitPoly hw' (BitPoly.nil (m := m + 1)) (BitPoly.nil (m := m + 1))
      have hval := padDualMul_bitPoly hw'
        (matGet_bitPoly hn' hw' hF' hi' (BitPoly.proj 0))
        (matGet_bitPoly hn' hw' hA' (BitPoly.proj 0) hj')
      refine (BitPoly.cond hcond hzero hzero hval).of_eq fun u => ?_
      unfold Fin.tail; cases unaryLt (fi fun i => u i.succ) (u 0) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    exact dualSumLoop_bitPoly hw hf hn
  exact padDualAdd_bitPoly hw
    (padDualMul_bitPoly hw (padDualNeg_bitPoly hw hdiag) (matGet_bitPoly hn hw hA hi hj))
    hprod

/-- One full Bird matrix step `F ↦ stepEntry A F` on flat `n × n` matrices. -/
def birdStepMatBits (n_u w A F : List Bool) : List Bool :=
  concatRows (fun i_u =>
    concatRows (fun j_u => birdStepEntryBits n_u w A F i_u j_u) n_u) n_u

theorem birdStepMatBits_length (n_u w A F : List Bool) :
    (birdStepMatBits n_u w A F).length = n_u.length * (n_u.length * (2 * (w.length + 1))) := by
  have hlen : ∀ (rowFn : List Bool → List Bool) (rows : List Bool) (B : ℕ),
      (∀ c, (rowFn c).length = B) → (concatRows rowFn rows).length = rows.length * B := by
    intro rowFn rows B hB
    induction rows with
    | nil => simp [concatRows]
    | cons _ cs ih =>
      rw [concatRows, List.length_append, ih, hB, List.length_cons, Nat.succ_mul]
  unfold birdStepMatBits
  rw [hlen _ n_u (n_u.length * (2 * (w.length + 1)))]
  intro i_u
  exact hlen _ n_u (2 * (w.length + 1)) (fun j_u => birdStepEntryBits_length n_u w A F i_u j_u)

@[bitpoly] theorem birdStepMatBits_bitPoly {m : ℕ} {fn fw fA fF : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hA : BitPoly fA) (hF : BitPoly fF) :
    BitPoly (fun v => birdStepMatBits (fn v) (fw v) (fA v) (fF v)) := by bitpoly

/-- Iterate `birdStepMatBits` `cl.length` times starting from `A`. -/
def birdTableBits (n_u w A : List Bool) : List Bool → List Bool
  | [] => A
  | _ :: cs => birdStepMatBits n_u w A (birdTableBits n_u w A cs)

@[bitpoly] theorem birdTableBits_bitPoly {m : ℕ} {fn fw fA fcl : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hA : BitPoly fA) (hcl : BitPoly fcl) :
    BitPoly (fun v => birdTableBits (fn v) (fw v) (fA v) (fcl v)) := by
  have hstep : BitPoly (fun u : Fin 5 → List Bool => birdStepMatBits (u 2) (u 3) (u 4) (u 1)) :=
    birdStepMatBits_bitPoly (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4) (BitPoly.proj 1)
  have hrec : BitPoly (fun u : Fin 4 → List Bool =>
      recBits (fun env : Fin 3 → List Bool => env 2)
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 2 3 (BitPoly.proj 2) hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun env : Fin 3 → List Bool => env 2)
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        cl env = birdTableBits (env 0) (env 1) (env 2) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock]
    cases clock with
    | nil =>
      have h2 : (env 2).length ≤ tupleLen env := length_le_tupleLen env 2
      have hU : 1 ≤ tupleLen env + 1 := by omega
      have hpow : tupleLen env + 1 ≤ (tupleLen env + 1) ^ 3 := by
        calc
          tupleLen env + 1 = (tupleLen env + 1) ^ 1 := (pow_one _).symm
          _ ≤ (tupleLen env + 1) ^ 3 := Nat.pow_le_pow_right hU (by decide)
      simp only [birdTableBits, List.length_nil, zero_add]
      omega
    | cons _ cs =>
      rw [birdTableBits, birdStepMatBits_length]
      let U := (cs.length + 1) + tupleLen env + 1
      have h0 : (env 0).length ≤ U := by
        have := length_le_tupleLen env 0; dsimp [U]; omega
      have h1 : (env 1).length + 1 ≤ U := by
        have := length_le_tupleLen env 1; dsimp [U]; omega
      simp only [List.length_cons]
      have hUeq : cs.length + 1 + tupleLen env + 1 = U := rfl
      rw [hUeq]
      calc
        (env 0).length * ((env 0).length * (2 * ((env 1).length + 1)))
            ≤ U * (U * (2 * U)) := Nat.mul_le_mul h0 (Nat.mul_le_mul h0 (Nat.mul_le_mul_left 2 h1))
        _ = 2 * U ^ 3 := by ring
  refine (BitPoly.comp hrec (hs := fun (i : Fin 4) v => match i with | 0 => fcl v | 1 => fn v | 2 => fw v | 3 => fA v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hcl
    · exact hn
    · exact hw
    · exact hA
  · have htail : Fin.tail (fun i : Fin 4 => match i with | 0 => fcl v | 1 => fn v | 2 => fw v | 3 => fA v) =
        ![fn v, fw v, fA v] := by funext j; fin_cases j <;> rfl
    rw [htail]
    have hEq : ∀ cl, recBits (fun env : Fin 3 → List Bool => env 2)
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        (fun w : Fin 5 → List Bool => birdStepMatBits (w 2) (w 3) (w 4) (w 1))
        cl ![fn v, fw v, fA v] = birdTableBits (fn v) (fw v) (fA v) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (unfold recBits; rw [ih]; rfl)
    exact hEq (fcl v)

/-- Apply sign `(-1) ^ cl.length` to a padded dual word in `BitPoly`. -/
def dualSignLoop (w z : List Bool) : List Bool → List Bool
  | [] => z
  | _ :: cs => padDualNeg w (dualSignLoop w z cs)

@[bitpoly] theorem dualSignLoop_bitPoly {m : ℕ} {fw fz fcl : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hz : BitPoly fz) (hcl : BitPoly fcl) :
    BitPoly (fun v => dualSignLoop (fw v) (fz v) (fcl v)) := by
  have hstep : BitPoly (fun u : Fin 4 → List Bool => padDualNeg (u 2) (u 1)) :=
    padDualNeg_bitPoly (BitPoly.proj 2) (BitPoly.proj 1)
  have hrec : BitPoly (fun u : Fin 3 → List Bool =>
      recBits (fun env : Fin 2 → List Bool => env 1)
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 2 1 (BitPoly.proj 1) hstep hstep
    intro clock env
    have hEq : ∀ cl, recBits (fun env : Fin 2 → List Bool => env 1)
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        cl env = dualSignLoop (env 0) (env 1) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq clock]
    cases clock with
    | nil =>
      have h1 : (env 1).length ≤ tupleLen env := length_le_tupleLen env 1
      simp only [dualSignLoop, List.length_nil, zero_add, pow_one]; omega
    | cons _ cs =>
      rw [dualSignLoop, padDualNeg, padDual_length]
      have h0 : (env 0).length ≤ tupleLen env := length_le_tupleLen env 0
      simp only [List.length_cons, pow_one]; omega
  refine (BitPoly.comp hrec (hs := fun (i : Fin 3) v => match i with | 0 => fcl v | 1 => fw v | 2 => fz v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hcl
    · exact hw
    · exact hz
  · have htail : Fin.tail (fun i : Fin 3 => match i with | 0 => fcl v | 1 => fw v | 2 => fz v) =
        ![fw v, fz v] := by funext j; fin_cases j <;> rfl
    rw [htail]
    have hEq : ∀ cl, recBits (fun env : Fin 2 → List Bool => env 1)
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        (fun w : Fin 4 → List Bool => padDualNeg (w 2) (w 1))
        cl ![fw v, fz v] = dualSignLoop (fw v) (fz v) cl := by
      intro cl
      induction cl with
      | nil => rfl
      | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
    exact hEq (fcl v)

/-- Complete Bird determinant on a flat `n × n` padded dual matrix `A` of cell width `w.length`. -/
def birdDetBits (n_u w A : List Bool) : List Bool :=
  match n_u with
  | [] => padDual w [false, true] []
  | _ :: t_u =>
    let F := birdTableBits n_u w A t_u
    let z := matGet n_u w F [] []
    dualSignLoop w z t_u

@[bitpoly] theorem birdDetBits_bitPoly {m : ℕ} {fn fw fA : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hA : BitPoly fA) :
    BitPoly (fun v => birdDetBits (fn v) (fw v) (fA v)) := by
  have hnil := padDual_bitPoly hw (BitPoly.const [false, true]) (BitPoly.nil (m := m))
  have ht := BitPoly.tail hn
  have hF := birdTableBits_bitPoly hn hw hA ht
  have hz := matGet_bitPoly hn hw hF (BitPoly.nil (m := m)) (BitPoly.nil (m := m))
  have hpos := dualSignLoop_bitPoly hw hz ht
  refine (BitPoly.cond hn hnil hpos hpos).of_eq fun v => ?_
  unfold birdDetBits
  cases fn v with
  | nil => rfl
  | cons b _ => cases b <;> rfl

end BitPolyBird
end MMN.RandomizedQuartic
