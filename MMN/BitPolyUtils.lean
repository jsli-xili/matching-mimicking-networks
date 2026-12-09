/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyCombinators
import MMN.BitPolyIntArith
import MMN.BitPolyGraphRestore
import MMN.RandomizedRestoration
import MMN.BitPolyBirdDetCorrect
import MMN.RandomizedAlgorithm
import MMN.BitPolyTactic

/-! # Shared `BitPoly` combinators for bounded loops, decoding, parameters, and fixed-width arithmetic -/

namespace MMN.RandomizedQuartic
namespace BitPolyUtils

open BitPolyAlgebra BitPolyArith

def iteBits (c t e : List Bool) : List Bool :=
  match c with
  | true :: _ => t
  | _ => e

@[simp] theorem iteBits_true (t e : List Bool) : iteBits [true] t e = t := rfl
@[simp] theorem iteBits_false (t e : List Bool) : iteBits [] t e = e := rfl

theorem iteBits_eq_ite (p : Prop) [Decidable p] (t e : List Bool) :
    iteBits (if p then [true] else []) t e = if p then t else e := by
  by_cases h : p <;> simp [h, iteBits]

@[bitpoly] theorem iteBits_bitPoly {m : ℕ} {fc ft fe : (Fin m → List Bool) → List Bool}
    (hc : BitPoly fc) (ht : BitPoly ft) (he : BitPoly fe) :
    BitPoly (fun v => iteBits (fc v) (ft v) (fe v)) := by
  refine (BitPoly.cond hc he he ht).of_eq fun v => ?_
  unfold iteBits
  cases fc v with
  | nil => rfl
  | cons b _ => cases b <;> rfl

def rawLoop (init : List Bool) (step : List Bool → List Bool → List Bool) : List Bool → List Bool
  | [] => init
  | _ :: cs => step cs (rawLoop init step cs)

def fixedLoop (cap init : List Bool) (step : List Bool → List Bool → List Bool) :
    List Bool → List Bool
  | [] => init.take cap.length
  | _ :: cs => (step cs (fixedLoop cap init step cs)).take cap.length

theorem fixedLoop_length_le (cap init : List Bool) (step : List Bool → List Bool → List Bool)
    (cl : List Bool) : (fixedLoop cap init step cl).length ≤ cap.length := by
  cases cl with
  | nil => simp [fixedLoop]
  | cons _ _ => simp [fixedLoop]

theorem fixedLoop_eq_rawLoop_of_len (cap init : List Bool)
    (step : List Bool → List Bool → List Bool) (cl : List Bool)
    (hlen : ∀ p : List Bool, p.length ≤ cl.length → (rawLoop init step p).length ≤ cap.length) :
    fixedLoop cap init step cl = rawLoop init step cl := by
  induction cl with
  | nil => exact List.take_of_length_le (hlen [] (Nat.zero_le _))
  | cons b cs ih =>
    have hcs := ih (fun p hp => hlen p (Nat.le_succ_of_le hp))
    dsimp only [fixedLoop, rawLoop]
    rw [hcs]
    exact List.take_of_length_le (hlen (b :: cs) le_rfl)

theorem fixedLoop_eq_rawLoop (cap init : List Bool) (step : List Bool → List Bool → List Bool)
    (cl : List Bool) (hinit : init.length ≤ cap.length)
    (hstep : ∀ cs st, cs.length < cl.length → st.length ≤ cap.length → (step cs st).length ≤ cap.length) :
    fixedLoop cap init step cl = rawLoop init step cl := by
  induction cl with
  | nil => exact List.take_of_length_le hinit
  | cons _ cs ih =>
    have hcs : fixedLoop cap init step cs = rawLoop init step cs :=
      ih (fun c s hc hs => hstep c s (Nat.lt_succ_of_lt hc) hs)
    have hlen : (rawLoop init step cs).length ≤ cap.length := by
      rw [← hcs]; exact fixedLoop_length_le cap init step cs
    dsimp only [fixedLoop, rawLoop]
    rw [hcs]
    exact List.take_of_length_le (hstep cs _ (Nat.lt_succ_self _) hlen)

@[bitpoly] theorem fixedLoop_bitPoly {m : ℕ}
    {fcap finit fcl : (Fin m → List Bool) → List Bool}
    {fstep : (Fin (m + 2) → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hinit : BitPoly finit) (hstep : BitPoly fstep) (hcl : BitPoly fcl) :
    BitPoly (fun v =>
      fixedLoop (fcap v) (finit v) (fun cs st => fstep (Fin.cons cs (Fin.cons st v))) (fcl v)) := by
  obtain ⟨Cc, Dc, hclen⟩ := BitPoly.length_poly hcap
  have hbase : BitPoly (fun env : Fin m → List Bool => (finit env).take (fcap env).length) :=
    BitPoly.take hcap hinit
  have hcap2 : BitPoly (fun w : Fin (m + 2) → List Bool => fcap (Fin.tail (Fin.tail w))) :=
    (BitPoly.comp hcap (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩)
      (fun _ => BitPoly.proj _)).of_eq fun _ => rfl
  have hst : BitPoly (fun w : Fin (m + 2) → List Bool =>
      (fstep w).take (fcap (Fin.tail (Fin.tail w))).length) :=
    BitPoly.take hcap2 hstep
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun env : Fin m → List Bool => (finit env).take (fcap env).length)
        (fun w : Fin (m + 2) → List Bool => (fstep w).take (fcap (Fin.tail (Fin.tail w))).length)
        (fun w : Fin (m + 2) → List Bool => (fstep w).take (fcap (Fin.tail (Fin.tail w))).length)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec Cc Dc hbase hst hst
    intro clock env
    have hEq : recBits (fun env : Fin m → List Bool => (finit env).take (fcap env).length)
        (fun w : Fin (m + 2) → List Bool => (fstep w).take (fcap (Fin.tail (Fin.tail w))).length)
        (fun w : Fin (m + 2) → List Bool => (fstep w).take (fcap (Fin.tail (Fin.tail w))).length)
        clock env =
        fixedLoop (fcap env) (finit env) (fun cs st => fstep (Fin.cons cs (Fin.cons st env))) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq]
    have h1 := fixedLoop_length_le (fcap env) (finit env)
      (fun cs st => fstep (Fin.cons cs (Fin.cons st env))) clock
    have h2 := hclen env
    exact h1.trans (h2.trans (Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (by omega) Dc)))
  have hcomp := BitPoly.comp hrec
    (hs := fun i (v : Fin m → List Bool) => (Fin.cons (fcl v) v : Fin (m + 1) → List Bool) i)
    (fun i => by
      cases i using Fin.cases with
      | zero => exact hcl
      | succ j => exact BitPoly.proj j)
  refine hcomp.of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize fcl v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)

def firstIdxAux (pred : List Bool → List Bool) : List Bool → List Bool
  | [] => packPair [] []
  | _ :: cs =>
    let prev := firstIdxAux pred cs
    iteBits (unpackFst prev) prev
      (iteBits (pred cs) (packPair [true] (List.replicate cs.length true)) (packPair [] []))

@[bitpoly] theorem firstIdxAux_bitPoly {m : ℕ}
    {fpred : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hpred : BitPoly fpred) (hn : BitPoly fn) :
    BitPoly (fun v => firstIdxAux (fun i_u => fpred (Fin.cons i_u v)) (fn v)) := by
  have hcap : BitPoly (fun v : Fin m → List Bool => true :: true :: true :: fn v) :=
    BitPoly.cons true (BitPoly.cons true (BitPoly.cons true hn))
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      iteBits (unpackFst (w 1)) (w 1)
        (iteBits (fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
          (packPair [true] (List.replicate (w 0).length true))
          (packPair [] []))) := by
    have hp : BitPoly (fun w : Fin (m + 2) → List Bool =>
        fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hpred (hs := fun i w => match i with
        | ⟨0, _⟩ => w 0 | ⟨j + 1, hj⟩ => w ⟨j + 2, by omega⟩) ?_).of_eq fun w => ?_
      · intro i; cases i using Fin.cases with
        | zero => exact BitPoly.proj 0
        | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
      · congr 1; funext i; cases i using Fin.cases <;> rfl
    exact iteBits_bitPoly (BitPoly.unpackFst (BitPoly.proj 1)) (BitPoly.proj 1)
      (iteBits_bitPoly hp
        (BitPoly.packPair (BitPoly.const [true]) (BitPoly.replicateTrue (BitPoly.proj 0)))
        (BitPoly.const (packPair [] [])))
  have hfl := fixedLoop_bitPoly hcap (BitPoly.const (packPair [] [])) hstep hn
  refine hfl.of_eq fun v => ?_
  have hraw : ∀ cl : List Bool,
      rawLoop (packPair [] [])
        (fun cs st => iteBits (unpackFst st) st
          (iteBits (fpred (Fin.cons cs v)) (packPair [true] (List.replicate cs.length true)) (packPair [] [])))
        cl = firstIdxAux (fun i_u => fpred (Fin.cons i_u v)) cl := by
    intro cl; induction cl with
    | nil => rfl
    | cons _ cs ih => simp only [rawLoop, firstIdxAux, ih]
  simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
  rw [fixedLoop_eq_rawLoop, hraw]
  · simp [packPair_length]
  · intro cs st hcs hst
    unfold iteBits
    cases unpackFst st with
    | nil =>
      cases fpred (Fin.cons cs v) with
      | nil => simp [packPair_length]
      | cons b _ => cases b <;> simp [packPair_length] <;> omega
    | cons b _ =>
      cases b with
      | true => exact hst
      | false =>
        cases fpred (Fin.cons cs v) with
        | nil => simp [packPair_length]
        | cons c _ => cases c <;> simp [packPair_length] <;> omega

theorem firstIdxAux_spec (pred : List Bool → List Bool) (p : ℕ → Bool) (cl : List Bool)
    (hp : ∀ u, u.length < cl.length →
      (match pred u with | true :: _ => true | _ => false) = p u.length) :
    match (List.finRange cl.length).find? (fun i => p i.val) with
    | none => unpackFst (firstIdxAux pred cl) = []
    | some i =>
      unpackFst (firstIdxAux pred cl) = [true] ∧
      (unpackSnd (firstIdxAux pred cl)).length = i.val := by
  induction cl with
  | nil => simp [firstIdxAux]
  | cons _ cs ih =>
    have ih' := ih (fun u hu => hp u (Nat.lt_succ_of_lt hu))
    have hfr : List.finRange (cs.length + 1) =
        (List.finRange cs.length).map Fin.castSucc ++ [Fin.last cs.length] := by
      rw [List.finRange_succ_last]
    have hfind : (List.finRange (cs.length + 1)).find? (fun i => p i.val) =
        (((List.finRange cs.length).find? (fun i => p i.val)).map Fin.castSucc <|>
        (if p cs.length then some (Fin.last cs.length) else none)) := by
      rw [hfr, List.find?_append, List.find?_map]
      cases h1 : (List.finRange cs.length).find? (fun i => p i.val) with
      | some j => simp [h1]
      | none =>
        simp only [Function.comp_def, Fin.val_castSucc, h1, Option.map_none]
        dsimp [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
        cases h2 : p cs.length <;> simp [List.find?, h2]
    dsimp only [List.length_cons, firstIdxAux]
    rw [hfind]
    cases h1 : (List.finRange cs.length).find? (fun i => p i.val) with
    | some j =>
      rw [h1] at ih'; rcases ih' with ⟨hfst, hsnd⟩; simp [iteBits, hfst, hsnd]
    | none =>
      rw [h1] at ih'
      have hcur := hp cs (Nat.lt_succ_self _)
      simp only [Option.map_none]
      dsimp [HOrElse.hOrElse, OrElse.orElse, Option.orElse]
      simp only [ih', iteBits]
      cases hpred : pred cs with
      | nil => rw [hpred] at hcur; simp at hcur; simp [hcur]
      | cons b _ => rw [hpred] at hcur; cases b <;> (simp at hcur; simp [hcur])

def unaryMin (u v : List Bool) : List Bool :=
  iteBits (unaryLe u v) (List.replicate u.length true) (List.replicate v.length true)

theorem unaryMin_length (u v : List Bool) : (unaryMin u v).length = min u.length v.length := by
  unfold unaryMin; rw [unaryLe_eq, iteBits_eq_ite]; split_ifs with h <;> simp <;> omega

@[bitpoly] theorem unaryMin_bitPoly {m : ℕ} {fu fv : (Fin m → List Bool) → List Bool}
    (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun v => unaryMin (fu v) (fv v)) := by bitpoly

def unaryMax (u v : List Bool) : List Bool :=
  iteBits (unaryLe u v) (List.replicate v.length true) (List.replicate u.length true)

theorem unaryMax_length (u v : List Bool) : (unaryMax u v).length = max u.length v.length := by
  unfold unaryMax; rw [unaryLe_eq, iteBits_eq_ite]; split_ifs with h <;> simp <;> omega

@[bitpoly] theorem unaryMax_bitPoly {m : ℕ} {fu fv : (Fin m → List Bool) → List Bool}
    (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun v => unaryMax (fu v) (fv v)) := by bitpoly

def unaryDiv (a b : List Bool) : List Bool :=
  match b with
  | [] => []
  | _ :: _ =>
    fixedLoop a [] (fun _ acc =>
      let next := true :: acc
      iteBits (unaryLe (List.replicate (next.length * b.length) true) a) next acc) a

theorem unaryDiv_length (a b : List Bool) : (unaryDiv a b).length = a.length / b.length := by
  cases b with
  | nil => simp [unaryDiv]
  | cons b0 bs =>
    have hbpos : 0 < (b0 :: bs).length := by simp
    let step : List Bool → List Bool → List Bool := fun _ acc =>
      let next := true :: acc
      iteBits (unaryLe (List.replicate (next.length * (b0 :: bs).length) true) a) next acc
    have hinv : ∀ cl : List Bool,
        (fixedLoop a [] step cl).length = min cl.length (a.length / (b0 :: bs).length) := by
      intro cl; induction cl with
      | nil => simp [fixedLoop]
      | cons c0 cs ih =>
        change ((step cs (fixedLoop a [] step cs)).take a.length).length = _
        have hstep_eq : step cs (fixedLoop a [] step cs) =
            if ((fixedLoop a [] step cs).length + 1) * (b0 :: bs).length ≤ a.length then
              true :: fixedLoop a [] step cs else fixedLoop a [] step cs := by
          dsimp only [step]; rw [unaryLe_eq, iteBits_eq_ite]
          simp only [List.length_replicate, List.length_cons]
        rw [hstep_eq]
        split_ifs with h
        · have hle : (fixedLoop a [] step cs).length + 1 ≤ a.length / (b0 :: bs).length :=
            (Nat.le_div_iff_mul_le hbpos).mpr h
          have hdiv := Nat.div_le_self a.length (b0 :: bs).length
          simp only [List.length_take, List.length_cons, ih] at hle hdiv ⊢; omega
        · have hgt : a.length / (b0 :: bs).length < (fixedLoop a [] step cs).length + 1 := by
            by_contra hc; push_neg at hc
            exact h ((Nat.le_div_iff_mul_le hbpos).mp hc)
          have hdiv := Nat.div_le_self a.length (b0 :: bs).length
          simp only [List.length_take, List.length_cons, ih] at hgt hdiv ⊢; omega
    have h1 := hinv a
    have hdiv : a.length / (b0 :: bs).length ≤ a.length := Nat.div_le_self _ _
    change (fixedLoop a [] step a).length = a.length / (b0 :: bs).length
    rw [h1, Nat.min_eq_right hdiv]

@[bitpoly] theorem unaryDiv_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => unaryDiv (fa v) (fb v)) := by
  have ha2 : BitPoly (fun w : Fin (m + 2) → List Bool => fa (Fin.tail (Fin.tail w))) :=
    (BitPoly.comp ha (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)).of_eq fun _ => rfl
  have hb2 : BitPoly (fun w : Fin (m + 2) → List Bool => fb (Fin.tail (Fin.tail w))) :=
    (BitPoly.comp hb (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)).of_eq fun _ => rfl
  have hnext := BitPoly.cons true (BitPoly.proj (m := m + 2) 1)
  have hstep := iteBits_bitPoly (BitPoly.unaryLe (BitPoly.unaryMul hnext hb2) ha2) hnext (BitPoly.proj 1)
  have hloop := fixedLoop_bitPoly ha (BitPoly.nil (m := m)) hstep ha
  refine (BitPoly.cond hb (BitPoly.nil (m := m)) hloop hloop).of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
  unfold unaryDiv; cases fb v with | nil => rfl | cons b _ => cases b <;> rfl

def binWordLog2 : List Bool → List Bool
  | [] => []
  | _ :: bs => iteBits (binIsZero bs) [] (true :: binWordLog2 bs)

theorem binWordLog2_length_le (xs : List Bool) : (binWordLog2 xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [binWordLog2]
  | cons _ bs ih =>
    unfold binWordLog2 iteBits
    cases binIsZero bs with | nil => simp only [List.length_cons]; omega | cons c _ => cases c <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem binWordLog2_length (xs : List Bool) :
    (binWordLog2 xs).length = Nat.log2 (Binary.value xs) := by
  induction xs with
  | nil => simp [binWordLog2, Binary.value]
  | cons b bs ih =>
    unfold binWordLog2; rw [binIsZero_eq, iteBits_eq_ite]
    by_cases hz : Binary.value bs = 0
    · simp only [hz, ite_true, List.length_nil]; cases b <;> simp [Binary.value, hz]; decide
    · simp only [hz, ite_false, List.length_cons, ih]
      have hval : Binary.value (b :: bs) = b.toNat + 2 * Binary.value bs := by
        cases b <;> simp [Binary.value] <;> ring
      rw [hval, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      have hge : 2 ≤ b.toNat + 2 * Binary.value bs := by
        have hpos : 0 < Binary.value bs := Nat.pos_of_ne_zero hz; omega
      symm; rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
      have hlo : 2 ^ Nat.log 2 (Binary.value bs) ≤ Binary.value bs := Nat.pow_log_le_self 2 hz
      have hhi : Binary.value bs < 2 ^ (Nat.log 2 (Binary.value bs) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      constructor <;> rw [pow_succ] <;> (cases b <;> simp <;> omega)

@[bitpoly] theorem binWordLog2_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool} (hx : BitPoly fx) :
    BitPoly (fun v => binWordLog2 (fx v)) := by
  have hstep : BitPoly (fun w : Fin 2 → List Bool =>
      iteBits (binIsZero (w 0)) [] (true :: w 1)) :=
    iteBits_bitPoly (binIsZero_bitPoly (BitPoly.proj 0)) (BitPoly.nil (m := 2))
      (BitPoly.cons true (BitPoly.proj 1))
  have hcore : BitPoly (fun v : Fin 1 → List Bool => binWordLog2 (v 0)) := by
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => iteBits (binIsZero (w 0)) [] (true :: w 1))
          (fun w : Fin 2 → List Bool => iteBits (binIsZero (w 0)) [] (true :: w 1))
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0)) hstep hstep
      intro cl env; have h0 : env = ![] := Subsingleton.elim _ _; subst h0
      have hEq : recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => iteBits (binIsZero (w 0)) [] (true :: w 1))
          (fun w : Fin 2 → List Bool => iteBits (binIsZero (w 0)) [] (true :: w 1))
          cl ![] = binWordLog2 cl := by
        induction cl with | nil => rfl | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
      rw [hEq]; have := binWordLog2_length_le cl; simp only [pow_one, one_mul]; omega
    refine hrec.of_eq fun v => ?_
    have h0 : Fin.tail v = ![] := Subsingleton.elim _ _; rw [h0]
    generalize v 0 = cl; induction cl with | nil => rfl | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
  exact (BitPoly.comp1 hcore hx).of_eq fun _ => rfl

theorem binSucc_value (ds : List Bool) : Binary.value (binSucc ds) = Binary.value ds + 1 := by
  induction ds with
  | nil => simp [binSucc, Binary.value]
  | cons b bs ih => cases b with | false => simp [binSucc, Binary.value]; ring | true => simp [binSucc, Binary.value, ih]; ring

theorem encodeNatUnary_value (u : List Bool) : Binary.value (encodeNatUnary u) = u.length := by
  induction u with | nil => rfl | cons _ xs ih => rw [encodeNatUnary, binSucc_value, ih, List.length_cons]

def unaryLog2 (u : List Bool) : List Bool := binWordLog2 (encodeNatUnary u)

theorem unaryLog2_length (u : List Bool) : (unaryLog2 u).length = Nat.log2 u.length := by
  unfold unaryLog2; rw [binWordLog2_length, encodeNatUnary_value]

@[bitpoly] theorem unaryLog2_bitPoly {m : ℕ} {fu : (Fin m → List Bool) → List Bool} (hu : BitPoly fu) :
    BitPoly (fun v => unaryLog2 (fu v)) := by bitpoly

def boxWidthUnary (c_u : List Bool) : List Bool := true :: unaryLog2 (true :: c_u)

theorem boxWidthUnary_length (c_u : List Bool) :
    (boxWidthUnary c_u).length = Nat.log2 (c_u.length + 1) + 1 := by simp [boxWidthUnary, unaryLog2_length]

@[bitpoly] theorem boxWidthUnary_bitPoly {m : ℕ} {fc : (Fin m → List Bool) → List Bool} (hc : BitPoly fc) :
    BitPoly (fun v => boxWidthUnary (fc v)) := by bitpoly

def leadingFalses : List Bool → List Bool
  | false :: xs => true :: leadingFalses xs
  | _ => []

theorem leadingFalses_length_le (xs : List Bool) : (leadingFalses xs).length ≤ xs.length := by
  induction xs with | nil => simp [leadingFalses] | cons b bs ih => cases b <;> simp [leadingFalses] <;> omega

theorem leadingFalses_padicVal (xs : List Bool) (h : Binary.value xs ≠ 0) :
    (leadingFalses xs).length = padicValNat 2 (Binary.value xs) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction xs with
  | nil => simp [Binary.value] at h
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [leadingFalses, List.length_nil]
      exact (padicValNat.eq_zero_of_not_dvd (by simp [Binary.value])).symm
    | false =>
      have hbs : Binary.value bs ≠ 0 := by intro hz; apply h; simp [Binary.value, hz]
      simp only [leadingFalses, List.length_cons, ih hbs]
      rw [show Binary.value (false :: bs) = 2 * Binary.value bs by simp [Binary.value],
        padicValNat.mul (by decide) hbs, padicValNat.self (by decide)]; ring

@[bitpoly] theorem leadingFalses_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool} (hx : BitPoly fx) :
    BitPoly (fun v => leadingFalses (fx v)) := by
  have hcore : BitPoly (fun v : Fin 1 → List Bool => leadingFalses (v 0)) := by
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => true :: w 1) (fun _ : Fin 2 → List Bool => [])
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0)) (BitPoly.cons true (BitPoly.proj 1)) (BitPoly.nil (m := 2))
      intro cl env; have h0 : env = ![] := Subsingleton.elim _ _; subst h0
      have hEq : recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => true :: w 1) (fun _ : Fin 2 → List Bool => []) cl ![] = leadingFalses cl := by
        induction cl with | nil => rfl | cons b cs ih => cases b <;> simp [recBits, leadingFalses, ih]
      rw [hEq]; have := leadingFalses_length_le cl; simp only [pow_one, one_mul]; omega
    refine hrec.of_eq fun v => ?_
    have h0 : Fin.tail v = ![] := Subsingleton.elim _ _; rw [h0]
    generalize v 0 = cl; induction cl with | nil => rfl | cons b cs ih => cases b <;> simp [recBits, leadingFalses, ih]
  exact (BitPoly.comp1 hcore hx).of_eq fun _ => rfl

def binFactBits (n_u : List Bool) : List Bool :=
  let cap := true :: List.replicate ((n_u.length + 1) * (n_u.length + 1)) true
  fixedLoop cap [true] (fun cs acc => binMul acc (encodeNatUnary (true :: cs))) n_u

theorem binFactBits_value (n_u : List Bool) :
    Binary.value (binFactBits n_u) = n_u.length.factorial := by
  unfold binFactBits
  let cap := true :: List.replicate ((n_u.length + 1) * (n_u.length + 1)) true
  let step : List Bool → List Bool → List Bool := fun cs acc => binMul acc (encodeNatUnary (true :: cs))
  have hlen : ∀ p : List Bool, (rawLoop [true] step p).length ≤ (p.length + 1) * (p.length + 1) := by
    intro p; induction p with
    | nil => simp [rawLoop]
    | cons _ ps ih =>
      simp only [rawLoop, step, binMul_length, List.length_cons]
      have he := encodeNatUnary_length_le (true :: ps); simp only [List.length_cons] at he; nlinarith
  have heq : fixedLoop cap [true] step n_u = rawLoop [true] step n_u := by
    apply fixedLoop_eq_rawLoop_of_len
    intro p hp; have h1 := hlen p
    have h2 : (p.length + 1) * (p.length + 1) ≤ (n_u.length + 1) * (n_u.length + 1) := Nat.mul_le_mul (by omega) (by omega)
    simp only [cap, List.length_cons, List.length_replicate]; omega
  rw [heq]; clear heq cap hlen; induction n_u with
  | nil => simp [rawLoop, Binary.value]
  | cons _ cs ih => simp only [rawLoop, step, binMul_value, encodeNatUnary_value, List.length_cons, Nat.factorial_succ]; rw [ih]; ring

@[bitpoly] theorem binFactBits_bitPoly {m : ℕ} {fn : (Fin m → List Bool) → List Bool} (hn : BitPoly fn) :
    BitPoly (fun v => binFactBits (fn v)) := by
  have hcap := BitPoly.cons true (BitPoly.unaryMul (BitPoly.cons true hn) (BitPoly.cons true hn))
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool => binMul (w 1) (encodeNatUnary (true :: w 0))) :=
    binMul_bitPoly (BitPoly.proj 1) (BitPoly.encodeNatUnary (BitPoly.cons true (BitPoly.proj 0)))
  exact fixedLoop_bitPoly hcap (BitPoly.const [true]) hstep hn

def binPowBits (base exp_u : List Bool) : List Bool :=
  let cap := true :: List.replicate (exp_u.length * (base.length + 1)) true
  fixedLoop cap [true] (fun _ acc => binMul acc base) exp_u

theorem binPowBits_value (base exp_u : List Bool) :
    Binary.value (binPowBits base exp_u) = (Binary.value base) ^ exp_u.length := by
  unfold binPowBits
  let cap := true :: List.replicate (exp_u.length * (base.length + 1)) true
  let step : List Bool → List Bool → List Bool := fun _ acc => binMul acc base
  have hlen : ∀ p : List Bool, (rawLoop [true] step p).length ≤ p.length * (base.length + 1) + 1 := by
    intro p; induction p with
    | nil => simp [rawLoop]
    | cons _ ps ih =>
      have hbm := binMul_length (rawLoop [true] step ps) base
      change (binMul (rawLoop [true] step ps) base).length ≤ (ps.length + 1) * (base.length + 1) + 1
      rw [hbm]; nlinarith
  have heq : fixedLoop cap [true] step exp_u = rawLoop [true] step exp_u := by
    apply fixedLoop_eq_rawLoop_of_len
    intro p hp; have h1 := hlen p; have h2 := Nat.mul_le_mul_right (base.length + 1) hp
    simp only [cap, List.length_cons, List.length_replicate]; omega
  rw [heq]; clear heq cap hlen; induction exp_u with
  | nil => simp [rawLoop, Binary.value]
  | cons _ cs ih => simp only [rawLoop, step, binMul_value, List.length_cons, pow_succ]; rw [ih]

@[bitpoly] theorem binPowBits_bitPoly {m : ℕ} {fb fe : (Fin m → List Bool) → List Bool}
    (hb : BitPoly fb) (he : BitPoly fe) :
    BitPoly (fun v => binPowBits (fb v) (fe v)) := by
  have hcap := BitPoly.cons true (BitPoly.unaryMul he (BitPoly.cons true hb))
  have hb2 : BitPoly (fun w : Fin (m + 2) → List Bool => fb (Fin.tail (Fin.tail w))) :=
    (BitPoly.comp hb (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)).of_eq fun _ => rfl
  exact fixedLoop_bitPoly hcap (BitPoly.const [true]) (binMul_bitPoly (BitPoly.proj (m := m + 2) 1) hb2) he

theorem nat_log2_mul_pow_two (M k : ℕ) (hM : 0 < M) : Nat.log2 (M * 2 ^ k) = Nat.log2 M + k := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have hne : M * 2 ^ k ≠ 0 := Nat.mul_ne_zero (by omega) (by positivity)
  rw [Nat.log_eq_iff (Or.inr ⟨by decide, hne⟩)]
  have hlo : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hhi : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  constructor
  · rw [pow_add]; exact Nat.mul_le_mul_right _ hlo
  · rw [show Nat.log 2 M + k + 1 = (Nat.log 2 M + 1) + k by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)

def evalBlockWidthDenUnary (h_u c_u : List Bool) : List Bool :=
  true :: (binWordLog2 (binFactBits h_u) ++ List.replicate (c_u.length * h_u.length) true)

theorem evalBlockWidthDenUnary_length (h_u c_u : List Bool) :
    (evalBlockWidthDenUnary h_u c_u).length =
      evaluationBlockWidth h_u.length.factorial (2 ^ c_u.length) h_u.length := by
  unfold evalBlockWidthDenUnary evaluationBlockWidth
  simp only [List.length_cons, List.length_append, List.length_replicate,
    binWordLog2_length, binFactBits_value, ← pow_mul]
  rw [nat_log2_mul_pow_two _ _ (Nat.factorial_pos _)]

@[bitpoly] theorem evalBlockWidthDenUnary_bitPoly {m : ℕ} {fh fc : (Fin m → List Bool) → List Bool}
    (hh : BitPoly fh) (hc : BitPoly fc) :
    BitPoly (fun v => evalBlockWidthDenUnary (fh v) (fc v)) := by bitpoly

def evalBlockWidthNumUnary (h_u r_u c_u : List Bool) : List Bool :=
  let h2p1 := true :: (h_u ++ h_u)
  let base := binMul (binMul (encodeNatUnary h2p1) (binFactBits h_u)) (binFactBits (true :: h_u))
  let mass := binMul (binFactBits r_u) (binPowBits base r_u)
  let deg := List.replicate (r_u.length * h2p1.length) true
  true :: (binWordLog2 mass ++ List.replicate (c_u.length * deg.length) true)

theorem evalBlockWidthNumUnary_length (h_u r_u c_u : List Bool) :
    (evalBlockWidthNumUnary h_u r_u c_u).length =
      evaluationBlockWidth (numeratorMassBound h_u.length r_u.length)
        (2 ^ c_u.length) (numeratorDegreeBound h_u.length r_u.length) := by
  unfold evalBlockWidthNumUnary evaluationBlockWidth numeratorMassBound numeratorDegreeBound
  simp only [List.length_cons, List.length_append, List.length_replicate,
    binWordLog2_length, binMul_value, binFactBits_value, binPowBits_value, encodeNatUnary_value, ← pow_mul]
  have h2p1 : h_u.length + h_u.length + 1 = 2 * h_u.length + 1 := by omega
  rw [h2p1]
  have hpos : 0 < r_u.length.factorial *
      ((2 * h_u.length + 1) * h_u.length.factorial * (h_u.length + 1).factorial) ^ r_u.length := by positivity
  rw [nat_log2_mul_pow_two _ _ hpos]

@[bitpoly] theorem evalBlockWidthNumUnary_bitPoly {m : ℕ} {fh fr fc : (Fin m → List Bool) → List Bool}
    (hh : BitPoly fh) (hr : BitPoly fr) (hc : BitPoly fc) :
    BitPoly (fun v => evalBlockWidthNumUnary (fh v) (fr v) (fc v)) := by bitpoly

def binToUnaryStep (cap : List Bool) (bit : Bool) (st : List Bool) : List Bool :=
  let ok := unpackFst st
  let rest := unpackSnd st
  let pow2 := unpackFst rest
  let acc := unpackSnd rest
  let pow2_next := (pow2 ++ pow2).take (cap.length + 1)
  iteBits ok
    (if bit then
      let acc_new := acc ++ pow2
      iteBits (unaryLe acc_new cap)
        (packPair [true] (packPair pow2_next (acc_new.take cap.length)))
        (packPair [] (packPair [] []))
    else
      packPair [true] (packPair pow2_next acc))
    (packPair [] (packPair [] []))

def binToUnaryAux (cap : List Bool) : List Bool → List Bool
  | [] => packPair [true] (packPair ([true].take (cap.length + 1)) [])
  | b :: bs => binToUnaryStep cap b (binToUnaryAux cap bs)

def binToUnaryBounded (cap ds : List Bool) : List Bool :=
  let st := binToUnaryAux cap ds.reverse
  packPair (unpackFst st) (unpackSnd (unpackSnd st))

theorem binToUnaryAux_length_le (cap ds : List Bool) :
    (binToUnaryAux cap ds).length ≤ 3 * cap.length + 10 := by
  have hacc : ∀ xs : List Bool, (unpackSnd (unpackSnd (binToUnaryAux cap xs))).length ≤ cap.length := by
    intro xs; induction xs with
    | nil => simp [binToUnaryAux]
    | cons b' bs' ih' =>
      unfold binToUnaryAux binToUnaryStep; dsimp only
      cases h : unpackFst (binToUnaryAux cap bs') with
      | nil => simp [iteBits]
      | cons d _ =>
        cases d with
        | false => simp [iteBits]
        | true =>
          dsimp only [iteBits]
          cases b' with
          | false => simpa only [Bool.false_eq_true, ite_false, unpackSnd_packPair] using ih'
          | true =>
            simp only [ite_true, unaryLe_eq, iteBits_eq_ite]
            split_ifs <;> simp [List.length_take]
  induction ds with
  | nil => simp [binToUnaryAux, packPair_length]
  | cons b bs _ =>
    unfold binToUnaryAux binToUnaryStep; dsimp only
    cases h : unpackFst (binToUnaryAux cap bs) with
    | nil => simp [iteBits, packPair_length]
    | cons c _ =>
      cases c with
      | false => simp [iteBits, packPair_length]
      | true =>
        dsimp only [iteBits]
        cases b with
        | false =>
          have ha := hacc bs
          simp only [Bool.false_eq_true, ite_false, packPair_length, List.length_cons, List.length_nil, List.length_take]
          omega
        | true =>
          simp only [ite_true, unaryLe_eq, iteBits_eq_ite]
          split_ifs
          · simp only [packPair_length, List.length_cons, List.length_nil, List.length_take]; omega
          · simp [packPair_length]

@[bitpoly] theorem binToUnaryBounded_bitPoly {m : ℕ} {fcap fds : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hds : BitPoly fds) :
    BitPoly (fun v => binToUnaryBounded (fcap v) (fds v)) := by
  have hbase : BitPoly (fun env : Fin 1 → List Bool =>
      packPair [true] (packPair ([true].take ((env 0).length + 1)) [])) :=
    BitPoly.packPair (BitPoly.const [true])
      (BitPoly.packPair (BitPoly.take (BitPoly.cons true (BitPoly.proj 0)) (BitPoly.const [true])) (BitPoly.nil (m := 1)))
  have mkStep : ∀ b : Bool, BitPoly (fun w : Fin 3 → List Bool => binToUnaryStep (w 2) b (w 1)) := by
    intro b
    have hok := BitPoly.unpackFst (BitPoly.proj (m := 3) 1)
    have hrest := BitPoly.unpackSnd (BitPoly.proj (m := 3) 1)
    have hpow := BitPoly.unpackFst hrest
    have hacc := BitPoly.unpackSnd hrest
    have hpnext := BitPoly.take (BitPoly.cons true (BitPoly.proj 2)) (BitPoly.append hpow hpow)
    have hfail := BitPoly.const (m := 3) (packPair [] (packPair [] []))
    cases b with
    | false => exact (iteBits_bitPoly hok (BitPoly.packPair (BitPoly.const [true]) (BitPoly.packPair hpnext hacc)) hfail).of_eq fun _ => rfl
    | true =>
      have han := BitPoly.append hacc hpow
      exact (iteBits_bitPoly hok (iteBits_bitPoly (BitPoly.unaryLe han (BitPoly.proj 2))
        (BitPoly.packPair (BitPoly.const [true]) (BitPoly.packPair hpnext (BitPoly.take (BitPoly.proj 2) han))) hfail) hfail).of_eq fun _ => rfl
  have hrec : BitPoly (fun u : Fin 2 → List Bool =>
      recBits (fun env : Fin 1 → List Bool => packPair [true] (packPair ([true].take ((env 0).length + 1)) []))
        (fun w : Fin 3 → List Bool => binToUnaryStep (w 2) false (w 1))
        (fun w : Fin 3 → List Bool => binToUnaryStep (w 2) true (w 1)) (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 10 1 hbase (mkStep false) (mkStep true)
    intro cl env
    have hEq : recBits (fun env : Fin 1 → List Bool => packPair [true] (packPair ([true].take ((env 0).length + 1)) []))
        (fun w : Fin 3 → List Bool => binToUnaryStep (w 2) false (w 1))
        (fun w : Fin 3 → List Bool => binToUnaryStep (w 2) true (w 1)) cl env = binToUnaryAux (env 0) cl := by
      induction cl with | nil => rfl | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
    rw [hEq]; have h1 := binToUnaryAux_length_le (env 0) cl
    have h2 : (env 0).length ≤ tupleLen env := length_le_tupleLen env 0; simp only [pow_one]; omega
  have hst : BitPoly (fun v => binToUnaryAux (fcap v) (fds v).reverse) := by
    refine (BitPoly.comp2 hrec (BitPoly.reverse hds) hcap).of_eq fun v => ?_
    have htail : Fin.tail ![(fds v).reverse, fcap v] = ![fcap v] := by funext j; fin_cases j; rfl
    have h0 : (![(fds v).reverse, fcap v] : Fin 2 → List Bool) 0 = (fds v).reverse := rfl
    rw [h0, htail]; generalize (fds v).reverse = cl
    induction cl with | nil => rfl | cons b cs ih => cases b <;> (unfold recBits; rw [ih]; rfl)
  exact BitPoly.packPair (BitPoly.unpackFst hst) (BitPoly.unpackSnd (BitPoly.unpackSnd hst))

private theorem binToUnaryAux_spec (cap ds : List Bool) :
    let st := binToUnaryAux cap ds.reverse
    if Binary.value ds ≤ cap.length then
      unpackFst st = [true] ∧
      (unpackFst (unpackSnd st)).length = min (2 ^ ds.length) (cap.length + 1) ∧
      (unpackSnd (unpackSnd st)).length = Binary.value ds
    else unpackFst st = [] := by
  have hval_snoc : ∀ (xs : List Bool) (b : Bool),
      Binary.value (xs ++ [b]) = Binary.value xs + b.toNat * 2 ^ xs.length := by
    intro xs b; induction xs with
    | nil => cases b <;> simp [Binary.value]
    | cons a as ih => cases a <;> simp [Binary.value, ih, pow_succ] <;> ring
  induction ds using List.reverseRecOn with
  | nil => simp [binToUnaryAux, Binary.value]
  | append_singleton xs b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    dsimp only [binToUnaryAux]; rw [hval_snoc]
    by_cases hxs : Binary.value xs ≤ cap.length
    · rw [if_pos hxs] at ih; rcases ih with ⟨hok, hpow, hacc⟩
      cases b with
      | false =>
        rw [if_pos (by simpa using hxs)]; dsimp only [binToUnaryStep, iteBits]; rw [hok]
        simp only [Bool.false_eq_true, ite_false, unpackFst_packPair, unpackSnd_packPair,
          List.length_take, List.length_append, hpow, hacc, List.length_singleton,
          Bool.toNat_false, zero_mul, add_zero, pow_succ]
        refine ⟨trivial, ?_, trivial⟩; omega
      | true =>
        have hval : Binary.value xs + true.toNat * 2 ^ xs.length = Binary.value xs + 2 ^ xs.length := by simp
        rw [hval]; dsimp only [binToUnaryStep, iteBits]; rw [hok]; simp only [ite_true]; rw [unaryLe_eq]
        have hsum_len : (unpackSnd (unpackSnd (binToUnaryAux cap xs.reverse)) ++
            unpackFst (unpackSnd (binToUnaryAux cap xs.reverse))).length =
            Binary.value xs + min (2 ^ xs.length) (cap.length + 1) := by rw [List.length_append, hacc, hpow]
        have hiff : Binary.value xs + min (2 ^ xs.length) (cap.length + 1) ≤ cap.length ↔
            Binary.value xs + 2 ^ xs.length ≤ cap.length := by omega
        rw [hsum_len]
        by_cases hle : Binary.value xs + 2 ^ xs.length ≤ cap.length
        · rw [if_pos hle, if_pos (hiff.mpr hle)]
          simp only [iteBits_true, unpackFst_packPair, unpackSnd_packPair,
            List.length_take, List.length_append, hpow, hacc, List.length_singleton, pow_succ]
          refine ⟨trivial, ?_, ?_⟩ <;> omega
        · rw [if_neg hle, if_neg (fun hc => hle (hiff.mp hc))]; simp [iteBits]
    · rw [if_neg hxs] at ih; rw [if_neg (by omega)]; dsimp only [binToUnaryStep, iteBits]; rw [ih]; simp

theorem binToUnaryBounded_spec (cap ds : List Bool) :
    if Binary.value ds ≤ cap.length then
      unpackFst (binToUnaryBounded cap ds) = [true] ∧ (unpackSnd (binToUnaryBounded cap ds)).length = Binary.value ds
    else unpackFst (binToUnaryBounded cap ds) = [] := by
  have h := binToUnaryAux_spec cap ds; unfold binToUnaryBounded
  split_ifs with hle
  · rw [if_pos hle] at h; simp [h.1, h.2.2]
  · rw [if_neg hle] at h; simp [h]

def normalizeDecodeNatBits (ds : List Bool) : List Bool :=
  match ds.reverse with
  | false :: _ => ds ++ [true]
  | _ => ds

@[bitpoly] theorem normalizeDecodeNatBits_bitPoly {m : ℕ} {fds : (Fin m → List Bool) → List Bool} (hds : BitPoly fds) :
    BitPoly (fun v => normalizeDecodeNatBits (fds v)) := by
  refine (BitPoly.cond (BitPoly.reverse hds) hds (BitPoly.append hds (BitPoly.const [true])) hds).of_eq fun v => ?_
  unfold normalizeDecodeNatBits; cases (fds v).reverse with | nil => rfl | cons b _ => cases b <;> rfl

theorem decodeNat_eq_value (ds : List Bool) :
    Computability.decodeNat ds = Binary.value (normalizeDecodeNatBits ds) := by
  have hpos : ∀ l : List Bool, l ≠ [] →
      ((Computability.decodePosNum l : PosNum) : ℕ) = Binary.value (normalizeDecodeNatBits l) := by
    intro l; induction l with
    | nil => intro h; exact absurd rfl h
    | cons b bs ih =>
      intro _
      cases bs with
      | nil => cases b <;> rfl
      | cons b2 bs2 =>
        have hne : b2 :: bs2 ≠ [] := List.cons_ne_nil _ _
        have hih := ih hne
        have hnorm : normalizeDecodeNatBits (b :: b2 :: bs2) = b :: normalizeDecodeNatBits (b2 :: bs2) := by
          unfold normalizeDecodeNatBits
          have hrev : (b :: b2 :: bs2).reverse = (b2 :: bs2).reverse ++ [b] := by simp
          rw [hrev]
          cases hr : (b2 :: bs2).reverse with
          | nil => exfalso; exact hne (List.reverse_eq_nil_iff.mp hr)
          | cons c cs => cases c <;> simp
        rw [hnorm]
        cases b with
        | false =>
          simp only [Computability.decodePosNum, PosNum.cast_bit0, Binary.value, Bool.toNat_false, hih]; omega
        | true =>
          simp only [Computability.decodePosNum, hne, ite_false, PosNum.cast_bit1, Binary.value, Bool.toNat_true, hih]; omega
  cases ds with
  | nil => rfl
  | cons b bs =>
    unfold Computability.decodeNat Computability.decodeNum
    simp only [List.cons_ne_nil, ite_false]
    have hnp : ∀ p : PosNum, (((p : Num) : ℕ)) = (p : ℕ) := fun p => by
      induction p with
      | one => rfl
      | bit0 q ih =>
        have h1 : (((PosNum.bit0 q : PosNum) : Num) : ℕ) = 2 * (((q : Num) : ℕ)) := by
          rw [PosNum.cast_bit0]; simp [Num.cast_add, two_mul]
        rw [h1, ih, PosNum.cast_bit0]; ring
      | bit1 q ih =>
        have h1 : (((PosNum.bit1 q : PosNum) : Num) : ℕ) = 2 * (((q : Num) : ℕ)) + 1 := by
          rw [PosNum.cast_bit1]; simp [Num.cast_add, two_mul]
        rw [h1, ih, PosNum.cast_bit1]; ring
    rw [hnp]
    exact hpos (b :: bs) (List.cons_ne_nil _ _)

/-! ## Unary parameter calculators -/

def reductionRoundsUnary (N_u : List Bool) : List Bool :=
  List.replicate ((N_u.length + 1) * (N_u.length * N_u.length + 1)) true
theorem reductionRoundsUnary_length (N_u : List Bool) :
    (reductionRoundsUnary N_u).length = reductionRounds N_u.length := by simp [reductionRoundsUnary, reductionRounds]
@[bitpoly] theorem reductionRoundsUnary_bitPoly {m : ℕ} {fN : (Fin m → List Bool) → List Bool} (hN : BitPoly fN) :
    BitPoly (fun v => reductionRoundsUnary (fN v)) :=
  (BitPoly.unaryMul (BitPoly.cons true hN) (BitPoly.cons true (BitPoly.unaryMul hN hN))).of_eq fun _ => by simp [reductionRoundsUnary]

def roundPrecisionUnary (N_u b_u : List Bool) : List Bool :=
  true :: (b_u ++ boxWidthUnary (reductionRoundsUnary N_u))
theorem roundPrecisionUnary_length (N_u b_u : List Bool) :
    (roundPrecisionUnary N_u b_u).length = roundPrecision N_u.length b_u.length := by
  change (true :: (b_u ++ boxWidthUnary (reductionRoundsUnary N_u))).length = b_u.length + 1 + (Nat.log2 (reductionRounds N_u.length + 1) + 1)
  simp only [List.length_cons, List.length_append, boxWidthUnary_length, reductionRoundsUnary_length]; omega
@[bitpoly] theorem roundPrecisionUnary_bitPoly {m : ℕ} {fN fb : (Fin m → List Bool) → List Bool}
    (hN : BitPoly fN) (hb : BitPoly fb) : BitPoly (fun v => roundPrecisionUnary (fN v) (fb v)) := by bitpoly

def rankCapUnary (N_u : List Bool) : List Bool :=
  List.replicate (N_u.length * N_u.length * (2 * N_u.length + 1)) true
@[bitpoly] theorem rankCapUnary_bitPoly {m : ℕ} {fN : (Fin m → List Bool) → List Bool} (hN : BitPoly fN) :
    BitPoly (fun v => rankCapUnary (fN v)) :=
  (BitPoly.unaryMul (BitPoly.unaryMul hN hN) (BitPoly.cons true (BitPoly.append hN hN))).of_eq fun _ => by
    apply List.ext_getElem
    · simp only [rankCapUnary, List.length_replicate, List.length_append, List.length_cons]; ring
    · intros; simp [rankCapUnary]

def principalWidthUnary (N_u e_u : List Bool) : List Bool :=
  (N_u ++ N_u) ++ boxWidthUnary ((N_u ++ N_u) ++ rankCapUnary N_u) ++ (true :: true :: e_u)
theorem principalWidthUnary_length (N_u e_u : List Bool) :
    (principalWidthUnary N_u e_u).length = principalWidth N_u.length e_u.length := by
  unfold principalWidthUnary principalWidth rankCapUnary
  simp only [List.length_append, List.length_cons, List.length_replicate, boxWidthUnary_length]
  rw [show N_u.length + N_u.length = 2 * N_u.length by omega]; rfl
@[bitpoly] theorem principalWidthUnary_bitPoly {m : ℕ} {fN fe : (Fin m → List Bool) → List Bool}
    (hN : BitPoly fN) (he : BitPoly fe) : BitPoly (fun v => principalWidthUnary (fN v) (fe v)) := by bitpoly

def isolationCapUnary (N_u : List Bool) : List Bool :=
  let n2 := List.replicate (N_u.length * N_u.length) true
  let inner := (N_u ++ N_u) ++ (n2 ++ n2)
  let p := List.replicate (n2.length * inner.length) true
  p ++ p
def isolationWidthUnary (N_u : List Bool) : List Bool := boxWidthUnary (isolationCapUnary N_u)
theorem isolationWidthUnary_length (N_u : List Bool) :
    (isolationWidthUnary N_u).length = isolationWidth N_u.length := by
  change (boxWidthUnary (isolationCapUnary N_u)).length = Nat.log2 (N_u.length * N_u.length * (2 * N_u.length + 2 * N_u.length * N_u.length) * 2 + 1) + 1
  unfold isolationCapUnary
  simp only [boxWidthUnary_length, List.length_append, List.length_replicate]; congr 2; congr 1; ring
@[bitpoly] theorem isolationWidthUnary_bitPoly {m : ℕ} {fN : (Fin m → List Bool) → List Bool} (hN : BitPoly fN) :
    BitPoly (fun v => isolationWidthUnary (fN v)) := by
  have hn2 := BitPoly.unaryMul hN hN
  have hp := BitPoly.unaryMul hn2 (BitPoly.append (BitPoly.append hN hN) (BitPoly.append hn2 hn2))
  exact boxWidthUnary_bitPoly (BitPoly.append hp hp)

def retryCountUnary (e_u : List Bool) : List Bool := true :: true :: true :: e_u
theorem retryCountUnary_length (e_u : List Bool) : (retryCountUnary e_u).length = retryCount e_u.length := by
  simp [retryCountUnary, retryCount]
@[bitpoly] theorem retryCountUnary_bitPoly {m : ℕ} {fe : (Fin m → List Bool) → List Bool} (he : BitPoly fe) :
    BitPoly (fun v => retryCountUnary (fe v)) := by bitpoly

def queryCapUnary (N_u : List Bool) : List Bool :=
  let n2 := List.replicate (N_u.length * N_u.length) true
  List.replicate ((true :: (n2 ++ n2)).length * (N_u ++ rankCapUnary N_u).length) true
def multiplierWidthUnary (N_u e_u : List Bool) : List Bool :=
  boxWidthUnary (List.replicate ((retryCountUnary e_u).length * (queryCapUnary N_u).length) true) ++ retryCountUnary e_u
theorem multiplierWidthUnary_length (N_u e_u : List Bool) :
    (multiplierWidthUnary N_u e_u).length = multiplierWidth N_u.length e_u.length := by
  change (boxWidthUnary (List.replicate ((retryCountUnary e_u).length * (queryCapUnary N_u).length) true) ++ retryCountUnary e_u).length =
    (Nat.log2 (retryCount e_u.length * ((1 + 2 * N_u.length * N_u.length) * (N_u.length + N_u.length * N_u.length * (2 * N_u.length + 1))) + 1) + 1) + (e_u.length + 3)
  unfold queryCapUnary rankCapUnary retryCountUnary retryCount
  simp only [List.length_append, List.length_cons, List.length_replicate, boxWidthUnary_length]
  congr 1; congr 2; congr 1; ring
@[bitpoly] theorem multiplierWidthUnary_bitPoly {m : ℕ} {fN fe : (Fin m → List Bool) → List Bool}
    (hN : BitPoly fN) (he : BitPoly fe) : BitPoly (fun v => multiplierWidthUnary (fN v) (fe v)) := by
  have hn2 := BitPoly.unaryMul hN hN
  have hq := BitPoly.unaryMul (BitPoly.cons true (BitPoly.append hn2 hn2)) (BitPoly.append hN (rankCapUnary_bitPoly hN))
  exact BitPoly.append (boxWidthUnary_bitPoly (BitPoly.unaryMul (retryCountUnary_bitPoly he) hq)) (retryCountUnary_bitPoly he)

def initializationBitsUnary (k_u n_u w_u : List Bool) : List Bool :=
  let v2 := (k_u ++ n_u) ++ (k_u ++ n_u)
  List.replicate ((v2.length * v2.length) * w_u.length) true
theorem initializationBitsUnary_length (k_u n_u w_u : List Bool) :
    (initializationBitsUnary k_u n_u w_u).length = initializationBits k_u.length n_u.length w_u.length := by
  unfold initializationBitsUnary initializationBits; simp only [List.length_replicate, List.length_append]; ring
@[bitpoly] theorem initializationBitsUnary_bitPoly {m : ℕ} {fk fn fw : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hw : BitPoly fw) :
    BitPoly (fun v => initializationBitsUnary (fk v) (fn v) (fw v)) := by
  have hv := BitPoly.append hk hn; have hv2 := BitPoly.append hv hv
  exact (BitPoly.unaryMul (BitPoly.unaryMul hv2 hv2) hw).of_eq fun _ => by simp [initializationBitsUnary]

def attemptBitsUnary (k_u n_u t_u a_u c_u d_u L_u : List Bool) : List Bool :=
  let kn := k_u ++ n_u; let kn2 := List.replicate (kn.length * kn.length) true
  let k2n := k_u ++ n_u ++ n_u; let k2n2 := List.replicate (k2n.length * k2n.length) true
  let A := List.replicate (kn2.length * t_u.length) true
  let B := List.replicate (kn2.length * a_u.length) true
  let C := List.replicate (kn2.length * c_u.length) true
  let D := List.replicate (k2n2.length * d_u.length) true
  A ++ (List.replicate (L_u.length * (B ++ C).length) true ++ D)
theorem attemptBitsUnary_length (k_u n_u t_u a_u c_u d_u L_u : List Bool) :
    (attemptBitsUnary k_u n_u t_u a_u c_u d_u L_u).length =
      attemptBits k_u.length n_u.length t_u.length a_u.length c_u.length d_u.length L_u.length := by
  unfold attemptBitsUnary attemptBits; simp only [List.length_append, List.length_replicate]; ring
@[bitpoly] theorem attemptBitsUnary_bitPoly {m : ℕ} {fk fn ft fa fc fd fL : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (ha : BitPoly fa)
    (hc : BitPoly fc) (hd : BitPoly fd) (hL : BitPoly fL) :
    BitPoly (fun v => attemptBitsUnary (fk v) (fn v) (ft v) (fa v) (fc v) (fd v) (fL v)) := by bitpoly

def roundBitsUnary (N_u b_u : List Bool) : List Bool :=
  let e_u := roundPrecisionUnary N_u b_u; let t_u := principalWidthUnary N_u e_u
  attemptBitsUnary [] N_u t_u (isolationWidthUnary N_u) (multiplierWidthUnary N_u e_u) t_u (retryCountUnary e_u)
theorem roundBitsUnary_length (N_u b_u : List Bool) :
    (roundBitsUnary N_u b_u).length = roundBits N_u.length b_u.length := by
  unfold roundBitsUnary roundBits
  rw [attemptBitsUnary_length, principalWidthUnary_length, isolationWidthUnary_length,
    multiplierWidthUnary_length, retryCountUnary_length, roundPrecisionUnary_length]; rfl
@[bitpoly] theorem roundBitsUnary_bitPoly {m : ℕ} {fN fb : (Fin m → List Bool) → List Bool}
    (hN : BitPoly fN) (hb : BitPoly fb) : BitPoly (fun v => roundBitsUnary (fN v) (fb v)) := by bitpoly

def normalizedInternalBoundUnary (k_u : List Bool) : List Bool :=
  let c2 := List.replicate (k_u.length.choose 2) true
  let k2 := (List.replicate k_u.length true).tail.tail
  List.replicate ((c2 ++ c2).length * (List.replicate ((k_u ++ k_u).length * k2.length) true ++ c2).length) true
theorem normalizedInternalBoundUnary_length (k_u : List Bool) :
    (normalizedInternalBoundUnary k_u).length = normalizedInternalBound k_u.length := by
  unfold normalizedInternalBoundUnary normalizedInternalBound
  have ht : ((List.replicate k_u.length true).tail.tail).length = k_u.length - 2 := by
    cases h : k_u.length with | zero => rfl | succ a => cases a with | zero => rfl | succ b => simp [List.replicate_succ]
  simp only [List.length_replicate, List.length_append, ht]; ring
@[bitpoly] theorem normalizedInternalBoundUnary_bitPoly {m : ℕ} {fk : (Fin m → List Bool) → List Bool} (hk : BitPoly fk) :
    BitPoly (fun v => normalizedInternalBoundUnary (fk v)) := by bitpoly

def profileExponentBoundUnary (k_u r_u : List Bool) : List Bool :=
  (k_u.tail ++ k_u.tail) ++ (r_u ++ r_u)
theorem profileExponentBoundUnary_length (k_u r_u : List Bool) :
    (profileExponentBoundUnary k_u r_u).length = profileExponentBound k_u.length r_u.length := by
  unfold profileExponentBoundUnary profileExponentBound; simp only [List.length_append, List.length_tail]; omega
@[bitpoly] theorem profileExponentBoundUnary_bitPoly {m : ℕ} {fk fr : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hr : BitPoly fr) : BitPoly (fun v => profileExponentBoundUnary (fk v) (fr v)) := by bitpoly

/-! ## Fixed-width signed arithmetic and canonical state encoding -/

def padSignedZero (w : List Bool) : List Bool := padSigned w []
def padSignedOfUnary (w u : List Bool) : List Bool := padSigned w (false :: encodeNatUnary u)
theorem padSignedOfUnary_val (w u : List Bool) (hu : u.length < 2 ^ w.length) :
    signedBitsVal (padSignedOfUnary w u) = (u.length : ℤ) := by
  unfold padSignedOfUnary
  rw [BitPolyBird.padSigned_val_of_lt w _ (by simp only [signedBitsVal, Int.natAbs_natCast, encodeNatUnary_value]; exact hu)]
  simp [signedBitsVal, encodeNatUnary_value]
@[bitpoly] theorem padSignedOfUnary_bitPoly {m : ℕ} {fw fu : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hu : BitPoly fu) : BitPoly (fun v => padSignedOfUnary (fw v) (fu v)) := by bitpoly

def padSignedAdd (w a b : List Bool) : List Bool := padSigned w (signedAddBits a b)
theorem padSignedAdd_length (w a b : List Bool) : (padSignedAdd w a b).length = w.length + 1 := padSigned_length w _
theorem padSignedAdd_val (w a b : List Bool) (h : (signedBitsVal a + signedBitsVal b).natAbs < 2 ^ w.length) :
    signedBitsVal (padSignedAdd w a b) = signedBitsVal a + signedBitsVal b := by
  unfold padSignedAdd; rw [BitPolyBird.padSigned_val_of_lt w _ (by simpa [signedAddBits_val] using h), signedAddBits_val]
@[bitpoly] theorem padSignedAdd_bitPoly {m : ℕ} {fw fa fb : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ha : BitPoly fa) (hb : BitPoly fb) : BitPoly (fun v => padSignedAdd (fw v) (fa v) (fb v)) := by bitpoly

def signedLtBits (a b : List Bool) : List Bool :=
  let diff := signedAddBits a (signedNegBits b)
  boolAnd (boolNot (signedIsZeroBits diff)) (match diff with | true :: _ => [true] | _ => [])
theorem signedLtBits_eq (a b : List Bool) :
    signedLtBits a b = if signedBitsVal a < signedBitsVal b then [true] else [] := by
  unfold signedLtBits; dsimp only
  have hd : signedBitsVal (signedAddBits a (signedNegBits b)) = signedBitsVal a - signedBitsVal b := by
    simp [signedAddBits_val, signedNegBits_val, sub_eq_add_neg]
  rw [signedIsZeroBits_eq, hd]
  generalize hdeq : signedAddBits a (signedNegBits b) = d
  rw [hdeq] at hd
  cases d with
  | nil =>
    have hz : signedBitsVal a - signedBitsVal b = 0 := by rw [← hd]; rfl
    have hlt : ¬ signedBitsVal a < signedBitsVal b := by omega
    simp [hlt, hz, boolNot, boolAnd]
  | cons neg mag =>
    cases neg with
    | false =>
      have hge : 0 ≤ signedBitsVal a - signedBitsVal b := by rw [← hd]; simp [signedBitsVal]
      have hlt : ¬ signedBitsVal a < signedBitsVal b := by omega
      simp only [hlt, ite_false]; split_ifs <;> rfl
    | true =>
      have hle : signedBitsVal a - signedBitsVal b ≤ 0 := by rw [← hd]; simp [signedBitsVal]
      by_cases hz : signedBitsVal a - signedBitsVal b = 0
      · have hlt : ¬ signedBitsVal a < signedBitsVal b := by omega
        simp [hz, hlt, boolNot, boolAnd]
      · have hlt : signedBitsVal a < signedBitsVal b := by omega
        simp [hz, hlt, boolNot, boolAnd]
@[bitpoly] theorem signedLtBits_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool} (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => signedLtBits (fa v) (fb v)) := by
  have hd := signedAddBits_bitPoly ha (signedNegBits_bitPoly hb)
  have hneg : BitPoly (fun v => match signedAddBits (fa v) (signedNegBits (fb v)) with | true :: _ => [true] | _ => []) := by
    refine (BitPoly.cond hd (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])).of_eq fun v => ?_
    cases signedAddBits (fa v) (signedNegBits (fb v)) with | nil => rfl | cons b _ => cases b <;> rfl
  exact BitPoly.boolAnd (BitPoly.boolNot (signedIsZeroBits_bitPoly hd)) hneg

def signedLeBits (a b : List Bool) : List Bool := boolNot (signedLtBits b a)
theorem signedLeBits_eq (a b : List Bool) : signedLeBits a b = if signedBitsVal a ≤ signedBitsVal b then [true] else [] := by
  unfold signedLeBits; rw [signedLtBits_eq]; split_ifs <;> simp [boolNot] <;> omega
@[bitpoly] theorem signedLeBits_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool} (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => signedLeBits (fa v) (fb v)) := by bitpoly

def signedEqBits (a b : List Bool) : List Bool := signedIsZeroBits (signedAddBits a (signedNegBits b))
theorem signedEqBits_eq (a b : List Bool) : signedEqBits a b = if signedBitsVal a = signedBitsVal b then [true] else [] := by
  unfold signedEqBits; rw [signedIsZeroBits_eq, signedAddBits_val, signedNegBits_val]; split_ifs <;> first | rfl | omega
@[bitpoly] theorem signedEqBits_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool} (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => signedEqBits (fa v) (fb v)) := by bitpoly

def sMatGet (n_u w M i_u j_u : List Bool) : List Bool :=
  sliceAt (true :: w) (sliceAt (List.replicate (n_u.length * (w.length + 1)) true) M i_u) j_u
@[bitpoly] theorem sMatGet_bitPoly {m : ℕ} {fn fw fM fi fj : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hw : BitPoly fw) (hM : BitPoly fM) (hi : BitPoly fi) (hj : BitPoly fj) :
    BitPoly (fun v => sMatGet (fn v) (fw v) (fM v) (fi v) (fj v)) :=
  sliceAt_bitPoly (BitPoly.cons true hw) (sliceAt_bitPoly (BitPoly.unaryMul hn (BitPoly.cons true hw)) hM hi) hj

def signedSumLoop (w : List Bool) (f : List Bool → List Bool) : List Bool → List Bool
  | [] => padSignedZero w
  | _ :: cs => padSignedAdd w (signedSumLoop w f cs) (f cs)

@[bitpoly] theorem signedSumLoop_bitPoly {m : ℕ} {fw fcl : (Fin m → List Bool) → List Bool}
    {ff : (Fin (m + 1) → List Bool) → List Bool} (hw : BitPoly fw) (hf : BitPoly ff) (hcl : BitPoly fcl) :
    BitPoly (fun v => signedSumLoop (fw v) (fun k_u => ff (Fin.cons k_u v)) (fcl v)) := by
  have hw2 : BitPoly (fun w : Fin (m + 2) → List Bool => fw (Fin.tail (Fin.tail w))) :=
    (BitPoly.comp hw (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)).of_eq fun _ => rfl
  have hfk : BitPoly (fun w : Fin (m + 2) → List Bool => ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
    refine (BitPoly.comp hf (hs := fun i w => match i with | ⟨0, _⟩ => w 0 | ⟨j + 1, hj⟩ => w ⟨j + 2, by omega⟩) ?_).of_eq fun w => ?_
    · intro i; cases i using Fin.cases with | zero => exact BitPoly.proj 0 | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
    · congr 1; funext i; cases i using Fin.cases <;> rfl
  have hfl := fixedLoop_bitPoly (BitPoly.cons true hw) (padSigned_bitPoly hw (BitPoly.nil (m := m)))
    (padSignedAdd_bitPoly hw2 (BitPoly.proj (m := m + 2) 1) hfk) hcl
  refine hfl.of_eq fun v => ?_
  have hraw : ∀ cl : List Bool,
      rawLoop (padSignedZero (fw v)) (fun cs st => padSignedAdd (fw v) st (ff (Fin.cons cs v))) cl =
        signedSumLoop (fw v) (fun k_u => ff (Fin.cons k_u v)) cl := by
    intro cl; induction cl with | nil => rfl | cons _ cs ih => simp only [rawLoop, signedSumLoop, ih]
  simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
  rw [fixedLoop_eq_rawLoop]
  · exact hraw (fcl v)
  · simp [padSigned_length]
  · intro _ _ _ _; simp [padSignedAdd_length]

def encodeAdjAsState (k_u n_u adj : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  true :: (List.replicate n_u.length true ++ [false]) ++ (countTrue adj ++ [false]) ++
    concatRows (fun x_u =>
      concatRows (fun y_u =>
        iteBits (nthBit adj (List.replicate (x_u.length * v_u.length) true ++ y_u))
          ((List.replicate x_u.length true ++ [false]) ++ (List.replicate y_u.length true ++ [false]))
          []) v_u) v_u

@[bitpoly] theorem encodeAdjAsState_bitPoly {m : ℕ} {fk fn fa : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ha : BitPoly fa) :
    BitPoly (fun v => encodeAdjAsState (fk v) (fn v) (fa v)) := by bitpoly

private theorem countTrue_adjRep_eq {k n : ℕ} (G : EdgeListGraph k n) (adj : List Bool)
    (hrep : RandomizedRestoration.AdjRep G adj) :
    (countTrue adj).length = (canonicalInput G).edges.length := by
  have hadj : adj = (List.finRange (k + n)).flatMap (fun x =>
      List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))) := by
    apply List.ext_getElem
    · rw [hrep.1]
      have hlen : ∀ (l : List (Fin (k + n))) (f : Fin (k + n) → List Bool),
          (∀ x, (f x).length = k + n) → (l.flatMap f).length = l.length * (k + n) := by
        intro l f hf; induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, ih, hf, Nat.succ_mul, Nat.add_comm]
      rw [hlen _ _ (fun _ => List.length_ofFn), List.length_finRange]
    · intro i hi1 hi2
      have hkn_pos : 0 < k + n := by
        by_contra h0; push_neg at h0; rw [hrep.1, Nat.le_zero.mp h0] at hi1; omega
      let x : Fin (k + n) := ⟨i / (k + n), by rw [hrep.1] at hi1; exact Nat.div_lt_of_lt_mul hi1⟩
      let y : Fin (k + n) := ⟨i % (k + n), Nat.mod_lt i hkn_pos⟩
      have hxy : x.val * (k + n) + y.val = i := by dsimp [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod i (k + n)
      have hnb1 : nthBit adj (List.replicate i true) = if adj[i]'hi1 then [true] else [] := by
        rw [nthBit_eq]; simp [List.getElem?_eq_getElem hi1]
      have hnb2 := hrep.2 x y (List.replicate i true) (by simp [hxy])
      have hget : adj[i]'hi1 = G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
        rw [hnb1] at hnb2
        cases h1 : adj[i]'hi1 <;> cases h2 : G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) <;> simp [h1, h2] at hnb2 ⊢
      rw [hget]
      have hfm_get : ∀ (m : ℕ) (f : Fin m → List Bool) (hf : ∀ a, (f a).length = k + n)
          (a : Fin m) (b : Fin (k + n)) (h : a.val * (k + n) + b.val < ((List.finRange m).flatMap f).length),
          ((List.finRange m).flatMap f)[a.val * (k + n) + b.val]'h = (f a)[b.val]'(by rw [hf]; exact b.isLt) := by
        intro m f hf a b h; induction m with
        | zero => exact Fin.elim0 a
        | succ m ihm =>
          have hsplit : (List.finRange (m + 1)).flatMap f =
              ((List.finRange m).map Fin.castSucc).flatMap f ++ f (Fin.last m) := by
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hllen : (((List.finRange m).map Fin.castSucc).flatMap f).length = m * (k + n) := by
            rw [List.flatMap_map]
            have hll : ∀ (l : List (Fin m)) (g : Fin m → List Bool), (∀ t, (g t).length = k + n) →
                (l.flatMap g).length = l.length * (k + n) := by
              intro l g hg; induction l with | nil => simp | cons c cs ihc => simp [List.flatMap_cons, ihc, hg, Nat.succ_mul, Nat.add_comm]
            rw [hll _ _ (fun t => hf t.castSucc), List.length_finRange]
          have h' : a.val * (k + n) + b.val < (((List.finRange m).map Fin.castSucc).flatMap f ++ f (Fin.last m)).length := by
            rwa [← hsplit]
          have hget_eq : ((List.finRange (m + 1)).flatMap f)[a.val * (k + n) + b.val]'h =
              (((List.finRange m).map Fin.castSucc).flatMap f ++ f (Fin.last m))[a.val * (k + n) + b.val]'h' := by
            simp only [hsplit]
          rw [hget_eq]
          clear hget_eq h hsplit
          revert h'
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · intro h'
            rw [List.getElem_append_right (by rw [hllen]; simp [Fin.last])]
            congr 1; rw [hllen]; simp [Fin.last]
          · intro h'
            have hlt : a'.castSucc.val * (k + n) + b.val < (((List.finRange m).map Fin.castSucc).flatMap f).length := by
              rw [hllen]; simp only [Fin.val_castSucc]
              have h1 : (a'.val + 1) * (k + n) ≤ m * (k + n) := Nat.mul_le_mul_right _ a'.isLt
              rw [Nat.add_mul, one_mul] at h1; omega
            rw [List.getElem_append_left hlt]
            have h1 := ihm (fun t => f t.castSucc) (fun t => hf t.castSucc) a' (by simpa [List.flatMap_map] using hlt)
            simpa [List.flatMap_map] using h1
      have hres := hfm_get (k + n) (fun x => List.ofFn (fun y : Fin (k + n) =>
          G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))) (fun _ => List.length_ofFn) x y (by rwa [hxy])
      simp only [List.getElem_ofFn] at hres; convert hres.symm using 1; congr 1; exact hxy.symm
  rw [countTrue_length, hadj]; unfold canonicalInput fromAdjacency EdgeListGraph.edgeCandidates
  have hvis : EdgeListGraph.vertices k n =
      (List.finRange (k + n)).map (fun i => (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm i) := by
    rw [← List.ofFn_eq_map]; apply List.ext_getElem
    · simp [EdgeListGraph.vertices]
    · intro i hi1 hi2; simp only [EdgeListGraph.vertices, List.getElem_ofFn]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]; exact (finSumFinEquiv_symm_apply_castAdd ⟨i, hik⟩).symm
      · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]
        have hi_lt : i < k + n := by rw [List.length_ofFn] at hi2; exact hi2
        rw [show (⟨i, hi_lt⟩ : Fin (k + n)) = Fin.natAdd k ⟨i - k, by omega⟩ from Fin.ext (by simp; omega), finSumFinEquiv_symm_apply_natAdd]
  rw [hvis]; simp only [List.flatMap_map, List.map_map, Function.comp_def]
  have hcount_flat : ∀ (l : List (Fin (k + n))) (f : Fin (k + n) → List Bool),
      (l.flatMap f).count true = (l.map (fun x => (f x).count true)).sum := by
    intro l f; induction l with | nil => simp | cons a as ih => simp [List.count_append, ih]
  have hlen_filter_flat : ∀ (l : List (Fin (k + n))) (f : Fin (k + n) → List (EdgeListGraph.Edge k n)) (p : EdgeListGraph.Edge k n → Bool),
      ((l.flatMap f).filter p).length = (l.map (fun x => ((f x).filter p).length)).sum := by
    intro l f p; induction l with | nil => simp | cons a as ih => simp [List.filter_append, ih]
  rw [hcount_flat, hlen_filter_flat]; congr 1; apply List.map_congr_left; intro x _
  rw [List.ofFn_eq_map, List.count_eq_length_filter]; simp only [List.filter_map, List.length_map, Function.comp_def]
  congr 1; apply List.filter_congr; intro y _; simp

theorem encodeAdjAsState_eq {k n : ℕ} (G : EdgeListGraph k n) (adj k_u n_u : List Bool)
    (hrep : RandomizedRestoration.AdjRep G adj) (hk : k_u.length = k) (hn : n_u.length = n) :
    encodeAdjAsState k_u n_u adj = AdaptiveBits.encodeState (some ⟨n, canonicalInput G⟩) := by
  have hcnt : countTrue adj = List.replicate (canonicalInput G).edges.length true := by
    have hrep_t : ∀ xs : List Bool, countTrue xs = List.replicate (countTrue xs).length true := by
      intro xs; induction xs with
      | nil => rfl
      | cons b bs ih => cases b with | false => exact ih | true => simp only [countTrue, List.length_cons, List.replicate_succ]; exact congrArg (true :: ·) ih
    rw [hrep_t adj, countTrue_adjRep_eq G adj hrep]
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hedges_eq :
      concatRows (fun x_u => concatRows (fun y_u =>
        iteBits (nthBit adj (List.replicate (x_u.length * (k_u ++ n_u).length) true ++ y_u))
          ((List.replicate x_u.length true ++ [false]) ++ (List.replicate y_u.length true ++ [false])) []) (k_u ++ n_u)) (k_u ++ n_u) =
      (canonicalInput G).edges.flatMap (fun e =>
        (List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.1).val true ++ [false]) ++
        (List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.2).val true ++ [false])) := by
    rw [RandomizedRestoration.concatRows_eq_flatMap _ (fun xi =>
      if hx : xi < k + n then (List.finRange (k + n)).flatMap (fun y =>
        if G.adjacent (finSumFinEquiv.symm ⟨xi, hx⟩) (finSumFinEquiv.symm y) then
          (List.replicate xi true ++ [false]) ++ (List.replicate y.val true ++ [false]) else []) else [])]
    · rw [hv]; unfold canonicalInput fromAdjacency EdgeListGraph.edgeCandidates
      have hvis : EdgeListGraph.vertices k n =
          (List.finRange (k + n)).map (fun i => (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm i) := by
        rw [← List.ofFn_eq_map]; apply List.ext_getElem
        · simp [EdgeListGraph.vertices]
        · intro i hi1 hi2; simp only [EdgeListGraph.vertices, List.getElem_ofFn]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]; exact (finSumFinEquiv_symm_apply_castAdd ⟨i, hik⟩).symm
          · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn, List.getElem_ofFn]
            have hi_lt : i < k + n := by rw [List.length_ofFn] at hi2; exact hi2
            rw [show (⟨i, hi_lt⟩ : Fin (k + n)) = Fin.natAdd k ⟨i - k, by omega⟩ from Fin.ext (by simp; omega), finSumFinEquiv_symm_apply_natAdd]
      rw [hvis]; simp only [List.flatMap_map, List.map_map, Function.comp_def, List.filter_flatMap, List.flatMap_assoc]
      congr 1; funext x; rw [dif_pos x.isLt, List.filter_map, List.flatMap_map]
      have hfm : ∀ (l : List (Fin (k + n))) (p : Fin (k + n) → Bool) (f : Fin (k + n) → List Bool),
          (l.filter p).flatMap f = l.flatMap (fun y => if p y then f y else []) := by
        intro l p f; induction l with | nil => rfl | cons a as ih => cases hp : p a <;> simp [List.filter_cons, hp, ih]
      rw [hfm]
      have hcongr : ∀ (l : List (Fin (k + n))) (f g : Fin (k + n) → List Bool), (∀ a, f a = g a) → l.flatMap f = l.flatMap g := by
        intro l f g h; induction l with | nil => rfl | cons a as ih => simp [h a, ih]
      apply hcongr; intro y; simp only [Function.comp_def, Equiv.apply_symm_apply]
    · intro u hu
      have hx : u.length < k + n := by omega
      rw [dif_pos hx]
      have hinner := RandomizedRestoration.concatRows_eq_flatMap
        (fun y_u => iteBits (nthBit adj (List.replicate (u.length * (k_u ++ n_u).length) true ++ y_u))
          ((List.replicate u.length true ++ [false]) ++ (List.replicate y_u.length true ++ [false])) [])
        (fun yi => if hy : yi < k + n then
          if G.adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨yi, hy⟩) then
            (List.replicate u.length true ++ [false]) ++ (List.replicate yi true ++ [false]) else [] else [])
        (k_u ++ n_u)
        (fun w hw => by
          have hy : w.length < k + n := by omega
          rw [dif_pos hy, hrep.2 ⟨u.length, hx⟩ ⟨w.length, hy⟩ (List.replicate (u.length * (k_u ++ n_u).length) true ++ w) (by simp [hv])]
          cases G.adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨w.length, hy⟩) <;> simp [iteBits])
      rw [hinner]
      generalize (k_u ++ n_u).length = L at hv ⊢
      subst hv
      have hcongr : ∀ (l : List (Fin (k + n))) (f g : Fin (k + n) → List Bool), (∀ a, f a = g a) → l.flatMap f = l.flatMap g := by
        intro l f g h; induction l with | nil => rfl | cons a as ih => simp [h a, ih]
      apply hcongr; intro y; rw [dif_pos y.isLt]
  unfold encodeAdjAsState; dsimp only; rw [hedges_eq, hn, hcnt]
  have hcat : AdaptiveBits.encodeState (some ⟨n, canonicalInput G⟩) =
      (true :: (List.replicate n true ++ [false]) ++ (List.replicate (canonicalInput G).edges.length true ++ [false])) ++
      (canonicalInput G).edges.flatMap (fun e =>
        (List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.1).val true ++ [false]) ++
        (List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.2).val true ++ [false])) := by
    unfold AdaptiveBits.encodeState; simp only [List.cons_append]
    congr 1
    change (List.replicate n true ++ [false]) ++ (List.replicate (canonicalInput G).edges.length true ++ [false]) ++ _ = _
    simp only [List.append_assoc]
    congr 1; congr 1; congr 1; congr 1
    generalize (canonicalInput G).edges = es
    induction es with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨a, b⟩
      change ((List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) a).val true ++ [false]) ++
        (List.replicate ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) b).val true ++ [false])) ++ _ = _
      rw [ih]; simp only [List.flatMap_cons, List.append_assoc]
  rw [hcat]

end BitPolyUtils
end MMN.RandomizedQuartic
