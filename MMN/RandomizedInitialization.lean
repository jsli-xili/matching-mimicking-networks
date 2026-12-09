/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyMatching
import MMN.RandomizedBitProgram
import MMN.BitPolyTactic

/-! # Bit complexity of randomized initialization

The initialization stage belongs to `BitPoly`.
-/

namespace MMN.RandomizedQuartic
namespace RandomizedInitialization

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching

def decodeBinaryNatCheck (xs : List Bool) : List Bool :=
  let okLen := readUnaryOk xs
  let len_u := readUnaryVal xs
  let ys := readUnaryRest xs
  iteBits (boolAnd okLen (unaryLe len_u ys)) (packPair [true] (ys.drop len_u.length)) (packPair [] [])

@[bitpoly] theorem decodeBinaryNatCheck_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool} (hx : BitPoly fx) :
    BitPoly (fun v => decodeBinaryNatCheck (fx v)) := by bitpoly

theorem decodeBinaryNatCheck_spec (xs : List Bool) :
    match BitProgram.decodeBinaryNat xs with
    | none => unpackFst (decodeBinaryNatCheck xs) = []
    | some (_, rest) => unpackFst (decodeBinaryNatCheck xs) = [true] ∧ unpackSnd (decodeBinaryNatCheck xs) = rest := by
  have hru := RandomizedRestoration.readUnary_spec xs
  rw [BitProgram.decodeBinaryNat_eq_readUnary]; unfold decodeBinaryNatCheck
  cases hr : AdaptiveBits.readUnary xs with
  | none => rw [hr] at hru; simp [hru, boolAnd, iteBits]
  | some p =>
    rcases p with ⟨len, ys⟩; rw [hr] at hru; rcases hru with ⟨hok, hlen, hrest⟩
    dsimp only; rw [hok, hrest, unaryLe_eq, hlen]
    by_cases hle : len ≤ ys.length <;> simp [hle, boolAnd, iteBits, hlen]

def decodeBinaryNatBounded (cap xs : List Bool) : List Bool :=
  let okLen := readUnaryOk xs; let len_u := readUnaryVal xs; let ys := readUnaryRest xs
  let dec := binToUnaryBounded cap (normalizeDecodeNatBits (ys.take len_u.length))
  iteBits (boolAnd (boolAnd okLen (unaryLe len_u ys)) (unpackFst dec))
    (packPair [true] (packPair (unpackSnd dec) (ys.drop len_u.length))) (packPair [] (packPair [] []))

@[bitpoly] theorem decodeBinaryNatBounded_bitPoly {m : ℕ} {fcap fx : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hx : BitPoly fx) :
    BitPoly (fun v => decodeBinaryNatBounded (fcap v) (fx v)) := by bitpoly

theorem decodeBinaryNatBounded_spec (cap xs : List Bool) :
    match BitProgram.decodeBinaryNat xs with
    | none => unpackFst (decodeBinaryNatBounded cap xs) = []
    | some (val, rest) =>
      if val ≤ cap.length then
        unpackFst (decodeBinaryNatBounded cap xs) = [true] ∧
        (unpackFst (unpackSnd (decodeBinaryNatBounded cap xs))).length = val ∧
        unpackSnd (unpackSnd (decodeBinaryNatBounded cap xs)) = rest
      else unpackFst (decodeBinaryNatBounded cap xs) = [] := by
  have hru := RandomizedRestoration.readUnary_spec xs
  rw [BitProgram.decodeBinaryNat_eq_readUnary]; unfold decodeBinaryNatBounded
  cases hr : AdaptiveBits.readUnary xs with
  | none => rw [hr] at hru; simp [hru, boolAnd, iteBits]
  | some p =>
    rcases p with ⟨len, ys⟩; rw [hr] at hru; rcases hru with ⟨hok, hlen, hrest⟩
    dsimp only; rw [hok, hrest, unaryLe_eq, hlen]
    by_cases hle : len ≤ ys.length
    · simp only [hle, ite_true, Bind.bind, Option.bind, boolAnd]
      have hdec := binToUnaryBounded_spec cap (normalizeDecodeNatBits (ys.take len)); rw [decodeNat_eq_value]
      by_cases hv : Binary.value (normalizeDecodeNatBits (ys.take len)) ≤ cap.length
      · rw [if_pos hv] at hdec ⊢; rcases hdec with ⟨h1, h2⟩; rw [h1]; simp [boolAnd, iteBits, h2]
      · rw [if_neg hv] at hdec ⊢; rw [hdec]; simp [boolAnd, iteBits]
    · simp [hle, boolAnd, iteBits]

private theorem decodeBinaryNatBounded_rest_le (cap xs : List Bool) :
    (unpackSnd (unpackSnd (decodeBinaryNatBounded cap xs))).length ≤ xs.length := by
  unfold decodeBinaryNatBounded; dsimp only
  cases boolAnd (boolAnd (readUnaryOk xs) (unaryLe (readUnaryVal xs) (readUnaryRest xs)))
      (unpackFst (binToUnaryBounded cap (normalizeDecodeNatBits ((readUnaryRest xs).take (readUnaryVal xs).length)))) with
  | nil => simp [iteBits]
  | cons b _ =>
    cases b with
    | false => simp [iteBits]
    | true =>
      simp only [iteBits, unpackSnd_packPair]
      unfold readUnaryRest; simp only [List.length_drop, List.length_tail]; omega

def scanBinEdgesStep (cap v_u st : List Bool) : List Bool :=
  let ok := unpackFst st; let zs := unpackSnd st
  iteBits ok
    (let da := decodeBinaryNatBounded cap zs
     let okA := boolAnd (unpackFst da) (unaryLt (unpackFst (unpackSnd da)) v_u)
     let db := decodeBinaryNatBounded cap (unpackSnd (unpackSnd da))
     let okB := boolAnd (unpackFst db) (unaryLt (unpackFst (unpackSnd db)) v_u)
     iteBits (boolAnd okA okB) (packPair [true] (unpackSnd (unpackSnd db))) (packPair [] []))
    (packPair [] [])

@[bitpoly] theorem scanBinEdgesStep_bitPoly {m : ℕ} {fcap fv fst : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hv : BitPoly fv) (hst : BitPoly fst) :
    BitPoly (fun v => scanBinEdgesStep (fcap v) (fv v) (fst v)) := by bitpoly

def scanBinEdgesState (cap v_u m_u zs : List Bool) : List Bool :=
  fixedLoop (true :: true :: true :: true :: zs) (packPair [true] zs) (fun _ st => scanBinEdgesStep cap v_u st) m_u

@[bitpoly] theorem scanBinEdgesState_bitPoly {m : ℕ} {fcap fv fm fz : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hv : BitPoly fv) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun v => scanBinEdgesState (fcap v) (fv v) (fm v) (fz v)) := by bitpoly

theorem scanBinEdgesState_spec {k n : ℕ} (cap v_u m_u zs : List Bool)
    (hv : v_u.length = k + n) (hcap : k + n ≤ cap.length) :
    match BitProgram.decodeBinaryEdges k n m_u.length zs with
    | none => unpackFst (scanBinEdgesState cap v_u m_u zs) = []
    | some (_, rest) => unpackFst (scanBinEdgesState cap v_u m_u zs) = [true] ∧ unpackSnd (scanBinEdgesState cap v_u m_u zs) = rest := by
  let loopCap := true :: true :: true :: true :: zs
  let step := fun (_ : List Bool) (st : List Bool) => scanBinEdgesStep cap v_u st
  have hraw_len : ∀ p : List Bool, (unpackSnd (rawLoop (packPair [true] zs) step p)).length ≤ zs.length ∧
      (rawLoop (packPair [true] zs) step p).length ≤ loopCap.length := by
    intro p; induction p with
    | nil =>
      refine ⟨by simp [rawLoop], by simp only [rawLoop, loopCap, packPair_length, List.length_cons, List.length_nil]; omega⟩
    | cons _ ps ih =>
      rcases ih with ⟨hsnd, _⟩
      have hst_eq : rawLoop (packPair [true] zs) step (true :: ps) = scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ps) := rfl
      change (unpackSnd (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ps))).length ≤ zs.length ∧
        (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ps)).length ≤ loopCap.length
      unfold scanBinEdgesStep; dsimp only
      cases unpackFst (rawLoop (packPair [true] zs) step ps) with
      | nil => simp only [iteBits_false, unpackSnd_packPair, List.length_nil, Nat.zero_le, true_and, packPair_length, loopCap, List.length_cons]; omega
      | cons b _ =>
        cases b with
        | false => simp only [iteBits, unpackSnd_packPair, List.length_nil, Nat.zero_le, true_and, packPair_length, loopCap, List.length_cons]; omega
        | true =>
          simp only [iteBits]
          cases boolAnd
              (boolAnd (unpackFst (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps))))
                (unaryLt (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps))))) v_u))
              (boolAnd (unpackFst (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps)))))))
                (unaryLt (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps)))))))) v_u)) with
          | nil => simp only [iteBits, unpackSnd_packPair, List.length_nil, Nat.zero_le, true_and, packPair_length, loopCap, List.length_cons]; omega
          | cons c _ =>
            cases c with
            | false => simp only [iteBits, unpackSnd_packPair, List.length_nil, Nat.zero_le, true_and, packPair_length, loopCap, List.length_cons]; omega
            | true =>
              simp only [iteBits, unpackSnd_packPair]
              have hr1 := decodeBinaryNatBounded_rest_le cap (unpackSnd (rawLoop (packPair [true] zs) step ps))
              have hr2 := decodeBinaryNatBounded_rest_le cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps)))))
              have hle : (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [true] zs) step ps)))))))).length ≤ zs.length :=
                hr2.trans (hr1.trans hsnd)
              exact ⟨hle, by simp only [packPair_length, List.length_cons, List.length_nil, loopCap]; omega⟩
  have heq : scanBinEdgesState cap v_u m_u zs = rawLoop (packPair [true] zs) step m_u :=
    fixedLoop_eq_rawLoop_of_len loopCap (packPair [true] zs) step m_u (fun p _ => (hraw_len p).2)
  rw [heq]
  have hdec_add : ∀ (a b : ℕ) (s : List Bool),
      BitProgram.decodeBinaryEdges k n (a + b) s =
        (BitProgram.decodeBinaryEdges k n a s).bind (fun p => (BitProgram.decodeBinaryEdges k n b p.2).map (fun q => (p.1 ++ q.1, q.2))) := by
    intro a b; induction a with
    | zero => intro s; simp only [Nat.zero_add, BitProgram.decodeBinaryEdges, Bind.bind, Option.bind]; cases BitProgram.decodeBinaryEdges k n b s <;> rfl
    | succ a ih =>
      intro s; rw [Nat.succ_add]; conv_lhs => rw [BitProgram.decodeBinaryEdges]
      conv_rhs => rw [BitProgram.decodeBinaryEdges]
      cases h1 : BitProgram.decodeBinaryVertex k n s with | none => rfl | some p1 =>
        simp only [Bind.bind, Option.bind]; cases h2 : BitProgram.decodeBinaryVertex k n p1.2 with | none => rfl | some p2 =>
          simp only [Bind.bind, Option.bind, ih p2.2]; cases h3 : BitProgram.decodeBinaryEdges k n a p2.2 with | none => rfl | some p3 =>
            simp only [Bind.bind, Option.bind, Option.map]; cases BitProgram.decodeBinaryEdges k n b p3.2 <;> rfl
  have hstep_one : ∀ (s : List Bool),
      match BitProgram.decodeBinaryEdges k n 1 s with
      | none => unpackFst (scanBinEdgesStep cap v_u (packPair [true] s)) = []
      | some (_, r2) => unpackFst (scanBinEdgesStep cap v_u (packPair [true] s)) = [true] ∧ unpackSnd (scanBinEdgesStep cap v_u (packPair [true] s)) = r2 := by
    intro s; unfold BitProgram.decodeBinaryEdges BitProgram.decodeBinaryVertex scanBinEdgesStep
    simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_true]
    have ha := decodeBinaryNatBounded_spec cap s
    cases h1 : BitProgram.decodeBinaryNat s with
    | none => rw [h1] at ha; simp [ha, boolAnd, iteBits]
    | some p1 =>
      rcases p1 with ⟨va, r1⟩; rw [h1] at ha; dsimp only at ha; simp only [Bind.bind, Option.bind]
      by_cases hltA : va < k + n
      · rw [if_pos (by omega : va ≤ cap.length)] at ha; rcases ha with ⟨hokA, hvalA, hr1⟩
        rw [dif_pos hltA, hokA, unaryLt_eq, hvalA, hv, if_pos hltA, hr1]; simp only [Bind.bind, Option.bind, boolAnd]
        have hb := decodeBinaryNatBounded_spec cap r1
        cases h2 : BitProgram.decodeBinaryNat r1 with
        | none => rw [h2] at hb; simp [hb, boolAnd, iteBits]
        | some p2 =>
          rcases p2 with ⟨vb, r2⟩; rw [h2] at hb; dsimp only at hb; simp only [Bind.bind, Option.bind]
          by_cases hltB : vb < k + n
          · rw [if_pos (by omega : vb ≤ cap.length)] at hb; rcases hb with ⟨hokB, hvalB, hr2⟩
            rw [dif_pos hltB, hokB, unaryLt_eq, hvalB, hv, if_pos hltB, hr2]; simp [BitProgram.decodeBinaryEdges, boolAnd, iteBits, Bind.bind, Option.bind]
          · rw [dif_neg hltB]; by_cases hleB : vb ≤ cap.length
            · rw [if_pos hleB] at hb; rcases hb with ⟨hokB, hvalB, _⟩; rw [hokB, unaryLt_eq, hvalB, hv, if_neg hltB]; simp [boolAnd, iteBits]
            · rw [if_neg hleB] at hb; rw [hb]; simp [boolAnd, iteBits]
      · rw [dif_neg hltA]; by_cases hleA : va ≤ cap.length
        · rw [if_pos hleA] at ha; rcases ha with ⟨hokA, hvalA, _⟩; rw [hokA, unaryLt_eq, hvalA, hv, if_neg hltA]; simp [boolAnd, iteBits]
        · rw [if_neg hleA] at ha; rw [ha]; simp [boolAnd, iteBits]
  clear heq
  induction m_u with
  | nil => simp [BitProgram.decodeBinaryEdges, rawLoop]
  | cons _ ms ih =>
    simp only [List.length_cons]; rw [hdec_add ms.length 1 zs]; dsimp only [rawLoop, step]
    cases hms : BitProgram.decodeBinaryEdges k n ms.length zs with
    | none =>
      rw [hms] at ih; dsimp only at ih
      change unpackFst (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ms)) = []
      unfold scanBinEdgesStep; rw [ih, iteBits_false, unpackFst_packPair]
    | some p =>
      rcases p with ⟨es, r1⟩; rw [hms] at ih; dsimp only at ih; rcases ih with ⟨hok1, hr1⟩
      change match (BitProgram.decodeBinaryEdges k n 1 r1).map (fun q => (es ++ q.1, q.2)) with
        | none => unpackFst (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ms)) = []
        | some (_, rest) => unpackFst (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ms)) = [true] ∧
            unpackSnd (scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ms)) = rest
      have hstep_eq : scanBinEdgesStep cap v_u (rawLoop (packPair [true] zs) step ms) = scanBinEdgesStep cap v_u (packPair [true] r1) := by
        unfold scanBinEdgesStep; rw [hok1, hr1]; simp
      rw [hstep_eq]; have h1 := hstep_one r1
      cases hnext : BitProgram.decodeBinaryEdges k n 1 r1 <;> (rw [hnext] at h1; exact h1)

def binEdgeStreamHasPairStep (cap x_u y_u st : List Bool) : List Bool :=
  let da := decodeBinaryNatBounded cap (unpackSnd st)
  let a := unpackFst (unpackSnd da)
  let db := decodeBinaryNatBounded cap (unpackSnd (unpackSnd da))
  let b := unpackFst (unpackSnd db)
  packPair (boolOr (unpackFst st) (boolOr (boolAnd (unaryEq a x_u) (unaryEq b y_u)) (boolAnd (unaryEq a y_u) (unaryEq b x_u))))
    (unpackSnd (unpackSnd db))

@[bitpoly] theorem binEdgeStreamHasPairStep_bitPoly {m : ℕ} {fcap fx fy fst : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hx : BitPoly fx) (hy : BitPoly fy) (hst : BitPoly fst) :
    BitPoly (fun v => binEdgeStreamHasPairStep (fcap v) (fx v) (fy v) (fst v)) := by bitpoly

def binEdgeStreamAdjBit (cap m_u zs x_u y_u : List Bool) : List Bool :=
  let st := fixedLoop (true :: true :: true :: true :: zs) (packPair [] zs) (fun _ s => binEdgeStreamHasPairStep cap x_u y_u s) m_u
  boolAnd (boolNot (unaryEq x_u y_u)) (unpackFst st)

@[bitpoly] theorem binEdgeStreamAdjBit_bitPoly {m : ℕ} {fcap fm fz fx fy : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hm : BitPoly fm) (hz : BitPoly fz) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => binEdgeStreamAdjBit (fcap v) (fm v) (fz v) (fx v) (fy v)) := by bitpoly

theorem binEdgeStreamAdjBit_spec {k n : ℕ} (cap m_u zs x_u y_u : List Bool)
    (es : List (EdgeListGraph.Edge k n)) (rest : List Bool) (hcap : k + n ≤ cap.length)
    (hre : BitProgram.decodeBinaryEdges k n m_u.length zs = some (es, rest))
    (x y : Fin (k + n)) (hx : x_u.length = x.val) (hy : y_u.length = y.val) :
    (match binEdgeStreamAdjBit cap m_u zs x_u y_u with | true :: _ => true | _ => false) =
      (⟨es⟩ : EdgeListGraph k n).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
  let loopCap := true :: true :: true :: true :: zs
  let step := fun (_ : List Bool) (s : List Bool) => binEdgeStreamHasPairStep cap x_u y_u s
  have hraw_len : ∀ p : List Bool, (unpackSnd (rawLoop (packPair [] zs) step p)).length ≤ zs.length ∧
      (rawLoop (packPair [] zs) step p).length ≤ loopCap.length := by
    intro p; induction p with
    | nil =>
      refine ⟨by simp [rawLoop], by simp only [rawLoop, loopCap, packPair_length, List.length_cons, List.length_nil]; omega⟩
    | cons _ ps ih =>
      rcases ih with ⟨hsnd, _⟩
      change (unpackSnd (binEdgeStreamHasPairStep cap x_u y_u (rawLoop (packPair [] zs) step ps))).length ≤ zs.length ∧
        (binEdgeStreamHasPairStep cap x_u y_u (rawLoop (packPair [] zs) step ps)).length ≤ loopCap.length
      unfold binEdgeStreamHasPairStep; dsimp only
      simp only [unpackSnd_packPair]
      have hr1 := decodeBinaryNatBounded_rest_le cap (unpackSnd (rawLoop (packPair [] zs) step ps))
      have hr2 := decodeBinaryNatBounded_rest_le cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps)))))
      have hle : (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps)))))))).length ≤ zs.length :=
        hr2.trans (hr1.trans hsnd)
      have hbo : ∀ a b : List Bool, (boolOr a b).length ≤ 1 := by
        intro a b; cases a with
        | nil => cases b with | nil => simp [boolOr] | cons c _ => cases c <;> simp [boolOr]
        | cons c _ => cases c with | true => simp [boolOr] | false => cases b with | nil => simp [boolOr] | cons d _ => cases d <;> simp [boolOr]
      refine ⟨hle, ?_⟩
      simp only [packPair_length, loopCap, List.length_cons]
      have hb1 := hbo (unpackFst (rawLoop (packPair [] zs) step ps))
        (boolOr (boolAnd (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps))))) x_u)
          (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps)))))))) y_u))
          (boolAnd (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps))))) y_u)
            (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (unpackSnd (decodeBinaryNatBounded cap (unpackSnd (rawLoop (packPair [] zs) step ps)))))))) x_u)))
      omega
  have heq : fixedLoop loopCap (packPair [] zs) step m_u = rawLoop (packPair [] zs) step m_u :=
    fixedLoop_eq_rawLoop_of_len loopCap (packPair [] zs) step m_u (fun p _ => (hraw_len p).2)
  have hmem : ∀ (p : List Bool) (l : List (EdgeListGraph.Edge k n)) (r : List Bool),
      BitProgram.decodeBinaryEdges k n p.length zs = some (l, r) →
      unpackSnd (rawLoop (packPair [] zs) step p) = r ∧
      unpackFst (rawLoop (packPair [] zs) step p) =
        if (finSumFinEquiv.symm x, finSumFinEquiv.symm y) ∈ l ∨ (finSumFinEquiv.symm y, finSumFinEquiv.symm x) ∈ l then [true] else [] := by
    intro p; induction p with
    | nil => intro l r h; simp only [List.length_nil, BitProgram.decodeBinaryEdges, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp [rawLoop]
    | cons _ ps ih =>
      intro l r h
      have hdec_add : ∀ (a : ℕ) (s : List Bool), BitProgram.decodeBinaryEdges k n (a + 1) s =
          (BitProgram.decodeBinaryEdges k n a s).bind (fun p => (BitProgram.decodeBinaryEdges k n 1 p.2).map (fun q => (p.1 ++ q.1, q.2))) := by
        intro a; induction a with
        | zero =>
          intro s; simp only [Nat.zero_add, BitProgram.decodeBinaryEdges, Bind.bind, Option.bind]
          cases BitProgram.decodeBinaryVertex k n s with | none => rfl | some p1 =>
            simp only [Option.bind]; cases BitProgram.decodeBinaryVertex k n p1.2 <;> simp [Option.map]
        | succ a iha =>
          intro s; rw [Nat.succ_add]; conv_lhs => rw [BitProgram.decodeBinaryEdges]
          conv_rhs => rw [BitProgram.decodeBinaryEdges]
          cases h1 : BitProgram.decodeBinaryVertex k n s with | none => rfl | some p1 =>
            simp only [Bind.bind, Option.bind]; cases h2 : BitProgram.decodeBinaryVertex k n p1.2 with | none => rfl | some p2 =>
              simp only [Bind.bind, Option.bind, iha p2.2]; cases h3 : BitProgram.decodeBinaryEdges k n a p2.2 with | none => rfl | some p3 =>
                simp only [Bind.bind, Option.bind, Option.map]; cases BitProgram.decodeBinaryEdges k n 1 p3.2 <;> rfl
      simp only [List.length_cons] at h; rw [hdec_add ps.length zs] at h
      cases h1 : BitProgram.decodeBinaryEdges k n ps.length zs with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rcases p1 with ⟨es1, r1⟩; rw [h1] at h; simp only [Bind.bind, Option.bind] at h
        cases h2 : BitProgram.decodeBinaryEdges k n 1 r1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨es2, r2⟩; rw [h2] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; obtain ⟨hsnd1, hfst1⟩ := ih es1 r1 h1
          unfold BitProgram.decodeBinaryEdges BitProgram.decodeBinaryVertex at h2
          cases ha : BitProgram.decodeBinaryNat r1 with | none => simp [ha] at h2 | some pa =>
            rcases pa with ⟨va, ra⟩; simp only [ha, Bind.bind, Option.bind] at h2
            by_cases hva : va < k + n
            · simp only [hva, dite_true, Bind.bind, Option.bind] at h2
              cases hb : BitProgram.decodeBinaryNat ra with | none => simp [hb] at h2 | some pb =>
                rcases pb with ⟨vb, rb⟩; simp only [hb, Bind.bind, Option.bind] at h2
                by_cases hvb : vb < k + n
                · simp only [hvb, dite_true, Bind.bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
                  have hda := decodeBinaryNatBounded_spec cap r1; rw [ha] at hda; dsimp only at hda; rw [if_pos (by omega : va ≤ cap.length)] at hda; rcases hda with ⟨_, hva_len, hra_eq⟩
                  have hdb := decodeBinaryNatBounded_spec cap ra; rw [hb] at hdb; dsimp only at hdb; rw [if_pos (by omega : vb ≤ cap.length)] at hdb; rcases hdb with ⟨_, hvb_len, hrb_eq⟩
                  have hst_eq : rawLoop (packPair [] zs) step (true :: ps) = binEdgeStreamHasPairStep cap x_u y_u (rawLoop (packPair [] zs) step ps) := rfl
                  show unpackSnd (binEdgeStreamHasPairStep cap x_u y_u (rawLoop (packPair [] zs) step ps)) = _ ∧
                    unpackFst (binEdgeStreamHasPairStep cap x_u y_u (rawLoop (packPair [] zs) step ps)) = _
                  unfold binEdgeStreamHasPairStep; dsimp only; rw [hsnd1, hfst1, hra_eq, hrb_eq]
                  simp only [unpackSnd_packPair, unpackFst_packPair]; refine ⟨trivial, ?_⟩
                  rw [unaryEq_eq, unaryEq_eq, unaryEq_eq, unaryEq_eq, hva_len, hvb_len, hx, hy]
                  have he1 : finSumFinEquiv.symm x = finSumFinEquiv.symm ⟨va, hva⟩ ↔ va = x.val :=
                    ⟨fun h => (congrArg Fin.val (finSumFinEquiv.symm.injective h)).symm, fun h => by congr 1; exact Fin.ext h.symm⟩
                  have he2 : finSumFinEquiv.symm y = finSumFinEquiv.symm ⟨vb, hvb⟩ ↔ vb = y.val :=
                    ⟨fun h => (congrArg Fin.val (finSumFinEquiv.symm.injective h)).symm, fun h => by congr 1; exact Fin.ext h.symm⟩
                  have he3 : finSumFinEquiv.symm y = finSumFinEquiv.symm ⟨va, hva⟩ ↔ va = y.val :=
                    ⟨fun h => (congrArg Fin.val (finSumFinEquiv.symm.injective h)).symm, fun h => by congr 1; exact Fin.ext h.symm⟩
                  have he4 : finSumFinEquiv.symm x = finSumFinEquiv.symm ⟨vb, hvb⟩ ↔ vb = x.val :=
                    ⟨fun h => (congrArg Fin.val (finSumFinEquiv.symm.injective h)).symm, fun h => by congr 1; exact Fin.ext h.symm⟩
                  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, he1, he2, he3, he4]
                  have hboolOr5 : ∀ (p1 p2 p3 p4 p5 : Prop) [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5],
                      boolOr (if p1 then [true] else [])
                        (boolOr (boolAnd (if p2 then [true] else []) (if p3 then [true] else []))
                                (boolAnd (if p4 then [true] else []) (if p5 then [true] else []))) =
                      if (p1 ∨ (p2 ∧ p3) ∨ (p4 ∧ p5)) then [true] else [] := by
                    intro p1 p2 p3 p4 p5 _ _ _ _ _
                    by_cases c1 : p1 <;> by_cases c2 : p2 <;> by_cases c3 : p3 <;> by_cases c4 : p4 <;> by_cases c5 : p5 <;>
                      simp only [c1, c2, c3, c4, c5, ite_true, ite_false, true_and, false_and, and_true, and_false,
                        true_or, false_or, or_true, or_false] <;> rfl
                  rw [hboolOr5]; congr 1; apply propext; constructor
                  · rintro ((h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · exact Or.inl (Or.inl h)
                    · exact Or.inr (Or.inl h)
                    · exact Or.inl (Or.inr ⟨h1, h2⟩)
                    · exact Or.inr (Or.inr ⟨h1, h2⟩)
                  · rintro ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))
                    · exact Or.inl (Or.inl h)
                    · exact Or.inr (Or.inl ⟨h1, h2⟩)
                    · exact Or.inl (Or.inr h)
                    · exact Or.inr (Or.inr ⟨h1, h2⟩)
                · simp [hvb] at h2
            · simp [hva] at h2
  obtain ⟨_, hfst⟩ := hmem m_u es rest hre
  unfold binEdgeStreamAdjBit EdgeListGraph.adjacent; dsimp only; rw [heq, hfst, unaryEq_eq, hx, hy]
  have hne_iff : finSumFinEquiv.symm x ≠ finSumFinEquiv.symm y ↔ x.val ≠ y.val :=
    ⟨fun h he => h (by congr 1; exact Fin.ext he), fun h he => h (congrArg Fin.val (finSumFinEquiv.symm.injective he))⟩
  by_cases hxy : x.val = y.val <;> by_cases hm : (finSumFinEquiv.symm x, finSumFinEquiv.symm y) ∈ es ∨ (finSumFinEquiv.symm y, finSumFinEquiv.symm x) ∈ es <;>
    simp [hxy, hm, hne_iff, boolNot, boolAnd]

def buildAdjFromBinEdges (cap v_u m_u zs : List Bool) : List Bool :=
  concatRows (fun x_u => buildRow (fun y_u => match binEdgeStreamAdjBit cap m_u zs x_u y_u with | true :: _ => true | _ => false) v_u) v_u

@[bitpoly] theorem buildAdjFromBinEdges_bitPoly {m : ℕ} {fcap fv fm fz : (Fin m → List Bool) → List Bool}
    (hcap : BitPoly fcap) (hv : BitPoly fv) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun v => buildAdjFromBinEdges (fcap v) (fv v) (fm v) (fz v)) := by bitpoly

theorem buildAdjFromBinEdges_rep {k n : ℕ} (cap v_u m_u zs : List Bool)
    (hv : v_u.length = k + n) (hcap : k + n ≤ cap.length)
    (es : List (EdgeListGraph.Edge k n)) (rest : List Bool)
    (hre : BitProgram.decodeBinaryEdges k n m_u.length zs = some (es, rest)) :
    RandomizedRestoration.AdjRep (⟨es⟩ : EdgeListGraph k n) (buildAdjFromBinEdges cap v_u m_u zs) := by
  let G : EdgeListGraph k n := ⟨es⟩
  refine ⟨by unfold buildAdjFromBinEdges; rw [BitPolyBird.concatRows_length_eq _ v_u v_u.length (fun _ => buildRow_length _ _), hv], fun x y idx hidx => ?_⟩
  have hslice := BitPolyBird.sliceAt_concatRows v_u
    (fun x_u => buildRow (fun y_u => match binEdgeStreamAdjBit cap m_u zs x_u y_u with | true :: _ => true | _ => false) v_u)
    v_u (List.replicate x.val true) (fun _ => buildRow_length _ _)
    (fun a₁ a₂ ha => by
      congr 1; funext y_u; unfold binEdgeStreamAdjBit
      have h1 : unaryEq a₁ y_u = unaryEq a₂ y_u := by rw [unaryEq_eq, unaryEq_eq, ha]
      have hst : (fun (_ : List Bool) (s : List Bool) => binEdgeStreamHasPairStep cap a₁ y_u s) =
          (fun (_ : List Bool) (s : List Bool) => binEdgeStreamHasPairStep cap a₂ y_u s) := by
        funext _ s; unfold binEdgeStreamHasPairStep
        have e1 : ∀ z, unaryEq z a₁ = unaryEq z a₂ := fun z => by rw [unaryEq_eq, unaryEq_eq, ha]
        simp only [e1]
      rw [h1, hst]) (by simp [hv, x.isLt])
  have hbit_eq : nthBit (buildAdjFromBinEdges cap v_u m_u zs) idx =
      nthBit (buildRow (fun y_u => match binEdgeStreamAdjBit cap m_u zs (List.replicate x.val true) y_u with | true :: _ => true | _ => false) v_u) (List.replicate y.val true) := by
    rw [nthBit_eq, nthBit_eq, hidx, List.length_replicate]
    have hr : (buildAdjFromBinEdges cap v_u m_u zs)[x.val * (k + n) + y.val]? = (sliceAt v_u (buildAdjFromBinEdges cap v_u m_u zs) (List.replicate x.val true))[y.val]? := by
      unfold sliceAt; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.length_replicate, hv]
    rw [hr]; unfold buildAdjFromBinEdges; rw [hslice]
  rw [hbit_eq]
  let f_adj : ℕ → Bool := fun c => if hc : c < k + n then G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm ⟨c, hc⟩) else false
  have hbr : buildRow (fun y_u => match binEdgeStreamAdjBit cap m_u zs (List.replicate x.val true) y_u with | true :: _ => true | _ => false) v_u =
      List.ofFn (fun c : Fin v_u.length => f_adj c.val) :=
    RandomizedRestoration.buildRow_eq_ofFn _ f_adj v_u fun y_u hy_u => by
      have hy : y_u.length < k + n := by omega
      simp only [f_adj, dif_pos hy]
      exact binEdgeStreamAdjBit_spec cap m_u zs (List.replicate x.val true) y_u es rest hcap hre x ⟨y_u.length, hy⟩ (by simp) rfl
  rw [hbr, nthBit_eq, List.length_replicate, List.getElem?_eq_getElem (by simp [hv, y.isLt]), Option.getD_some, List.getElem_ofFn]
  simp only [f_adj, dif_pos y.isLt]
  cases G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) <;> rfl

def doubleAdjBit (k_u n_u adj x_u y_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u; let cx := unaryLt x_u v_u; let cy := unaryLt y_u v_u
  let ux := iteBits cx x_u (x_u.drop v_u.length); let uy := iteBits cy y_u (y_u.drop v_u.length)
  iteBits (boolOr (boolAnd cx cy) (boolAnd (boolNot cx) (boolNot cy)))
    (nthBit adj (List.replicate (ux.length * v_u.length) true ++ uy))
    (boolAnd (unaryEq ux uy) (unaryLt ux k_u))

@[bitpoly] theorem doubleAdjBit_bitPoly {m : ℕ} {fk fn fa fx fy : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ha : BitPoly fa) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => doubleAdjBit (fk v) (fn v) (fa v) (fx v) (fy v)) := by bitpoly

def buildDoubleAdj (k_u n_u adj : List Bool) : List Bool :=
  let N_u := (k_u ++ n_u) ++ (k_u ++ n_u)
  concatRows (fun x_u => buildRow (fun y_u => match doubleAdjBit k_u n_u adj x_u y_u with | true :: _ => true | _ => false) N_u) N_u

@[bitpoly] theorem buildDoubleAdj_bitPoly {m : ℕ} {fk fn fa : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ha : BitPoly fa) :
    BitPoly (fun v => buildDoubleAdj (fk v) (fn v) (fa v)) := by bitpoly

theorem buildDoubleAdj_rep {k n : ℕ} (G : EdgeListGraph k n) (k_u n_u adj : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hrep : RandomizedRestoration.AdjRep G adj) :
    RandomizedRestoration.AdjRep (doubleEdgeList G) (buildDoubleAdj k_u n_u adj) := by
  have hN : ((k_u ++ n_u) ++ (k_u ++ n_u)).length = 0 + 2 * (k + n) := by simp [hk, hn]; omega
  have hkv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hbit_spec : ∀ (x y : Fin (0 + 2 * (k + n))) (x_u y_u : List Bool), x_u.length = x.val → y_u.length = y.val →
      (match doubleAdjBit k_u n_u adj x_u y_u with | true :: _ => true | _ => false) =
        (doubleEdgeList G).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
    intro x y x_u y_u hx hy
    rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, doubleEdgeList_toGraph, SimpleGraph.comap_adj]
    have hdi : ∀ (z : Fin (0 + 2 * (k + n))),
        (Equiv.prodCongr finTwoEquiv (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm)
          (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (finSumFinEquiv.symm z))) =
          (!decide (z.val < k + n), finSumFinEquiv.symm ⟨if z.val < k + n then z.val else z.val - (k + n), by split_ifs <;> omega⟩) := by
      intro z
      have hz_eq : ((Equiv.emptySum (Fin 0) (Fin (2 * (k + n)))) (finSumFinEquiv.symm z)).val = z.val := by
        have h1 : (finSumFinEquiv.symm z : Vertex 0 (2 * (k + n))) = Sum.inr ⟨z.val, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        rw [h1]; rfl
      have hfp : finProdFinEquiv (finTwoEquiv.symm (!decide (z.val < k + n)),
          (⟨if z.val < k + n then z.val else z.val - (k + n), by split_ifs <;> omega⟩ : Fin (k + n))) =
          (Equiv.emptySum (Fin 0) _) (finSumFinEquiv.symm z) := by
        apply Fin.ext; rw [hz_eq]; by_cases hlt : z.val < k + n
        · simp [hlt, finProdFinEquiv, finTwoEquiv]
        · simp only [hlt, decide_false, Bool.not_false, ite_false, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [show (finTwoEquiv.symm true).val = 1 by decide]; omega
      have hsymm := congrArg finProdFinEquiv.symm hfp; rw [Equiv.symm_apply_apply] at hsymm; rw [← hsymm]; simp [Equiv.prodCongr]
    unfold doubleAdjBit; dsimp only; rw [unaryLt_eq, unaryLt_eq, hx, hy, hkv]
    change (match iteBits _ _ _ with | true :: _ => true | _ => false) = true ↔
      (doubleGraph G.toGraph (Set.range Sum.inl)).Adj
        ((Equiv.prodCongr finTwoEquiv finSumFinEquiv.symm) (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (finSumFinEquiv.symm x))))
        ((Equiv.prodCongr finTwoEquiv finSumFinEquiv.symm) (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (finSumFinEquiv.symm y))))
    rw [hdi x, hdi y]
    have hterm_v : ∀ (i : ℕ) (hi : i < k + n), (finSumFinEquiv.symm (⟨i, hi⟩ : Fin (k + n)) : Vertex k n) ∈ Set.range Sum.inl ↔ i < k := by
      intro i hi; constructor
      · rintro ⟨t, ht⟩; have := congrArg (fun v => ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val) ht
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at this; rw [← this]; exact t.isLt
      · intro hlt; exact ⟨⟨i, hlt⟩, by apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]⟩
    by_cases hxlt : x.val < k + n <;> by_cases hylt : y.val < k + n
    · simp only [hxlt, hylt, ite_true, boolAnd, boolOr, boolNot, iteBits_true, decide_true, Bool.not_true, doubleGraph_same]
      rw [hrep.2 ⟨x.val, hxlt⟩ ⟨y.val, hylt⟩ _ (by simp [hkv, hx, hy])]
      cases hadj : G.adjacent (finSumFinEquiv.symm ⟨x.val, hxlt⟩) (finSumFinEquiv.symm ⟨y.val, hylt⟩) <;>
        simp [(EdgeListGraph.adjacent_eq_true G _ _).symm, hadj]
    · simp only [hxlt, hylt, ite_true, ite_false, boolAnd, boolOr, boolNot, iteBits_false, decide_true, decide_false, Bool.not_true, Bool.not_false]
      rw [doubleGraph_cross _ _ false true (by decide), unaryEq_eq, unaryLt_eq, hk]
      simp only [iteBits_true, iteBits_false, List.length_drop, hx, hy, hkv, hterm_v]
      have hsame : finSumFinEquiv.symm (⟨x.val, hxlt⟩ : Fin (k + n)) = finSumFinEquiv.symm ⟨y.val - (k + n), by omega⟩ ↔ x.val = y.val - (k + n) :=
        ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
      by_cases h1 : x.val = y.val - (k + n) <;> by_cases h2 : x.val < k <;> simp only [h1, h2, hsame, ite_true, ite_false] <;> (try split_ifs) <;> simp_all [boolAnd]
    · simp only [hxlt, hylt, ite_true, ite_false, boolAnd, boolOr, boolNot, iteBits_false, decide_true, decide_false, Bool.not_true, Bool.not_false]
      rw [doubleGraph_cross _ _ true false (by decide), unaryEq_eq, unaryLt_eq, hk]
      simp only [iteBits_true, iteBits_false, List.length_drop, hx, hy, hkv, hterm_v]
      have hsame : finSumFinEquiv.symm (⟨x.val - (k + n), by omega⟩ : Fin (k + n)) = finSumFinEquiv.symm ⟨y.val, hylt⟩ ↔ x.val - (k + n) = y.val :=
        ⟨fun h => congrArg Fin.val (finSumFinEquiv.symm.injective h), fun h => by congr 1; exact Fin.ext h⟩
      by_cases h1 : x.val - (k + n) = y.val <;> by_cases h2 : x.val - (k + n) < k <;> simp only [h1, h2, hsame, ite_true, ite_false] <;> (try split_ifs) <;> simp_all [boolAnd]
    · simp only [hxlt, hylt, ite_false, boolAnd, boolOr, boolNot, iteBits_true, decide_false, Bool.not_false, doubleGraph_same]
      rw [hrep.2 ⟨x.val - (k + n), by omega⟩ ⟨y.val - (k + n), by omega⟩ _ (by simp [hkv, hx, hy])]
      cases hadj : G.adjacent (finSumFinEquiv.symm ⟨x.val - (k + n), by omega⟩) (finSumFinEquiv.symm ⟨y.val - (k + n), by omega⟩) <;>
        simp [(EdgeListGraph.adjacent_eq_true G _ _).symm, hadj]
  let N_u := (k_u ++ n_u) ++ (k_u ++ n_u)
  refine ⟨by unfold buildDoubleAdj; rw [BitPolyBird.concatRows_length_eq _ N_u N_u.length (fun _ => buildRow_length _ _), hN], fun x y idx hidx => ?_⟩
  have hslice := BitPolyBird.sliceAt_concatRows N_u
    (fun x_u => buildRow (fun y_u => match doubleAdjBit k_u n_u adj x_u y_u with | true :: _ => true | _ => false) N_u)
    N_u (List.replicate x.val true) (fun _ => buildRow_length _ _)
    (fun a₁ a₂ ha => by
      congr 1; funext y_u; unfold doubleAdjBit; dsimp only
      have hlt : unaryLt a₁ (k_u ++ n_u) = unaryLt a₂ (k_u ++ n_u) := by rw [unaryLt_eq, unaryLt_eq, ha]
      have hux' : (iteBits (unaryLt a₂ (k_u ++ n_u)) a₁ (a₁.drop (k_u ++ n_u).length)).length =
          (iteBits (unaryLt a₂ (k_u ++ n_u)) a₂ (a₂.drop (k_u ++ n_u).length)).length := by
        cases unaryLt a₂ (k_u ++ n_u) with
        | nil => simp [iteBits, ha]
        | cons b _ => cases b <;> simp [iteBits, ha]
      rw [hlt]
      have e1 : ∀ z, unaryEq (iteBits (unaryLt a₂ (k_u ++ n_u)) a₁ (a₁.drop (k_u ++ n_u).length)) z =
          unaryEq (iteBits (unaryLt a₂ (k_u ++ n_u)) a₂ (a₂.drop (k_u ++ n_u).length)) z := fun z => by rw [unaryEq_eq, unaryEq_eq, hux']
      have e2 : unaryLt (iteBits (unaryLt a₂ (k_u ++ n_u)) a₁ (a₁.drop (k_u ++ n_u).length)) k_u =
          unaryLt (iteBits (unaryLt a₂ (k_u ++ n_u)) a₂ (a₂.drop (k_u ++ n_u).length)) k_u := by
        have hl := unaryLt_eq (iteBits (unaryLt a₂ (k_u ++ n_u)) a₁ (a₁.drop (k_u ++ n_u).length)) k_u
        have hr := unaryLt_eq (iteBits (unaryLt a₂ (k_u ++ n_u)) a₂ (a₂.drop (k_u ++ n_u).length)) k_u
        rw [hl, hr, hux']
      simp only [hux', e1, e2]) (by rw [List.length_replicate, show N_u.length = 0 + 2 * (k + n) from hN]; exact x.isLt)
  have hbit_eq : nthBit (buildDoubleAdj k_u n_u adj) idx =
      nthBit (buildRow (fun y_u => match doubleAdjBit k_u n_u adj (List.replicate x.val true) y_u with | true :: _ => true | _ => false) N_u) (List.replicate y.val true) := by
    rw [nthBit_eq, nthBit_eq, hidx, List.length_replicate]
    have hr : (buildDoubleAdj k_u n_u adj)[x.val * (0 + 2 * (k + n)) + y.val]? = (sliceAt N_u (buildDoubleAdj k_u n_u adj) (List.replicate x.val true))[y.val]? := by
      unfold sliceAt; rw [List.getElem?_take_of_lt (by rw [show N_u.length = 0 + 2 * (k + n) from hN]; exact y.isLt), List.getElem?_drop, List.length_replicate, hN]
    rw [hr]; unfold buildDoubleAdj; rw [hslice]
  rw [hbit_eq]
  let f_dbl : ℕ → Bool := fun c => if hc : c < 0 + 2 * (k + n) then (doubleEdgeList G).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm ⟨c, hc⟩) else false
  have hbr : buildRow (fun y_u => match doubleAdjBit k_u n_u adj (List.replicate x.val true) y_u with | true :: _ => true | _ => false) N_u =
      List.ofFn (fun c : Fin N_u.length => f_dbl c.val) :=
    RandomizedRestoration.buildRow_eq_ofFn _ f_dbl N_u fun y_u hy_u => by
      have hy : y_u.length < 0 + 2 * (k + n) := by rw [← hN]; exact hy_u
      simp only [f_dbl, dif_pos hy]
      exact hbit_spec x ⟨y_u.length, hy⟩ (List.replicate x.val true) y_u (by simp) rfl
  rw [hbr, nthBit_eq, List.length_replicate, List.getElem?_eq_getElem (by rw [List.length_ofFn, hN]; exact y.isLt), Option.getD_some, List.getElem_ofFn]
  simp only [f_dbl, dif_pos y.isLt]

def extractFlipBits (k_u n_u pmat : List Bool) : List Bool :=
  let v_u := k_u ++ n_u; let N_u := v_u ++ v_u
  buildRow (fun t_u =>
    match unpackFst (firstIdxAux (fun w_u => nthBit pmat (List.replicate (t_u.length * N_u.length) true ++ w_u)) v_u) with
    | true :: _ => true | _ => false) k_u

@[bitpoly] theorem extractFlipBits_bitPoly {m : ℕ} {fk fn fp : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) :
    BitPoly (fun v => extractFlipBits (fk v) (fn v) (fp v)) := by bitpoly

private theorem extractFlipBits_spec {k n : ℕ} (k_u n_u pmat : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (f : Vertex 0 (2 * (k + n)) → Vertex 0 (2 * (k + n)))
    (hpmat : PartnerMatRep (Finset.univ : Finset (Vertex 0 (2 * (k + n)))) ∅ f pmat) :
    extractFlipBits k_u n_u pmat = BitProgram.encodeFlipSet (Finset.univ.filter (fun t : Fin k =>
      ((Equiv.prodCongr finTwoEquiv (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm)
        (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (f ((Equiv.emptySum (Fin 0) _).symm
          (finProdFinEquiv (finTwoEquiv.symm false, finSumFinEquiv (Sum.inl t)))))))).1 = false)) := by
  let N := 2 * (k + n)
  let N_u := (k_u ++ n_u) ++ (k_u ++ n_u)
  have hN_len : N_u.length = 0 + N := by simp [N_u, N, hk, hn]; omega
  set Y := Finset.univ.filter (fun t : Fin k =>
    ((Equiv.prodCongr finTwoEquiv (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm)
      (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (f ((Equiv.emptySum (Fin 0) _).symm
        (finProdFinEquiv (finTwoEquiv.symm false, finSumFinEquiv (Sum.inl t)))))))).1 = false)
  unfold extractFlipBits BitProgram.encodeFlipSet
  have hbr : buildRow (fun t_u =>
      match unpackFst (firstIdxAux (fun w_u => nthBit pmat (List.replicate (t_u.length * N_u.length) true ++ w_u)) (k_u ++ n_u)) with
      | true :: _ => true | _ => false) k_u =
      List.ofFn (fun idx : Fin k_u.length => if h : idx.val < k then decide (⟨idx.val, h⟩ ∈ Y) else false) := by
    apply RandomizedRestoration.buildRow_eq_ofFn _ (fun idx => if h : idx < k then decide (⟨idx, h⟩ ∈ Y) else false) k_u
    intro t_u ht_u
    have htk : t_u.length < k := by omega
    rw [dif_pos htk]
    have hspec_f := firstIdxAux_spec
      (fun w_u => nthBit pmat (List.replicate (t_u.length * N_u.length) true ++ w_u))
      (fun w => if hw : w < 0 + N then
        decide (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩) = finSumFinEquiv.symm ⟨w, hw⟩) else false)
      (k_u ++ n_u) (fun w_u hw_u => by
        have hwl : w_u.length < 0 + N := by simp [hk, hn, N] at hw_u ⊢; omega
        rw [dif_pos hwl, hpmat.2 ⟨t_u.length, by omega⟩ ⟨w_u.length, hwl⟩ _ (by rw [List.length_append, List.length_replicate, hN_len])]
        simp only [Finset.sdiff_empty, Finset.mem_univ, true_and]
        by_cases heq : f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩) = finSumFinEquiv.symm ⟨w_u.length, hwl⟩ <;> simp [heq])
    let p_fin : Fin (0 + N) := finSumFinEquiv (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩))
    have hmemY : (⟨t_u.length, htk⟩ : Fin k) ∈ Y ↔ p_fin.val < k + n := by
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsymm_t : (Equiv.emptySum (Fin 0) (Fin N)).symm
          (finProdFinEquiv (finTwoEquiv.symm false, finSumFinEquiv (Sum.inl (⟨t_u.length, htk⟩ : Fin k)))) =
          finSumFinEquiv.symm ⟨t_u.length, by omega⟩ := by
        apply finSumFinEquiv.injective; apply Fin.ext
        simp [finSumFinEquiv_apply_right, finProdFinEquiv, finTwoEquiv, finSumFinEquiv_apply_left]
      rw [hsymm_t]
      have hz_eq : ((Equiv.emptySum (Fin 0) (Fin N)) (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩))).val = p_fin.val := by
        have h1 : f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩) = Sum.inr ⟨p_fin.val, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [p_fin, finSumFinEquiv_apply_right]
        rw [h1]; rfl
      have hfp : finProdFinEquiv (finTwoEquiv.symm (!decide (p_fin.val < k + n)),
          (⟨if p_fin.val < k + n then p_fin.val else p_fin.val - (k + n), by split_ifs <;> omega⟩ : Fin (k + n))) =
          (Equiv.emptySum (Fin 0) _) (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩)) := by
        apply Fin.ext; rw [hz_eq]; by_cases hlt : p_fin.val < k + n
        · simp [hlt, finProdFinEquiv, finTwoEquiv]
        · simp only [hlt, decide_false, Bool.not_false, ite_false, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
          rw [show (finTwoEquiv.symm true).val = 1 by decide]; omega
      have hsymm := congrArg finProdFinEquiv.symm hfp; rw [Equiv.symm_apply_apply] at hsymm
      rw [← hsymm]; simp [Equiv.prodCongr]
    by_cases hp : p_fin.val < k + n
    · have hfound : (List.finRange (k_u ++ n_u).length).find?
          (fun i => if hw : i.val < 0 + N then decide (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩) = finSumFinEquiv.symm ⟨i.val, hw⟩) else false) =
          some ⟨p_fin.val, by simp [hk, hn]; omega⟩ := by
        cases hf : (List.finRange (k_u ++ n_u).length).find? _ with
        | none =>
          have hfalse := List.find?_eq_none.mp hf ⟨p_fin.val, by simp [hk, hn]; omega⟩ (List.mem_finRange _)
          rw [dif_pos p_fin.isLt, show (⟨p_fin.val, p_fin.isLt⟩ : Fin (0 + N)) = p_fin from rfl,
            Equiv.symm_apply_apply] at hfalse; simp at hfalse
        | some j =>
          have hj := List.find?_some hf
          have hjN : j.val < 0 + N := by have := j.isLt; simp only [List.length_append, hk, hn] at this; dsimp only [N]; omega
          rw [dif_pos hjN] at hj
          simp only [decide_eq_true_eq] at hj
          have heq_j : j.val = p_fin.val := by
            have := congrArg (fun v => (finSumFinEquiv v).val) hj; simpa [p_fin] using this.symm
          congr 1; exact Fin.ext heq_j
      rw [hfound] at hspec_f; rw [hspec_f.1, decide_eq_true (hmemY.mpr hp)]
    · have hnone : (List.finRange (k_u ++ n_u).length).find?
          (fun i => if hw : i.val < 0 + N then decide (f (finSumFinEquiv.symm ⟨t_u.length, by omega⟩) = finSumFinEquiv.symm ⟨i.val, hw⟩) else false) = none := by
        rw [List.find?_eq_none]; intro j _
        have hjN : j.val < 0 + N := by have := j.isLt; simp only [List.length_append, hk, hn] at this; dsimp only [N]; omega
        rw [dif_pos hjN]
        simp only [decide_eq_true_eq]
        intro heq; have := congrArg (fun v => (finSumFinEquiv v).val) heq
        simp only [Equiv.apply_symm_apply] at this
        have hjlt : j.val < k + n := by have := j.isLt; simp [hk, hn] at this; exact this
        exact hp (this ▸ hjlt)
      rw [hnone] at hspec_f; rw [hspec_f]; simp [hmemY, hp]
  rw [hbr]
  apply List.ext_getElem
  · simp [hk]
  · intro ti hti1 hti2
    have hti : ti < k := by rw [List.length_ofFn] at hti2; exact hti2
    simp [hti]

/-- Complete `BitPoly` implementation of `BitProgram.initBitStage`.
Uses `cap2 = x ++ x` for edge-vertex bounds because `k ≤ x.length ∧ n ≤ x.length` gives `k + n ≤ 2 * x.length`. -/
def initBitStageImpl (x : List Bool) : List Bool :=
  let cap2 := x ++ x
  let dbChk := decodeBinaryNatCheck x
  let dk := decodeBinaryNatBounded x (unpackSnd dbChk)
  let k_u := unpackFst (unpackSnd dk)
  let dn := decodeBinaryNatBounded x (unpackSnd (unpackSnd dk))
  let n_u := unpackFst (unpackSnd dn)
  let dm := decodeBinaryNatBounded x (unpackSnd (unpackSnd dn))
  let m_u := unpackFst (unpackSnd dm)
  let s4 := unpackSnd (unpackSnd dm)
  let hdrOk := boolAnd (unpackFst dbChk) (boolAnd (unpackFst dk) (boolAnd (unpackFst dn) (unpackFst dm)))
  let zeroPath := boolAnd hdrOk (boolAnd (boolAnd (unaryEq k_u []) (unaryEq n_u [])) (unaryEq m_u []))
  let zeroPayload := true :: true :: packPair [] (packPair [] (packPair [] (packPair [] (packPair [] (packPair [true, false, false] [])))))
  let dbBnd := decodeBinaryNatBounded x x
  let b_u := unpackFst (unpackSnd dbBnd)
  let v_u := k_u ++ n_u
  let scanE := scanBinEdgesState cap2 v_u m_u s4
  let rawTape := unpackSnd scanE
  let validNonZero := boolAnd hdrOk (boolAnd (unpackFst dbBnd) (unpackFst scanE))
  let adjG := buildAdjFromBinEdges cap2 v_u m_u s4
  let N_u := v_u ++ v_u
  let width_u := principalWidthUnary N_u (roundPrecisionUnary N_u b_u)
  let initLen_u := initializationBitsUnary k_u n_u width_u
  let initTape := rawTape.take initLen_u.length
  let roundTape := rawTape.drop initLen_u.length
  let dblAdj := buildDoubleAdj k_u n_u adjG
  let allMask := List.replicate N_u.length true
  let hasMatch := principalDecisionBits N_u width_u dblAdj initTape allMask
  let extRes := extractMatchingBits N_u width_u dblAdj initTape allMask
  let flipBits := extractFlipBits k_u n_u (unpackSnd (unpackSnd extRes))
  let flipSt := flipAdjLoop k_u flipBits (packPair n_u adjG) k_u
  let stateH := encodeAdjAsState k_u (unpackFst flipSt) (unpackSnd flipSt)
  let matchedPayload := true :: true :: packPair (reductionRoundsUnary N_u)
    (packPair (List.replicate N_u.length true) (packPair (List.replicate b_u.length true)
      (packPair (List.replicate k_u.length true) (packPair roundTape (packPair stateH flipBits)))))
  iteBits zeroPath zeroPayload
    (iteBits validNonZero
      (iteBits hasMatch (iteBits (unpackFst extRes) matchedPayload [false]) (true :: false :: List.replicate k_u.length true))
      [false])

@[bitpoly] theorem initBitStageImpl_bitPoly : BitPoly (fun v : Fin 1 → List Bool => initBitStageImpl (v 0)) := by bitpoly

private theorem decodeBinaryEdges_length {k n m : ℕ} {s : List Bool}
    {es : List (EdgeListGraph.Edge k n)} {r : List Bool}
    (h : BitProgram.decodeBinaryEdges k n m s = some (es, r)) : es.length = m := by
  induction m generalizing s es r with
  | zero =>
    simp only [BitProgram.decodeBinaryEdges, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ m ih =>
    unfold BitProgram.decodeBinaryEdges at h
    cases h1 : BitProgram.decodeBinaryVertex k n s with
    | none => simp [h1] at h
    | some p1 =>
      simp only [h1, Bind.bind, Option.bind] at h
      cases h2 : BitProgram.decodeBinaryVertex k n p1.2 with
      | none => simp [h2] at h
      | some p2 =>
        simp only [h2, Bind.bind, Option.bind] at h
        cases h3 : BitProgram.decodeBinaryEdges k n m p2.2 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨es3, r3⟩
          simp only [h3, Bind.bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, ih h3]

private theorem canonicalInput_idem {k n : ℕ} (G : EdgeListGraph k n) :
    canonicalInput (canonicalInput G) = canonicalInput G := by
  unfold canonicalInput
  congr 1; funext x y
  rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, fromAdjacency_adj,
    EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true]
  exact ⟨fun ⟨_, h⟩ => h.elim id (fun h' => h'.symm), fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem canonicalInput_flipEdgeList {k n : ℕ} (G : EdgeListGraph k n) (t : Fin k) :
    canonicalInput (flipEdgeList G t) = flipEdgeList G t := by
  let la : Option (Vertex k n) → Option (Vertex k n) → Bool
    | some u, some v => G.adjacent u v
    | none, some v => decide (v = .inl t)
    | some u, none => decide (u = .inl t)
    | none, none => false
  unfold canonicalInput flipEdgeList
  congr 1; funext x y
  rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, fromAdjacency_adj]
  change (x ≠ y ∧ (la (leafRelabel t x) (leafRelabel t y) = true ∨ la (leafRelabel t y) (leafRelabel t x) = true)) ↔
    la (leafRelabel t x) (leafRelabel t y) = true
  generalize hx : (leafRelabel t : Vertex k (n + 1) ≃ Option (Vertex k n)) x = ox
  generalize hy : (leafRelabel t : Vertex k (n + 1) ≃ Option (Vertex k n)) y = oy
  cases ox with
  | none =>
    cases oy with
    | none =>
      have hxy : x = y := (leafRelabel t).injective (hx.trans hy.symm)
      subst hxy; simp [la]
    | some vy =>
      have hne : x ≠ y := fun h => by subst h; rw [hx] at hy; cases hy
      simp [la, hne]
  | some vx =>
    cases oy with
    | none =>
      have hne : x ≠ y := fun h => by subst h; rw [hx] at hy; cases hy
      simp [la, hne]
    | some vy =>
      have hiff : x ≠ y ↔ vx ≠ vy :=
        ⟨fun h he => h ((leafRelabel t).injective (by rw [hx, hy, he])),
         fun h he => h (Option.some.inj (by rw [← hx, ← hy, he]))⟩
      simp only [la, hiff, EdgeListGraph.adjacent_eq_true]
      exact ⟨fun ⟨_, h⟩ => h.elim id (fun h' => h'.symm), fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem canonicalInput_flipEdgeListLabels {k n : ℕ} (G : EdgeListGraph k n)
    (hcan : canonicalInput G = G) (L : List (Fin k)) :
    canonicalInput (flipEdgeListLabels G L) = flipEdgeListLabels G L := by
  cases L with
  | nil => exact hcan
  | cons t ts => exact canonicalInput_flipEdgeList (flipEdgeListLabels G ts) t

private theorem canonicalInput_flipEdgeListSet {k n : ℕ} (G : EdgeListGraph k n) (Y : Finset (Fin k)) :
    canonicalInput (flipEdgeListSet (canonicalInput G) Y) = flipEdgeListSet (canonicalInput G) Y :=
  canonicalInput_flipEdgeListLabels (canonicalInput G) (canonicalInput_idem G) (Y.sort (· ≤ ·))

theorem initBitStageImpl_eq (x : List Bool) : initBitStageImpl x = BitProgram.initBitStage x := by
  unfold initBitStageImpl BitProgram.initBitStage BitProgram.decodeRandomizedInput BitProgram.decodeBinaryGraph
  dsimp only
  have hdbChk := decodeBinaryNatCheck_spec x; have hdbBnd := decodeBinaryNatBounded_spec x x
  cases hb : BitProgram.decodeBinaryNat x with
  | none => rw [hb] at hdbChk hdbBnd; simp [hdbChk, hdbBnd, boolAnd, iteBits]
  | some pb =>
    rcases pb with ⟨b, s1⟩; rw [hb] at hdbChk hdbBnd; dsimp only at hdbChk hdbBnd; rcases hdbChk with ⟨hbChkOk, hs1_eq⟩
    simp only [Bind.bind, Option.bind, hbChkOk, hs1_eq]
    have hdk := decodeBinaryNatBounded_spec x s1
    cases hk : BitProgram.decodeBinaryNat s1 with
    | none => rw [hk] at hdk; simp [hdk, boolAnd, iteBits]
    | some pk =>
      rcases pk with ⟨k, s2⟩; rw [hk] at hdk; dsimp only at hdk; simp only [Bind.bind, Option.bind]
      by_cases hkle : k ≤ x.length
      · rw [if_pos hkle] at hdk; rcases hdk with ⟨hkOk, hk_len, hs2_eq⟩; rw [hkOk, hs2_eq]
        have hdn := decodeBinaryNatBounded_spec x s2
        cases hn : BitProgram.decodeBinaryNat s2 with
        | none => rw [hn] at hdn; simp [hdn, boolAnd, iteBits]
        | some pn =>
          rcases pn with ⟨n, s3⟩; rw [hn] at hdn; dsimp only at hdn; simp only [Bind.bind, Option.bind]
          by_cases hnle : n ≤ x.length
          · rw [if_pos hnle] at hdn; rcases hdn with ⟨hnOk, hn_len, hs3_eq⟩; rw [hnOk, hs3_eq]
            have hdm := decodeBinaryNatBounded_spec x s3
            cases hm : BitProgram.decodeBinaryNat s3 with
            | none => rw [hm] at hdm; simp [hdm, boolAnd, iteBits]
            | some pm =>
              rcases pm with ⟨m, s4⟩; rw [hm] at hdm; dsimp only at hdm; simp only [Bind.bind, Option.bind]
              by_cases hmle : m ≤ x.length
              · rw [if_pos hmle] at hdm; rcases hdm with ⟨hmOk, hm_len, hs4_eq⟩; rw [hmOk, hs4_eq]
                by_cases hzero : k = 0 ∧ n = 0
                · rcases hzero with ⟨rfl, rfl⟩
                  by_cases hm0 : m = 0
                  · subst hm0; simp only [BitProgram.decodeBinaryEdges, Bind.bind, Option.bind, and_self, ite_true]
                    rw [unaryEq_eq, unaryEq_eq, unaryEq_eq, hk_len, hn_len, hm_len]
                    simp only [ite_true, boolAnd, iteBits_true]; rfl
                  · have hnone : BitProgram.decodeBinaryEdges 0 0 m s4 = none := by
                      cases m with | zero => exact absurd rfl hm0 | succ _ =>
                        unfold BitProgram.decodeBinaryEdges BitProgram.decodeBinaryVertex
                        cases BitProgram.decodeBinaryNat s4 <;> simp [Bind.bind, Option.bind]
                    rw [hnone]
                    have hscan := scanBinEdgesState_spec (k := 0) (n := 0) (x ++ x)
                      (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))
                      (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4 (by simp [hk_len, hn_len]) (by simp)
                    rw [hm_len, hnone] at hscan; dsimp only at hscan
                    have hba_nil : ∀ z : List Bool, boolAnd z [] = [] := fun z => by cases z with | nil => rfl | cons c _ => cases c <;> rfl
                    rw [unaryEq_eq, unaryEq_eq, unaryEq_eq, hk_len, hn_len, hm_len, hscan, hba_nil]
                    simp only [List.length_nil, hm0, ite_false, ite_true, boolAnd, iteBits_false, Bind.bind, Option.bind]
                · have hzp_false : boolAnd (boolAnd [true] (boolAnd [true] (boolAnd [true] [true])))
                      (boolAnd (boolAnd (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded x s1))) [])
                        (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded x s2))) []))
                        (unaryEq (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) [])) = [] := by
                    rw [unaryEq_eq, unaryEq_eq, hk_len, hn_len]
                    have hba_nil : ∀ z : List Bool, boolAnd [] z = [] := fun _ => rfl
                    by_cases h1 : k = 0
                    · have h2 : n ≠ 0 := by omega
                      simp only [List.length_nil, h1, h2, ite_true, ite_false, boolAnd, hba_nil]
                    · simp only [List.length_nil, h1, ite_false, boolAnd, hba_nil]
                  rw [hzp_false, iteBits_false]
                  have hscan := scanBinEdgesState_spec (k := k) (n := n) (x ++ x)
                    (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))
                    (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4 (by simp [hk_len, hn_len]) (by simp; omega)
                  rw [hm_len] at hscan
                  by_cases hble : b ≤ x.length
                  · rw [if_pos hble] at hdbBnd; rcases hdbBnd with ⟨hbOk, hb_len, _⟩; rw [hbOk]
                    cases he : BitProgram.decodeBinaryEdges k n m s4 with
                    | none => rw [he] at hscan; dsimp only at hscan; simp [hscan, boolAnd, iteBits, Bind.bind, Option.bind]
                    | some pe =>
                      rcases pe with ⟨es, rawTape⟩; rw [he] at hscan; dsimp only at hscan; rcases hscan with ⟨hscanOk, hrt_eq⟩
                      have hguard : b ≤ x.length ∧ k ≤ x.length ∧ n ≤ x.length ∧ es.length ≤ x.length := by
                        have hlen_es : es.length = m := decodeBinaryEdges_length he
                        omega
                      simp only [Bind.bind, Option.bind, hzero, ite_false, hguard, ite_true, hscanOk, hrt_eq, boolAnd, iteBits_true]
                      -- Compare the algorithm execution on `G = ⟨es⟩`.
                      let G : EdgeListGraph k n := ⟨es⟩
                      have hadjG : RandomizedRestoration.AdjRep G (buildAdjFromBinEdges (x ++ x)
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4) :=
                        buildAdjFromBinEdges_rep (x ++ x)
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4
                          (by rw [List.length_append, hk_len, hn_len]) (by rw [List.length_append]; omega) es rawTape (by rw [hm_len]; exact he)
                      have hadjCan : RandomizedRestoration.AdjRep (canonicalInput G) (buildAdjFromBinEdges (x ++ x)
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))
                          (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4) := by
                        refine ⟨hadjG.1, fun a b idx hidx => ?_⟩
                        rw [hadjG.2 a b idx hidx]
                        have heq_adj : (canonicalInput G).adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) =
                            G.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := by
                          rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, canonicalInput_toGraph]
                        rw [heq_adj]
                      have hdbl := buildDoubleAdj_rep (canonicalInput G) _ _ _ hk_len hn_len hadjCan
                      let k_u := unpackFst (unpackSnd (decodeBinaryNatBounded x s1))
                      let n_u := unpackFst (unpackSnd (decodeBinaryNatBounded x s2))
                      let b_u := unpackFst (unpackSnd (decodeBinaryNatBounded x x))
                      let N_u := (k_u ++ n_u) ++ (k_u ++ n_u)
                      let width_u := principalWidthUnary N_u (roundPrecisionUnary N_u b_u)
                      let initLen_u := initializationBitsUnary k_u n_u width_u
                      let N := 2 * (k + n); let width := principalWidth N (roundPrecision N b)
                      let initLen := initializationBits k n width
                      have hN_len : N_u.length = 0 + N := by
                        simp [N_u, k_u, n_u, hk_len, hn_len, N]; omega
                      have hw_len : width_u.length = width := by
                        dsimp only [width_u]; rw [principalWidthUnary_length, roundPrecisionUnary_length, hN_len, hb_len]; simp [width, N]
                      have hinit_len : initLen_u.length = initLen := by
                        dsimp only [initLen_u]; rw [initializationBitsUnary_length, hk_len, hn_len, hw_len]
                      have hmask_all : MaskRep (Finset.univ : Finset (Vertex 0 N)) (List.replicate N_u.length true) := by
                        refine ⟨by simp [hN_len], fun a u hu => ?_⟩
                        simp only [Finset.mem_univ, ite_true]; rw [nthBit_eq, hu, List.getElem?_eq_getElem (by rw [List.length_replicate, hN_len]; exact a.isLt), List.getElem_replicate]; rfl
                      have htape_ok : ∀ j : Fin (((0 + N) * (0 + N)) * width),
                          (rawTape.take initLen_u.length)[j.val]?.getD false =
                            BitProgram.rawSliceSeed initLen (rawTape.take initLen) j := by
                        intro j; rw [hinit_len]; rfl
                      have hdec_eq := principalDecisionBits_eq (doubleEdgeList (canonicalInput G)) Finset.univ _ _ _ _ _
                        hN_len hw_len hdbl hmask_all (BitProgram.rawSliceSeed initLen (rawTape.take initLen)) htape_ok
                      unfold initializeFromTape «initialize» findDoubledState
                      rw [hdec_eq]
                      cases htest : edgeListPrincipalDecision (doubleEdgeList (canonicalInput G))
                          (drawEdges 0 N width (BitProgram.rawSliceSeed initLen (rawTape.take initLen))) Finset.univ with
                      | false => simp [iteBits, hk_len]
                      | true =>
                        simp only [ite_true, iteBits_true]
                        have hext := extractMatchingBits_spec (doubleEdgeList (canonicalInput G)) Finset.univ _ _ _ _ _
                          hN_len hw_len hdbl hmask_all (BitProgram.rawSliceSeed initLen (rawTape.take initLen)) htape_ok
                        cases hpart : (extractMatching (fun _ => edgeListPrincipalDecision (doubleEdgeList (canonicalInput G))
                            (drawEdges 0 N width (BitProgram.rawSliceSeed initLen (rawTape.take initLen))))
                            (doubleEdgeList (canonicalInput G)) (EdgeListGraph.vertices 0 N) Finset.univ).partner with
                        | none => dsimp only [N_u, width_u, initLen_u, k_u, n_u, b_u] at hext; rw [hpart] at hext; dsimp only at hext; rw [hext, iteBits_false]; simp [Option.map]
                        | some f =>
                          dsimp only at hext; rw [hpart] at hext; rcases hext with ⟨hextOk, hpmat⟩
                          simp only [Option.map_some, hextOk, iteBits_true]
                          -- Show `extractFlipBits = encodeFlipSet Y`
                          set Y := (Finset.univ.filter (fun t : Fin k =>
                            ((Equiv.prodCongr finTwoEquiv (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm)
                              (finProdFinEquiv.symm ((Equiv.emptySum (Fin 0) _) (f ((Equiv.emptySum (Fin 0) _).symm
                                (finProdFinEquiv (finTwoEquiv.symm false, finSumFinEquiv (Sum.inl t)))))))).1 = false))
                          have hflip_eq := extractFlipBits_spec k_u n_u
                            (unpackSnd (unpackSnd (extractMatchingBits N_u width_u
                              (buildDoubleAdj k_u n_u (buildAdjFromBinEdges (x ++ x) (k_u ++ n_u) (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4))
                              (rawTape.take initLen_u.length) (List.replicate N_u.length true))))
                            hk_len hn_len f hpmat
                          dsimp only [k_u, n_u, N_u, width_u, initLen_u, b_u] at hflip_eq
                          rw [hflip_eq]
                          -- Apply `flipAdjLoop_rep` to relate `flipAdjLoop` to `flipEdgeListSet (canonicalInput G) Y`
                          have hfl := RandomizedRestoration.flipAdjLoop_rep (canonicalInput G)
                            (buildAdjFromBinEdges (x ++ x) _ _ s4) _ _ (BitProgram.encodeFlipSet Y) _
                            hadjCan hk_len hn_len (le_of_eq hk_len)
                          rw [BitProgram.decodeFlipSet_encodeFlipSet, hk_len, Nat.sub_self] at hfl
                          have hfilt : (Y.sort (· ≤ ·)).filter (fun x : Fin k => 0 ≤ x.val) = Y.sort (· ≤ ·) := by
                            apply List.filter_eq_self.mpr; intro a _; simp
                          dsimp only at hfl; rw [hfilt] at hfl
                          have hstate_eq := encodeAdjAsState_eq (flipEdgeListSet (canonicalInput G) Y)
                            (unpackSnd (flipAdjLoop k_u (BitProgram.encodeFlipSet Y)
                              (packPair n_u (buildAdjFromBinEdges (x ++ x) (k_u ++ n_u) (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4)) k_u))
                            k_u
                            (unpackFst (flipAdjLoop k_u (BitProgram.encodeFlipSet Y)
                              (packPair n_u (buildAdjFromBinEdges (x ++ x) (k_u ++ n_u) (unpackFst (unpackSnd (decodeBinaryNatBounded x s3))) s4)) k_u))
                            hfl.2 hk_len hfl.1
                          have hcan_flip := canonicalInput_flipEdgeListSet G Y
                          dsimp only [N_u, width_u, initLen_u, k_u, n_u, b_u] at hN_len hw_len hinit_len hstate_eq
                          rw [Nat.zero_add] at hN_len
                          rw [hcan_flip] at hstate_eq
                          have hrr : reductionRoundsUnary ((unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2))) ++
                              (unpackFst (unpackSnd (decodeBinaryNatBounded x s1)) ++ unpackFst (unpackSnd (decodeBinaryNatBounded x s2)))) =
                              List.replicate (reductionRounds N) true := by
                            unfold reductionRoundsUnary
                            rw [hN_len]; rfl
                          dsimp only [N_u, width_u, initLen_u, k_u, n_u, b_u] at hextOk
                          rw [hextOk, iteBits_true, hstate_eq, hrr, hN_len, hb_len, hk_len, hinit_len]
                          rfl
                  · rw [if_neg hble] at hdbBnd; rw [hdbBnd]; simp only [boolAnd, iteBits_false]
                    cases he : BitProgram.decodeBinaryEdges k n m s4 with
                    | none => rfl
                    | some pe => simp [hzero, hble]
              · rw [if_neg hmle] at hdm; rw [hdm]; simp only [boolAnd, iteBits_false]
                cases he : BitProgram.decodeBinaryEdges k n m s4 with
                | none => rfl
                | some pe =>
                  rcases pe with ⟨es, rt⟩; have hlen_es : es.length = m := decodeBinaryEdges_length he
                  by_cases hzero : k = 0 ∧ n = 0
                  · rcases hzero with ⟨rfl, rfl⟩
                    have hm0 : m = 0 := by
                      cases m with | zero => rfl | succ _ =>
                        unfold BitProgram.decodeBinaryEdges BitProgram.decodeBinaryVertex at he
                        cases BitProgram.decodeBinaryNat s4 <;> simp at he
                    omega
                  · simp [hzero, hlen_es, hmle]
          · rw [if_neg hnle] at hdn; rw [hdn]; simp only [boolAnd, iteBits_false]
            cases hdm' : BitProgram.decodeBinaryNat s3 with
            | none => simp [Bind.bind, Option.bind]
            | some pm =>
              simp only [Bind.bind, Option.bind]
              cases hde' : BitProgram.decodeBinaryEdges k n pm.1 pm.2 with
              | none => rfl
              | some pe =>
                have hnz : ¬(k = 0 ∧ n = 0) := by omega
                simp [hnz, hnle]
      · rw [if_neg hkle] at hdk; rw [hdk]; simp only [boolAnd, iteBits_false]
        cases hdn' : BitProgram.decodeBinaryNat s2 with
        | none => simp [Bind.bind, Option.bind]
        | some pn =>
          simp only [Bind.bind, Option.bind]
          cases hdm' : BitProgram.decodeBinaryNat pn.2 with
          | none => rfl
          | some pm =>
            simp only [Bind.bind, Option.bind]
            cases hde' : BitProgram.decodeBinaryEdges k pn.1 pm.1 pm.2 with
            | none => rfl
            | some pe =>
              have hnz : ¬(k = 0 ∧ pn.1 = 0) := by omega
              simp [hnz, hkle]

/-- `BitProgram.initBitStage` is in `BitPoly`. -/
@[bitpoly] theorem initBitStage_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => BitProgram.initBitStage (v 0)) :=
  initBitStageImpl_bitPoly.of_eq fun v => initBitStageImpl_eq (v 0)

end RandomizedInitialization
end MMN.RandomizedQuartic
