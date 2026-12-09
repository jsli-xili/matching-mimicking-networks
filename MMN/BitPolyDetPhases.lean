/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BoundedSubsetEnum
import MMN.RandomizedInitialization
import MMN.RandomizedRestoration
import MMN.Construction
import MMN.BitPolyTactic

/-!
# Bitstring operations for deterministic construction

Graph decoding, normalization, bounded state search, saturation and local reductions.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyDetPhases

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum RandomizedInitialization

/-! ## 1. Input Parsing & Graph Primitives -/

/-- Parse `encodeBinaryGraph G` into `packPair k_u (packPair n_u (packPair adj rest))`. -/
def parseDetGraphBits (x : List Bool) : List Bool :=
  let cap := true :: x
  let pK := decodeBinaryNatBounded cap x
  let k_u := unpackFst pK
  let r1 := unpackSnd pK
  let pN := decodeBinaryNatBounded cap r1
  let n_u := unpackFst pN
  let r2 := unpackSnd pN
  let pM := decodeBinaryNatBounded cap r2
  let m_u := unpackFst pM
  let zs := unpackSnd pM
  let v_u := k_u ++ n_u
  let adj := buildAdjFromBinEdges cap v_u m_u zs
  let scanned := scanBinEdgesState cap v_u m_u zs
  let rest := unpackSnd (unpackSnd scanned)
  packPair k_u (packPair n_u (packPair adj rest))

/-- Symmetric-difference (XOR) of two `k`-bit masks. -/
def xorMaskBits (k_u aMask bMask : List Bool) : List Bool :=
  buildRow (fun i_u =>
    let a := nthBit aMask i_u
    let b := nthBit bMask i_u
    match boolOr (boolAnd a (boolNot b)) (boolAnd (boolNot a) b) with
    | true :: _ => true | _ => false) k_u

@[bitpoly] theorem xorMaskBits_bitPoly {m : ℕ} {fk fa fb : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => xorMaskBits (fk v) (fa v) (fb v)) := by bitpoly

/-- Active mask for `retainedVertices X`: `X` on terminals `[0..k-1]` and `true` on internals `[k..k+n-1]`. -/
def retainedMaskBits (k_u n_u xMask : List Bool) : List Bool :=
  padFalse k_u xMask ++ buildRow (fun _ => true) n_u

@[bitpoly] theorem retainedMaskBits_bitPoly {m : ℕ} {fk fn fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hx : BitPoly fx) :
    BitPoly (fun v => retainedMaskBits (fk v) (fn v) (fx v)) := by bitpoly

/-- Add undirected edge `(a_u, b_u)` to `v_u × v_u` adjacency matrix `adj` (no self-loop). -/
def addEdgeAdjBits (v_u adj a_u b_u : List Bool) : List Bool :=
  concatRows (fun x_u =>
    buildRow (fun y_u =>
      let isNew := boolAnd (boolNot (unaryEq x_u y_u))
        (boolOr (boolAnd (unaryEq x_u a_u) (unaryEq y_u b_u))
                (boolAnd (unaryEq x_u b_u) (unaryEq y_u a_u)))
      match boolOr (adjGetBits v_u adj x_u y_u) isNew with
      | true :: _ => true | _ => false) v_u) v_u

@[bitpoly] theorem addEdgeAdjBits_bitPoly {m : ℕ} {fv fadj fa fb : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hadj : BitPoly fadj) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun w => addEdgeAdjBits (fv w) (fadj w) (fa w) (fb w)) := by bitpoly

/-- Flip terminals in `yMask` via the verified `flipAdjLoop` (matching `flipEdgeListSet G Y`
bit-for-bit, swapping each flipped terminal with a new leaf). Returns `packPair n'_u adj'`. -/
def flipAdjBits (k_u n_u adj yMask : List Bool) : List Bool :=
  BitPolyAlgebra.flipAdjLoop k_u yMask (packPair n_u adj) k_u

@[bitpoly] theorem flipAdjBits_bitPoly {m : ℕ} {fk fn fadj fy : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hy : BitPoly fy) :
    BitPoly (fun w => flipAdjBits (fk w) (fn w) (fadj w) (fy w)) := by bitpoly

/-! ## 2. Maximum-Cardinality Feasible State Finder (`findMaxStateBits`) -/

/-- Build the `q`-padded adjacency matrix on `k + n + q` vertices:
the `q` padding vertices `[k+n .. k+n+q-1]` are adjacent to all terminals `[0 .. k-1]`. -/
def paddedAdjBits (k_u n_u adj q_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let m_u := v_u ++ q_u
  concatRows (fun x_u =>
    buildRow (fun y_u =>
      let bit :=
        iteBits (boolAnd (unaryLt x_u v_u) (unaryLt y_u v_u))
          (adjGetBits v_u adj x_u y_u)
          (boolOr
            (boolAnd (unaryLt x_u k_u) (boolNot (unaryLt y_u v_u)))
            (boolAnd (boolNot (unaryLt x_u v_u)) (unaryLt y_u k_u)))
      match bit with | true :: _ => true | _ => false) m_u) m_u

@[bitpoly] theorem paddedAdjBits_bitPoly {m : ℕ} {fk fn fadj fq : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hq : BitPoly fq) :
    BitPoly (fun w => paddedAdjBits (fk w) (fn w) (fadj w) (fq w)) := by bitpoly

/-- Find a maximum-cardinality feasible state `Y` by finding the smallest `q ≤ k`
for which the `q`-padded graph has a perfect matching, then reading off which terminals
are matched inside `G` (`mate[t] < k + n`). Returns `packPair found yMask`. -/
def findMaxStateBits (k_u n_u adj : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let res := firstIdxAux (fun q_u =>
    edmondsHasPerfectMatchingBits (v_u ++ q_u) (paddedAdjBits k_u n_u adj q_u)) (true :: k_u)
  iteBits (unpackFst res)
    (let q_u := unpackSnd res
     let m_u := v_u ++ q_u
     let mate := edmondsMaxMatchingBits m_u (paddedAdjBits k_u n_u adj q_u)
     let yMask := buildRow (fun t_u =>
       match unaryLt (readPaddedIdx m_u mate t_u) v_u with
       | true :: _ => true | _ => false) k_u
     packPair [true] yMask)
    (packPair [] [])

@[bitpoly] theorem findMaxStateBits_bitPoly {m : ℕ} {fk fn fadj : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) :
    BitPoly (fun w => findMaxStateBits (fk w) (fn w) (fadj w)) := by bitpoly

/-! ## 3. Internal Pair Deletion, Cross-Witness Scan, Repair Search, Completion & Root Materialization -/

/-- Delete two distinct internal vertices `u_u, v_u` (in `[k .. k+n-1]`) from `(k_u, n_u, adj)`.
Returns `packPair n'_u adj'`. -/
def deleteInternalPairAdjBits (k_u n_u adj u_u v_u : List Bool) : List Bool :=
  let vtot := k_u ++ n_u
  let keepMask := buildRow (fun x_u =>
    match boolAnd (boolNot (unaryEq x_u u_u)) (boolNot (unaryEq x_u v_u)) with
    | true :: _ => true | _ => false) vtot
  let keepElems := concatRows (fun x_u => iteBits (nthBit keepMask x_u) (padFalse vtot x_u) []) vtot
  let v'_u := countTrue keepMask
  let n'_u := unarySub v'_u k_u
  let adj' := concatRows (fun i_u =>
    buildRow (fun j_u =>
      match adjGetBits vtot adj (readPaddedIdx vtot keepElems i_u) (readPaddedIdx vtot keepElems j_u) with
      | true :: _ => true | _ => false) v'_u) v'_u
  packPair n'_u adj'

@[bitpoly] theorem deleteInternalPairAdjBits_bitPoly {m : ℕ} {fk fn fadj fu fv : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => deleteInternalPairAdjBits (fk w) (fn w) (fadj w) (fu w) (fv w)) := by bitpoly

/-- `crossBool G u v x y` in `BitPoly`. -/
def crossBoolBits (v_u adj u_u v_u' x_u y_u : List Bool) : List Bool :=
  boolAnd
    (boolAnd (boolAnd (boolNot (unaryEq x_u u_u)) (boolNot (unaryEq x_u v_u')))
             (boolAnd (boolNot (unaryEq y_u u_u)) (boolNot (unaryEq y_u v_u'))))
    (boolAnd (boolNot (unaryEq x_u y_u))
      (boolOr (boolAnd (adjGetBits v_u adj x_u u_u) (adjGetBits v_u adj v_u' y_u))
              (boolAnd (adjGetBits v_u adj x_u v_u') (adjGetBits v_u adj u_u y_u))))

@[bitpoly] theorem crossBoolBits_bitPoly {m : ℕ} {fv fadj fu fv' fx fy : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hadj : BitPoly fadj) (hu : BitPoly fu) (hv' : BitPoly fv')
    (fx' : BitPoly fx) (fy' : BitPoly fy) :
    BitPoly (fun w => crossBoolBits (fv w) (fadj w) (fu w) (fv' w) (fx w) (fy w)) := by bitpoly

/-- Bypass-repair test `repairOracleOf (edmondsOracle k n) G e X (u, v)`. -/
def repairTestBits (k_u n_u adj xMask u_u v_u : List Bool) : List Bool :=
  let vtot := k_u ++ n_u
  let bAdj := concatRows (fun x_u =>
    buildRow (fun y_u =>
      match boolOr (adjGetBits vtot adj x_u y_u) (crossBoolBits vtot adj u_u v_u x_u y_u) with
      | true :: _ => true | _ => false) vtot) vtot
  let retMask := retainedMaskBits k_u n_u xMask
  let actMask := buildRow (fun x_u =>
    match boolAnd (nthBit retMask x_u)
            (boolAnd (boolNot (unaryEq x_u u_u)) (boolNot (unaryEq x_u v_u))) with
    | true :: _ => true | _ => false) vtot
  edmondsActiveMatchingBits vtot bAdj actMask

@[bitpoly] theorem repairTestBits_bitPoly {m : ℕ} {fk fn fadj fx fu fv : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj)
    (hx : BitPoly fx) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => repairTestBits (fk w) (fn w) (fadj w) (fx w) (fu w) (fv w)) := by bitpoly

/-- Compute `repairBound k = (5 * k).choose 2 + 3 * k = (5*k)*(5*k - 1)/2 + 3*k` in unary. -/
def repairBoundBits (k_u : List Bool) : List Bool :=
  let k5 := k_u ++ k_u ++ k_u ++ k_u ++ k_u
  let prod := List.replicate (k5.length * k5.tail.length) true
  unaryDiv prod [true, true] ++ k_u ++ k_u ++ k_u

@[bitpoly] theorem repairBoundBits_bitPoly {m : ℕ} {fk : (Fin m → List Bool) → List Bool} (hk : BitPoly fk) :
    BitPoly (fun w => repairBoundBits (fk w)) := by bitpoly

/-- Compute `internalBound k = 2 * (k.choose 2 * repairBound k)` in unary. -/
def internalBoundBits (k_u : List Bool) : List Bool :=
  let kC2 := unaryDiv (List.replicate (k_u.length * k_u.tail.length) true) [true, true]
  let rb := repairBoundBits k_u
  let prod := List.replicate (kC2.length * rb.length) true
  prod ++ prod

@[bitpoly] theorem internalBoundBits_bitPoly {m : ℕ} {fk : (Fin m → List Bool) → List Bool} (hk : BitPoly fk) :
    BitPoly (fun w => internalBoundBits (fk w)) := by bitpoly

/-- Read a `k`-bit witness mask at pair `(a_u, b_u)` from the `v*v` table `witMasks`. -/
def readWitMaskBits (k_u v_u witMasks a_u b_u : List Bool) : List Bool :=
  BitPolyArith.sliceAt k_u witMasks (List.replicate (a_u.length * v_u.length) true ++ b_u)

@[bitpoly] theorem readWitMaskBits_bitPoly {m : ℕ} {fk fv fw fa fb : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hv : BitPoly fv) (hw : BitPoly fw) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun w => readWitMaskBits (fk w) (fv w) (fw w) (fa w) (fb w)) := by bitpoly

/-- Find the first cross-witness `(a, b)` for internal pair `(u_u, v_u)` in the `v × v` witness table
`(witValid, witMasks)`. Returns `packPair found xMask`. -/
def findCrossWitnessBits (k_u v_u adj witValid witMasks u_u v_u' : List Bool) : List Bool :=
  let outer := firstIdxAux (fun a_u =>
    unpackFst (firstIdxAux (fun b_u =>
      boolAnd (adjGetBits v_u witValid a_u b_u) (crossBoolBits v_u adj u_u v_u' a_u b_u)) v_u)) v_u
  let found := unpackFst outer
  let a_u := unpackSnd outer
  let inner := firstIdxAux (fun b_u =>
    boolAnd (adjGetBits v_u witValid a_u b_u) (crossBoolBits v_u adj u_u v_u' a_u b_u)) v_u
  let b_u := unpackSnd inner
  iteBits found (packPair [true] (readWitMaskBits k_u v_u witMasks a_u b_u)) (packPair [] [])

@[bitpoly] theorem findCrossWitnessBits_bitPoly {m : ℕ}
    {fk fv fadj fwv fwm fu fv' : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hv : BitPoly fv) (hadj : BitPoly fadj)
    (hwv : BitPoly fwv) (hwm : BitPoly fwm) (hu : BitPoly fu) (hv' : BitPoly fv') :
    BitPoly (fun w => findCrossWitnessBits (fk w) (fv w) (fadj w) (fwv w) (fwm w) (fu w) (fv' w)) := by bitpoly

/-- Complete a nonmatching state `xMask` by greedily adding non-edges `(a, b)` that do not
create a perfect matching on `retainedVertices X` (matching `completeState`). -/
def completeStateStepBits (env st : List Bool) : List Bool :=
  let k_u := unpackFst env
  let r1 := unpackSnd env
  let n_u := unpackFst r1
  let xMask := unpackSnd r1
  let v_u := k_u ++ n_u
  let retMask := retainedMaskBits k_u n_u xMask
  let pairIdx := unpackFst st
  let adj := unpackSnd st
  let a_u := unaryDiv pairIdx v_u
  let b_u := unarySub pairIdx (List.replicate (a_u.length * v_u.length) true)
  let nextIdx := true :: pairIdx
  iteBits (boolOr (unaryEq a_u b_u) (adjGetBits v_u adj a_u b_u))
    (packPair nextIdx adj)
    (let adj' := addEdgeAdjBits v_u adj a_u b_u
     iteBits (edmondsActiveMatchingBits v_u adj' retMask)
       (packPair nextIdx adj)
       (packPair nextIdx adj'))

@[bitpoly] theorem completeStateStepBits_bitPoly :
    BitPoly (fun w : Fin 2 → List Bool => completeStateStepBits (w 0) (w 1)) := by bitpoly

def completeStateBits (k_u n_u adj xMask : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let clock := List.replicate (v_u.length * v_u.length) true
  unpackSnd (iterBits completeStateStepBits clock (packPair k_u (packPair n_u xMask)) (packPair [] adj))

private theorem iteBits_length_le (c t e : List Bool) {B : ℕ}
    (ht : t.length ≤ B) (he : e.length ≤ B) : (iteBits c t e).length ≤ B := by
  cases c with
  | nil => exact he
  | cons b _ => cases b <;> assumption

private theorem iterBits_length_of_step_add {step : List Bool → List Bool → List Bool}
    (B : List Bool → ℕ)
    (hstep : ∀ env st, (step env st).length ≤ st.length + B env)
    (clock env init : List Bool) :
    (iterBits step clock env init).length ≤ init.length + clock.length * B env := by
  induction clock with
  | nil => simp [iterBits_nil]
  | cons _ cs ih =>
    rw [iterBits_cons, List.length_cons]
    have h1 := hstep env (iterBits step cs env init)
    have h2 : (cs.length + 1) * B env = cs.length * B env + B env := by ring
    omega

private theorem completeState_iter_len (clock env init : List Bool) :
    (iterBits completeStateStepBits clock env init).length ≤
      10 * (clock.length + env.length + init.length + 1) ^ 3 := by
  have hstep : ∀ e st, (completeStateStepBits e st).length ≤
      st.length + (e.length * e.length + 4) := by
    intro e st
    have h0 := two_unpackFst_add_unpackSnd_le st
    have he0 := two_unpackFst_add_unpackSnd_le e
    have he1 := two_unpackFst_add_unpackSnd_le (unpackSnd e)
    have hv_le : (unpackFst e ++ unpackFst (unpackSnd e)).length ≤ e.length := by
      simp only [List.length_append]; omega
    have hadd_len : ∀ a b,
        (addEdgeAdjBits (unpackFst e ++ unpackFst (unpackSnd e)) (unpackSnd st) a b).length =
        (unpackFst e ++ unpackFst (unpackSnd e)).length * (unpackFst e ++ unpackFst (unpackSnd e)).length := by
      intro a b; unfold addEdgeAdjBits
      exact concatRows_length_const _ _ _ (fun _ => buildRow_length _ _)
    have hsq : (unpackFst e ++ unpackFst (unpackSnd e)).length * (unpackFst e ++ unpackFst (unpackSnd e)).length ≤
        e.length * e.length := Nat.mul_le_mul hv_le hv_le
    unfold completeStateStepBits; dsimp only
    apply iteBits_length_le
    · simp only [packPair_length, List.length_cons]; omega
    · apply iteBits_length_le
      · simp only [packPair_length, List.length_cons]; omega
      · simp only [packPair_length, List.length_cons, hadd_len]; omega
  have hlin := @iterBits_length_of_step_add completeStateStepBits
    (fun e => e.length * e.length + 4) hstep clock env init
  refine hlin.trans ?_
  generalize clock.length = c; generalize env.length = e; generalize init.length = i
  set N := c + e + i + 1
  have hN1 : 1 ≤ N := by omega
  have hNN1 : 1 ≤ N * N := Nat.mul_pos hN1 hN1
  have hsq : e * e ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have h1 : e * e + 4 ≤ 5 * (N * N) := by omega
  have h2 : c * (e * e + 4) ≤ N * (5 * (N * N)) := Nat.mul_le_mul (by omega) h1
  have hmul5 : N * (5 * (N * N)) = 5 * (N * (N * N)) := by ring
  have h3 : i ≤ N * (N * N) := (by omega : i ≤ N).trans (Nat.le_mul_of_pos_right N hNN1)
  have hpow : N ^ 3 = N * (N * N) := by ring
  rw [hpow]; omega

@[bitpoly] theorem completeStateBits_bitPoly {m : ℕ} {fk fn fadj fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hx : BitPoly fx) :
    BitPoly (fun w => completeStateBits (fk w) (fn w) (fadj w) (fx w)) := by
  have hv := BitPoly.append hk hn
  have hclock := BitPoly.unaryMul hv hv
  have henv := BitPoly.packPair hk (BitPoly.packPair hn hx)
  have hinit := BitPoly.packPair BitPoly.nil hadj
  exact BitPoly.unpackSnd (iterBits_bitPoly completeStateStepBits_bitPoly hclock henv hinit 10 3 completeState_iter_len)

/-- Compute `(valid, dMask)` for root candidate `r_u` in completed graph `(k_u, n_u, cAdj)` at state `xMask`.
Returns `packPair valid dMask` where `valid = [true]` iff `rootCandidateValid D r`. -/
def rootCandidateAtBits (k_u n_u cAdj xMask r_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let sMask := retainedMaskBits k_u n_u xMask
  let bMask := buildRow (fun x_u =>
    let isUniv := boolAnd (nthBit sMask x_u)
      (boolNot (unpackFst (firstIdxAux (fun y_u =>
        boolAnd (nthBit sMask y_u)
          (boolAnd (boolNot (unaryEq x_u y_u)) (boolNot (adjGetBits v_u cAdj x_u y_u)))) v_u)))
    match isUniv with | true :: _ => true | _ => false) v_u
  let dMask := buildRow (fun y_u =>
    let inD := boolAnd (boolAnd (nthBit sMask y_u) (boolNot (nthBit bMask y_u)))
      (boolOr (unaryEq y_u r_u) (adjGetBits v_u cAdj r_u y_u))
    match inD with | true :: _ => true | _ => false) v_u
  let dCard := countTrue dMask
  let hasTerm := unpackFst (firstIdxAux (fun t_u => nthBit dMask t_u) k_u)
  let valid := boolAnd (boolAnd (nthBit dMask r_u) (boolNot hasTerm))
    (boolAnd (unaryIsOddBits dCard) (boolNot (unaryEq dCard [true])))
  packPair valid dMask

@[bitpoly] theorem rootCandidateAtBits_bitPoly {m : ℕ} {fk fn fc fx fr : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hc : BitPoly fc) (hx : BitPoly fx) (hr : BitPoly fr) :
    BitPoly (fun w => rootCandidateAtBits (fk w) (fn w) (fc w) (fx w) (fr w)) := by bitpoly

/-- Materialize the root quotient candidate `materializeRoot (edmondsOracle k n) G D r`.
Returns `packPair n'_u adj'`. -/
def materializeRootBits (k_u n_u adj dMask r_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let neighMask := buildRow (fun y_u =>
    let isN := boolAnd (boolNot (nthBit dMask y_u))
      (edmondsActiveMatchingBits v_u adj (maskWithBit v_u dMask y_u))
    match isN with | true :: _ => true | _ => false) v_u
  let keepMask := buildRow (fun x_u =>
    match boolOr (boolNot (nthBit dMask x_u)) (unaryEq x_u r_u) with
    | true :: _ => true | _ => false) v_u
  let keepElems := concatRows (fun x_u => iteBits (nthBit keepMask x_u) (padFalse v_u x_u) []) v_u
  let v'_u := countTrue keepMask
  let n'_u := unarySub v'_u k_u
  let adj' := concatRows (fun i_u =>
    buildRow (fun j_u =>
      let xi := readPaddedIdx v_u keepElems i_u
      let yj := readPaddedIdx v_u keepElems j_u
      let bit :=
        iteBits (unaryEq xi yj) []
          (iteBits (unaryEq xi r_u) (nthBit neighMask yj)
            (iteBits (unaryEq yj r_u) (nthBit neighMask xi)
              (adjGetBits v_u adj xi yj)))
      match bit with | true :: _ => true | _ => false) v'_u) v'_u
  packPair n'_u adj'

@[bitpoly] theorem materializeRootBits_bitPoly {m : ℕ} {fk fn fadj fd fr : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hd : BitPoly fd) (hr : BitPoly fr) :
    BitPoly (fun w => materializeRootBits (fk w) (fn w) (fadj w) (fd w) (fr w)) := by bitpoly

/-- Scan internal matched pairs of `(k_u, n_u, adj)` against `(witValid, witMasks)`.
Returns:
- `packPair [true] (packPair u_u v_u)` if a safe internal pair `(u, v)` is found for deletion;
- `packPair [] xMask` if every pair has a witness and `xMask` is the first witness state
  with `countRepairs > repairBound k`. -/
def scanAndSearchRepairsBits (k_u n_u adj witValid witMasks : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let adjInt := concatRows (fun i_u =>
    buildRow (fun j_u =>
      match adjGetBits v_u adj (k_u ++ i_u) (k_u ++ j_u) with
      | true :: _ => true | _ => false) n_u) n_u
  let mateInt := edmondsMaxMatchingBits n_u adjInt
  -- Representative internal indices `i < mateInt[i]`
  let repMask := buildRow (fun i_u =>
    match unaryLt i_u (readPaddedIdx n_u mateInt i_u) with
    | true :: _ => true | _ => false) n_u
  let p_u := countTrue repMask
  let pairU := concatRows (fun i_u => iteBits (nthBit repMask i_u) (padFalse v_u (k_u ++ i_u)) []) n_u
  let pairV := concatRows (fun i_u =>
    iteBits (nthBit repMask i_u) (padFalse v_u (k_u ++ readPaddedIdx n_u mateInt i_u)) []) n_u
  -- Search for a pair `f < p` with no cross witness.
  let safeRes := firstIdxAux (fun f_u =>
    boolNot (unpackFst (findCrossWitnessBits k_u v_u adj witValid witMasks
      (readPaddedIdx v_u pairU f_u) (readPaddedIdx v_u pairV f_u)))) p_u
  iteBits (unpackFst safeRes)
    (let f_u := unpackSnd safeRes
     packPair [true] (packPair (readPaddedIdx v_u pairU f_u) (readPaddedIdx v_u pairV f_u)))
    (let rb := repairBoundBits k_u
     let goodRes := firstIdxAux (fun f_u =>
       let xMask := unpackSnd (findCrossWitnessBits k_u v_u adj witValid witMasks
         (readPaddedIdx v_u pairU f_u) (readPaddedIdx v_u pairV f_u))
       let cnt := countTrue (buildRow (fun g_u =>
         match repairTestBits k_u n_u adj xMask
           (readPaddedIdx v_u pairU g_u) (readPaddedIdx v_u pairV g_u) with
         | true :: _ => true | _ => false) p_u)
       unaryLt rb cnt) p_u
     let f_u := unpackSnd goodRes
     let xMask := unpackSnd (findCrossWitnessBits k_u v_u adj witValid witMasks
       (readPaddedIdx v_u pairU f_u) (readPaddedIdx v_u pairV f_u))
     packPair [] xMask)

@[bitpoly] theorem scanAndSearchRepairsBits_bitPoly {m : ℕ}
    {fk fn fadj fwv fwm : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj)
    (hwv : BitPoly fwv) (hwm : BitPoly fwm) :
    BitPoly (fun w => scanAndSearchRepairsBits (fk w) (fn w) (fadj w) (fwv w) (fwm w)) := by bitpoly

end BitPolyDetPhases
end MMN.RandomizedQuartic
