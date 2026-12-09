/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyDetPhases
import MMN.BitStackSpace
import MMN.BitPolyTactic

/-!
# Deterministic construction machine

A common reduction step handles original and translated terminal coordinates.
-/

namespace MMN.RandomizedQuartic
namespace DetConstructMachine

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases RandomizedInitialization

attribute [bitpoly]
  BitPolyArith.sliceAt_bitPoly
  addEdgeAdjBits_bitPoly
  adjGetBits_bitPoly
  buildAdjFromBinEdges_bitPoly
  buildRow_bitPoly
  completeStateBits_bitPoly
  concatRows_bitPoly
  countTrue_bitPoly
  deleteInternalPairAdjBits_bitPoly
  edmondsActiveMatchingBits_bitPoly
  findMaxStateBits_bitPoly
  flipAdjBits_bitPoly
  internalBoundBits_bitPoly
  iteBits_bitPoly
  materializeRootBits_bitPoly
  nextBoundedSubsetBits_bitPoly
  padFalse_bitPoly
  retainedMaskBits_bitPoly
  rootCandidateAtBits_bitPoly
  scanAndSearchRepairsBits_bitPoly
  scanBinEdgesState_bitPoly
  serializeAdjGraph_bitPoly
  unaryDiv_bitPoly
  unarySub_bitPoly
  xorMaskBits_bitPoly

/-! ## 1. State Tagging, Bit Reversal & Witness Table Updaters -/

/-- Test whether `st` starts with the 4-false internal-state tag `[false, false, false, false]`. -/
def isInternalStateBits (st : List Bool) : List Bool :=
  let b0 := nthBit st []
  let b1 := nthBit st [true]
  let b2 := nthBit st [true, true]
  let b3 := nthBit st [true, true, true]
  let lenOk := unaryLt [true, true, true] st
  boolAnd lenOk (boolAnd (boolAnd (boolNot b0) (boolNot b1)) (boolAnd (boolNot b2) (boolNot b3)))

@[bitpoly] theorem isInternalStateBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => isInternalStateBits (f v)) := by bitpoly

def stripInternalTag (st : List Bool) : List Bool :=
  st.tail.tail.tail.tail

@[bitpoly] theorem stripInternalTag_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => stripInternalTag (f v)) := by bitpoly

def contState (payload : List Bool) : List Bool :=
  true :: false :: false :: false :: false :: payload

@[bitpoly] theorem contState_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => contState (f v)) := by bitpoly

def haltOut (outBits : List Bool) : List Bool :=
  false :: outBits

@[bitpoly] theorem haltOut_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => haltOut (f v)) := by bitpoly

def packDetPayload (phase fixed graph sat cand : List Bool) : List Bool :=
  packPair phase (packPair fixed (packPair graph (packPair sat cand)))

@[bitpoly] theorem packDetPayload_bitPoly {m : ℕ} {f1 f2 f3 f4 f5 : (Fin m → List Bool) → List Bool}
    (h1 : BitPoly f1) (h2 : BitPoly f2) (h3 : BitPoly f3) (h4 : BitPoly f4) (h5 : BitPoly f5) :
    BitPoly (fun v => packDetPayload (f1 v) (f2 v) (f3 v) (f4 v) (f5 v)) := by bitpoly

def reverseBits (xs : List Bool) : List Bool :=
  buildRow (fun i_u =>
    match nthBit xs (unarySub xs (true :: i_u)) with
    | true :: _ => true | _ => false) xs

@[bitpoly] theorem reverseBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => reverseBits (f v)) := by bitpoly

def peelBinNatBits (xs : List Bool) : List Bool :=
  let len_u := readUnaryVal xs
  let ys := readUnaryRest xs
  packPair (reverseBits (ys.take len_u.length)) (ys.drop len_u.length)

@[bitpoly] theorem peelBinNatBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => peelBinNatBits (f v)) := by bitpoly

def setWitValidBits (v_u witValid a_u b_u : List Bool) : List Bool :=
  concatRows (fun x_u =>
    buildRow (fun y_u =>
      match boolOr (adjGetBits v_u witValid x_u y_u)
              (boolAnd (unaryEq x_u a_u) (unaryEq y_u b_u)) with
      | true :: _ => true | _ => false) v_u) v_u

@[bitpoly] theorem setWitValidBits_bitPoly {m : ℕ} {fv fw fa fb : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hw : BitPoly fw) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun w => setWitValidBits (fv w) (fw w) (fa w) (fb w)) := by bitpoly

def setWitMaskBits (k_u v_u witMasks a_u b_u xMask : List Bool) : List Bool :=
  let target := List.replicate (a_u.length * v_u.length) true ++ b_u
  let total := List.replicate (v_u.length * v_u.length) true
  concatRows (fun idx_u =>
    iteBits (unaryEq idx_u target)
      (padFalse k_u xMask)
      (BitPolyArith.sliceAt k_u witMasks idx_u)) total

@[bitpoly] theorem setWitMaskBits_bitPoly {m : ℕ} {fk fv fw fa fb fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hv : BitPoly fv) (hw : BitPoly fw)
    (ha : BitPoly fa) (hb : BitPoly fb) (hx : BitPoly fx) :
    BitPoly (fun w => setWitMaskBits (fk w) (fv w) (fw w) (fa w) (fb w) (fx w)) := by bitpoly

def boolXorBits (a b : List Bool) : List Bool :=
  boolOr (boolAnd a (boolNot b)) (boolAnd (boolNot a) b)

@[bitpoly] theorem boolXorBits_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun w => boolXorBits (fa w) (fb w)) := by bitpoly

def unaryMinBits (a_u b_u : List Bool) : List Bool :=
  iteBits (unaryLt a_u b_u) a_u b_u

@[bitpoly] theorem unaryMinBits_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun w => unaryMinBits (fa w) (fb w)) := by bitpoly

def haltEmptyFamilyBits (k_u : List Bool) : List Bool :=
  let k1 := true :: k_u
  let emptyAdj := buildRow (fun _ => false) (List.replicate (k1.length * k1.length) true)
  haltOut (serializeAdjGraph k_u [true] emptyAdj).tail

@[bitpoly] theorem haltEmptyFamilyBits_bitPoly {m : ℕ} {fk : (Fin m → List Bool) → List Bool} (hk : BitPoly fk) :
    BitPoly (fun w => haltEmptyFamilyBits (fk w)) := by bitpoly

/-! ## 2. Phase 0 (Header Decoding & Initialization) -/

/-- Finalize initialization for original coordinates once `(k_u, n_u, m_u, zs)` are decoded. -/
def initOrigCore (k_u n_u adj maxRes : List Bool) : List Bool :=
  iteBits (unpackFst maxRes)
    (let yMax := padFalse k_u (unpackSnd maxRes)
     let r0_u := countTrue yMax
     let b_u := unaryMinBits k_u (true :: true :: r0_u)
     let graph0 := flipAdjBits k_u n_u adj yMax
     let fixed := packPair k_u (packPair yMax (packPair yMax b_u))
     contState (packDetPayload [true] fixed graph0 [] []))
    (haltEmptyFamilyBits k_u)

@[bitpoly] theorem initOrigCore_bitPoly {m : ℕ} {fk fn fadj fmax : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hmax : BitPoly fmax) :
    BitPoly (fun w => initOrigCore (fk w) (fn w) (fadj w) (fmax w)) := by bitpoly

def initTransCore (k_u flipY graph0 maxRes : List Bool) : List Bool :=
  iteBits (unpackFst maxRes)
    (let uMax := padFalse k_u (unpackSnd maxRes)
     let r0_u := countTrue uMax
     let b_u := unaryMinBits k_u (true :: true :: r0_u)
     let yRef := buildRow (fun _ => false) k_u
     let fixed := packPair k_u (packPair flipY (packPair yRef b_u))
     contState (packDetPayload [true] fixed graph0 [] []))
    (haltEmptyFamilyBits k_u)

@[bitpoly] theorem initTransCore_bitPoly {m : ℕ} {fk ffl fg0 fmax : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hfl : BitPoly ffl) (hg0 : BitPoly fg0) (hmax : BitPoly fmax) :
    BitPoly (fun w => initTransCore (fk w) (ffl w) (fg0 w) (fmax w)) := by bitpoly

def finishHeaderInit (transMode : Bool) (k_u n_u m_u zs : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let cap := true :: v_u
  let adj := buildAdjFromBinEdges cap v_u m_u zs
  if transMode then
    let rest := unpackSnd (scanBinEdgesState cap v_u m_u zs)
    let flipY := padFalse k_u rest
    let graph0 := flipAdjBits k_u n_u adj flipY
    initTransCore k_u flipY graph0 (findMaxStateBits k_u (unpackFst graph0) (unpackSnd graph0))
  else
    initOrigCore k_u n_u adj (findMaxStateBits k_u n_u adj)

@[bitpoly] theorem finishHeaderInit_bitPoly (transMode : Bool) {m : ℕ}
    {fk fn fm fz : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun w => finishHeaderInit transMode (fk w) (fn w) (fm w) (fz w)) := by bitpoly

def phaseRawEntryStep (st : List Bool) : List Bool :=
  let peeled := peelBinNatBits st
  let hdr := packPair [] (packPair [] (packPair (unpackFst peeled) (packPair [] (unpackSnd peeled))))
  contState (packDetPayload [] hdr [] [] [])

@[bitpoly] theorem phaseRawEntryStep_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun w => phaseRawEntryStep (f w)) := by bitpoly

def phase0HeaderStep (transMode : Bool) (hdr : List Bool) : List Bool :=
  let doneCnt := unpackFst hdr
  let h1 := unpackSnd hdr
  let valsAcc := unpackFst h1
  let h2 := unpackSnd h1
  let curBits := unpackFst h2
  let h3 := unpackSnd h2
  let curUnary := unpackFst h3
  let restStream := unpackSnd h3
  iteBits (unaryLt [] curBits)
    (let acc2 := curUnary ++ curUnary
     let acc' := iteBits (nthBit curBits []) (true :: acc2) acc2
     let hdr' := packPair doneCnt (packPair valsAcc (packPair curBits.tail (packPair acc' restStream)))
     contState (packDetPayload [] hdr' [] [] []))
    (iteBits (unaryEq doneCnt [])
      (let p := peelBinNatBits restStream
       let hdr' := packPair [true] (packPair curUnary (packPair (unpackFst p) (packPair [] (unpackSnd p))))
       contState (packDetPayload [] hdr' [] [] []))
      (iteBits (unaryEq doneCnt [true])
        (let p := peelBinNatBits restStream
         let hdr' := packPair [true, true] (packPair (packPair valsAcc curUnary)
           (packPair (unpackFst p) (packPair [] (unpackSnd p))))
         contState (packDetPayload [] hdr' [] [] []))
        (finishHeaderInit transMode (unpackFst valsAcc) (unpackSnd valsAcc) curUnary restStream)))

@[bitpoly] theorem phase0HeaderStep_bitPoly (transMode : Bool) {m : ℕ}
    {fh : (Fin m → List Bool) → List Bool} (hh : BitPoly fh) :
    BitPoly (fun w => phase0HeaderStep transMode (fh w)) := by bitpoly

/-! ## 3. Shared Reduction Phases 1–4 -/

/-- Phase 1 (`CheckSize`, `phase = [true]`): if `n_u ≤ internalBound k`, unflip by `flipY`,
serialize, and HALT; else initialize Phase 2 (`Saturate`). -/
def phase1CheckSizeStep (fixed graph : List Bool) : List Bool :=
  let k_u := unpackFst fixed
  let flipY := unpackFst (unpackSnd fixed)
  let n_u := unpackFst graph
  let adj := unpackSnd graph
  let ib := internalBoundBits k_u
  iteBits (unaryLt ib n_u)
    (let v_u := k_u ++ n_u
     let v2 := List.replicate (v_u.length * v_u.length) true
     let witValid := buildRow (fun _ => false) v2
     let witMasks := buildRow (fun _ => false) (List.replicate (v2.length * k_u.length) true)
     let mask0 := buildRow (fun _ => false) k_u
     let sat := packPair [] (packPair witValid (packPair witMasks mask0))
     contState (packDetPayload [true, true] fixed graph sat []))
    (let outGraph := flipAdjBits k_u n_u adj flipY
     haltOut (serializeAdjGraph k_u (unpackFst outGraph) (unpackSnd outGraph)).tail)

@[bitpoly] theorem phase1CheckSizeStep_bitPoly {m : ℕ}
    {ff fg : (Fin m → List Bool) → List Bool} (hf : BitPoly ff) (hg : BitPoly fg) :
    BitPoly (fun w => phase1CheckSizeStep (ff w) (fg w)) := by bitpoly

def phase2SaturateStep (fixed graph sat : List Bool) : List Bool :=
  let k_u := unpackFst fixed
  let f1 := unpackSnd (unpackSnd fixed)
  let yRef := unpackFst f1
  let b_u := unpackSnd f1
  let n_u := unpackFst graph
  let adj := unpackSnd graph
  let v_u := k_u ++ n_u
  let v2 := List.replicate (v_u.length * v_u.length) true
  let pairIdx := unpackFst sat
  let s1 := unpackSnd sat
  let witValid := unpackFst s1
  let s2 := unpackSnd s1
  let witMasks := unpackFst s2
  let mask := unpackSnd s2
  iteBits (unaryLt pairIdx v2)
    (let a_u := unaryDiv pairIdx v_u
     let bIdx_u := unarySub pairIdx (List.replicate (a_u.length * v_u.length) true)
     let nextIdx := true :: pairIdx
     let mask0 := buildRow (fun _ => false) k_u
     iteBits (boolAnd (unaryLt a_u bIdx_u) (boolNot (adjGetBits v_u adj a_u bIdx_u)))
       (let xMask := xorMaskBits k_u mask yRef
        let retMask := retainedMaskBits k_u n_u xMask
        let adjPlus := addEdgeAdjBits v_u adj a_u bIdx_u
        let m1 := edmondsActiveMatchingBits v_u adj retMask
        let m2 := edmondsActiveMatchingBits v_u adjPlus retMask
        iteBits (boolXorBits m1 m2)
          (let witValid' := setWitValidBits v_u witValid a_u bIdx_u
           let witMasks' := setWitMaskBits k_u v_u witMasks a_u bIdx_u xMask
           let sat' := packPair nextIdx (packPair witValid' (packPair witMasks' mask0))
           contState (packDetPayload [true, true] fixed graph sat' []))
          (let nxt := nextBoundedSubsetBits k_u b_u mask
           iteBits (unpackFst nxt)
             (let sat' := packPair pairIdx (packPair witValid (packPair witMasks (unpackSnd nxt)))
              contState (packDetPayload [true, true] fixed graph sat' []))
             (let graph' := packPair n_u adjPlus
              let sat' := packPair nextIdx (packPair witValid (packPair witMasks mask0))
              contState (packDetPayload [true, true] fixed graph' sat' []))))
       (let sat' := packPair nextIdx (packPair witValid (packPair witMasks mask0))
        contState (packDetPayload [true, true] fixed graph sat' [])))
    (contState (packDetPayload [true, true, true] fixed graph sat []))

@[bitpoly] theorem phase2SaturateStep_bitPoly {m : ℕ}
    {ff fg fs : (Fin m → List Bool) → List Bool} (hf : BitPoly ff) (hg : BitPoly fg) (hs : BitPoly fs) :
    BitPoly (fun w => phase2SaturateStep (ff w) (fg w) (fs w)) := by bitpoly

def phase3ScanStep (fixed graph sat : List Bool) : List Bool :=
  let k_u := unpackFst fixed
  let n_u := unpackFst graph
  let adj := unpackSnd graph
  let s1 := unpackSnd sat
  let witValid := unpackFst s1
  let witMasks := unpackFst (unpackSnd s1)
  let scanRes := scanAndSearchRepairsBits k_u n_u adj witValid witMasks
  iteBits (unpackFst scanRes)
    (let uv := unpackSnd scanRes
     let graph' := deleteInternalPairAdjBits k_u n_u adj (unpackFst uv) (unpackSnd uv)
     contState (packDetPayload [true] fixed graph' [] []))
    (let xWit := unpackSnd scanRes
     let cAdj := completeStateBits k_u n_u adj xWit
     let mask0 := buildRow (fun _ => false) k_u
     let sat' := packPair [] (packPair [] (packPair [] mask0))
     let cand := packPair cAdj (packPair xWit (packPair [] (packPair [] (packPair [] []))))
     contState (packDetPayload [true, true, true, true] fixed graph sat' cand))

@[bitpoly] theorem phase3ScanStep_bitPoly {m : ℕ}
    {ff fg fs : (Fin m → List Bool) → List Bool} (hf : BitPoly ff) (hg : BitPoly fg) (hs : BitPoly fs) :
    BitPoly (fun w => phase3ScanStep (ff w) (fg w) (fs w)) := by bitpoly

def phase4SearchStep (fixed graph sat cand : List Bool) : List Bool :=
  let k_u := unpackFst fixed
  let f1 := unpackSnd (unpackSnd fixed)
  let yRef := unpackFst f1
  let b_u := unpackSnd f1
  let n_u := unpackFst graph
  let adj := unpackSnd graph
  let v_u := k_u ++ n_u
  let mask := unpackSnd (unpackSnd (unpackSnd sat))
  let cAdj := unpackFst cand
  let c1 := unpackSnd cand
  let xWit := unpackFst c1
  let c2 := unpackSnd c1
  let candIdx := unpackFst c2
  let c3 := unpackSnd c2
  let candActive := unpackFst c3
  let candGraph := unpackSnd c3
  let candN := unpackFst candGraph
  let candAdj := unpackSnd candGraph
  let mask0 := buildRow (fun _ => false) k_u
  let nextCandIdx := true :: candIdx
  iteBits candActive
    (let xMask := xorMaskBits k_u mask yRef
     let retG := retainedMaskBits k_u n_u xMask
     let retH := retainedMaskBits k_u candN xMask
     let mG := edmondsActiveMatchingBits v_u adj retG
     let mH := edmondsActiveMatchingBits (k_u ++ candN) candAdj retH
     iteBits (boolXorBits mG mH)
       (let sat' := packPair [] (packPair [] (packPair [] mask0))
        let cand' := packPair cAdj (packPair xWit (packPair nextCandIdx (packPair [] (packPair [] []))))
        contState (packDetPayload [true, true, true, true] fixed graph sat' cand'))
       (let nxt := nextBoundedSubsetBits k_u b_u mask
        iteBits (unpackFst nxt)
          (let sat' := packPair [] (packPair [] (packPair [] (unpackSnd nxt)))
           contState (packDetPayload [true, true, true, true] fixed graph sat' cand))
          (contState (packDetPayload [true] fixed candGraph [] []))))
    (let rc := rootCandidateAtBits k_u n_u cAdj xWit candIdx
     iteBits (unpackFst rc)
       (let hGraph := materializeRootBits k_u n_u adj (unpackSnd rc) candIdx
        let sat' := packPair [] (packPair [] (packPair [] mask0))
        let cand' := packPair cAdj (packPair xWit (packPair candIdx (packPair [true] hGraph)))
        contState (packDetPayload [true, true, true, true] fixed graph sat' cand'))
       (let sat' := packPair [] (packPair [] (packPair [] mask0))
        let cand' := packPair cAdj (packPair xWit (packPair nextCandIdx (packPair [] (packPair [] []))))
        contState (packDetPayload [true, true, true, true] fixed graph sat' cand')))

@[bitpoly] theorem phase4SearchStep_bitPoly {m : ℕ}
    {ff fg fs fc : (Fin m → List Bool) → List Bool}
    (hf : BitPoly ff) (hg : BitPoly fg) (hs : BitPoly fs) (hc : BitPoly fc) :
    BitPoly (fun w => phase4SearchStep (ff w) (fg w) (fs w) (fc w)) := by bitpoly

/-! ## 4. Master Flat `doWhile` Step Function & `BitPoly` Proof -/

/-- Unified flat step function for `BitStackTM.doWhile_finTM2_time_space`. -/
def detConstructStep (transMode : Bool) (st : List Bool) : List Bool :=
  iteBits (isInternalStateBits st)
    (let payload := stripInternalTag st
     let phase := unpackFst payload
     let p1 := unpackSnd payload
     let fixed := unpackFst p1
     let p2 := unpackSnd p1
     let graph := unpackFst p2
     let p3 := unpackSnd p2
     let sat := unpackFst p3
     let cand := unpackSnd p3
     iteBits (unaryEq phase [])
       (phase0HeaderStep transMode fixed)
       (iteBits (unaryEq phase [true])
         (phase1CheckSizeStep fixed graph)
         (iteBits (unaryEq phase [true, true])
           (phase2SaturateStep fixed graph sat)
           (iteBits (unaryEq phase [true, true, true])
             (phase3ScanStep fixed graph sat)
             (phase4SearchStep fixed graph sat cand)))))
    (phaseRawEntryStep st)

theorem detConstructStep_bitPoly (transMode : Bool) :
    BitPoly (fun v : Fin 1 → List Bool => detConstructStep transMode (v 0)) := by bitpoly

end DetConstructMachine
end MMN.RandomizedQuartic
