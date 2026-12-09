/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyUtils
import MMN.IntegralCutSolver
import MMN.TightCutSolver
import MMN.BitPolyTactic

/-! # `BitPoly` realization of residual BFS, integral max-flow, and `CutSearch.findTightCut`

Implements the exact residual-path BFS, augmenting-path max-flow loop, certificate
checker, quotient capacity construction, and tight-cut scan in `BitPoly`.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyCutSolver

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils

/-! ## Residual BFS (`residualPathsBits`) -/

/-- A path table for `d` nodes is stored as `packPair reachMask parentMat`, where:
- `reachMask` has length `d` (`true` at `v` iff `v` is reached from `s`)
- `parentMat` has length `d * d` (`true` at `(v, u)` iff `u` is the chosen predecessor of `v`). -/
def initPathTable (d_u s_u : List Bool) : List Bool :=
  let reach := buildRow (fun v_u => match unaryEq v_u s_u with | true :: _ => true | _ => false) d_u
  let pmat := List.replicate (d_u.length * d_u.length) false
  packPair reach pmat

@[bitpoly] theorem initPathTable_bitPoly {m : ℕ} {fd fs : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hs : BitPoly fs) :
    BitPoly (fun v => initPathTable (fd v) (fs v)) := by bitpoly

/-- One BFS relaxation step on the residual network `(capMat, flowMat)` of order `d_u` and width `w_u`. -/
def residualBfsStep (d_u w_u capMat flowMat st : List Bool) : List Bool :=
  let reach := unpackFst st
  let pmat := unpackSnd st
  let nextReach := buildRow (fun v_u =>
    match boolOr (nthBit reach v_u)
      (unpackFst (firstIdxAux (fun u_u =>
        boolAnd (nthBit reach u_u)
          (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u)) with
    | true :: _ => true | _ => false) d_u
  let nextPmat := concatRows (fun v_u =>
    let already := nthBit reach v_u
    let predRes := firstIdxAux (fun u_u =>
      boolAnd (nthBit reach u_u)
        (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u
    let hasPred := unpackFst predRes
    let predU := unpackSnd predRes
    buildRow (fun u_u =>
      match iteBits already
        (nthBit pmat (List.replicate (v_u.length * d_u.length) true ++ u_u))
        (iteBits hasPred (unaryEq u_u predU) []) with
      | true :: _ => true | _ => false) d_u) d_u
  packPair nextReach nextPmat

@[bitpoly] theorem residualBfsStep_bitPoly {m : ℕ}
    {fd fw fcap ffl fst : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hfl : BitPoly ffl) (hst : BitPoly fst) :
    BitPoly (fun v => residualBfsStep (fd v) (fw v) (fcap v) (ffl v) (fst v)) := by bitpoly

def residualPathsBits (d_u w_u capMat flowMat s_u : List Bool) : List Bool :=
  let d2 := List.replicate (d_u.length * d_u.length) true
  let cap := List.replicate (2 * d_u.length + d2.length + 10) true
  fixedLoop cap (initPathTable d_u s_u) (fun _ st => residualBfsStep d_u w_u capMat flowMat st) d_u

@[bitpoly] theorem residualPathsBits_bitPoly {m : ℕ}
    {fd fw fcap ffl fs : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hfl : BitPoly ffl) (hs : BitPoly fs) :
    BitPoly (fun v => residualPathsBits (fd v) (fw v) (fcap v) (ffl v) (fs v)) := by bitpoly

/-! ## Reconstructing path arcs and augmenting the flow table (`augmentFlowBits`) -/

/-- Trace back from `t_u` to `s_u` using `parentMat` for `d_u` steps, marking traversed directed arcs `(u, v)`
in a `d * d` Boolean matrix `arcMat`. -/
def tracePathArcsStep (d_u s_u pmat st : List Bool) : List Bool :=
  let cur := unpackFst st
  let arcMat := unpackSnd st
  iteBits (unaryEq cur s_u) st
    (let predRes := firstIdxAux (fun u_u =>
        nthBit pmat (List.replicate (cur.length * d_u.length) true ++ u_u)) d_u
     iteBits (unpackFst predRes)
       (let prev := unpackSnd predRes
        let newArcs := concatRows (fun a_u =>
          buildRow (fun b_u =>
            match boolOr (nthBit arcMat (List.replicate (a_u.length * d_u.length) true ++ b_u))
              (boolAnd (unaryEq a_u prev) (unaryEq b_u cur)) with
            | true :: _ => true | _ => false) d_u) d_u
        packPair prev newArcs)
       st)

@[bitpoly] theorem tracePathArcsStep_bitPoly {m : ℕ}
    {fd fs fp fst : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hs : BitPoly fs) (hp : BitPoly fp) (hst : BitPoly fst) :
    BitPoly (fun v => tracePathArcsStep (fd v) (fs v) (fp v) (fst v)) := by bitpoly

def tracePathArcs (d_u s_u t_u pmat : List Bool) : List Bool :=
  let d2 := List.replicate (d_u.length * d_u.length) true
  let cap := List.replicate (2 * d_u.length + d2.length + 10) true
  let initSt := packPair (List.replicate t_u.length true) (List.replicate (d_u.length * d_u.length) false)
  unpackSnd (fixedLoop cap initSt (fun _ st => tracePathArcsStep d_u s_u pmat st) d_u)

@[bitpoly] theorem tracePathArcs_bitPoly {m : ℕ}
    {fd fs ft fp : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hs : BitPoly fs) (ht : BitPoly ft) (hp : BitPoly fp) :
    BitPoly (fun v => tracePathArcs (fd v) (fs v) (ft v) (fp v)) := by bitpoly

def augmentFlowBits (d_u w_u flowMat arcMat : List Bool) : List Bool :=
  let one := padSigned w_u [false, true]
  let negOne := padSigned w_u [true, true]
  concatRows (fun u_u =>
    concatRows (fun v_u =>
      let cur := sMatGet d_u w_u flowMat u_u v_u
      let fwd := nthBit arcMat (List.replicate (u_u.length * d_u.length) true ++ v_u)
      let bwd := nthBit arcMat (List.replicate (v_u.length * d_u.length) true ++ u_u)
      let d1 := iteBits fwd (padSignedAdd w_u cur one) cur
      iteBits bwd (padSignedAdd w_u d1 negOne) d1) d_u) d_u

@[bitpoly] theorem augmentFlowBits_bitPoly {m : ℕ}
    {fd fw ffl farc : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hfl : BitPoly ffl) (harc : BitPoly farc) :
    BitPoly (fun v => augmentFlowBits (fd v) (fw v) (ffl v) (farc v)) := by bitpoly

/-! ## Certificate checker (`checkCutAnswerBits`) and max-flow solver (`solveCutBits`) -/

def checkCutAnswerBits (d_u w_u capMat flowMat s_u t_u reach : List Bool) : List Bool :=
  let allPairsOk := boolNot (unpackFst (firstIdxAux (fun u_u =>
    unpackFst (firstIdxAux (fun v_u =>
      let fuv := sMatGet d_u w_u flowMat u_u v_u
      let fvu := sMatGet d_u w_u flowMat v_u u_u
      let cuv := sMatGet d_u w_u capMat u_u v_u
      let skewOk := signedEqBits fuv (signedNegBits fvu)
      let capOk := signedLeBits fuv cuv
      let satOk := boolOr (boolNot (nthBit reach u_u)) (boolOr (nthBit reach v_u) (signedEqBits fuv cuv))
      boolNot (boolAnd skewOk (boolAnd capOk satOk))) d_u)) d_u))
  let consOk := boolNot (unpackFst (firstIdxAux (fun u_u =>
    let isST := boolOr (unaryEq u_u s_u) (unaryEq u_u t_u)
    let divU := signedSumLoop w_u (fun v_u => sMatGet d_u w_u flowMat u_u v_u) d_u
    boolAnd (boolNot isST) (boolNot (signedIsZeroBits divU))) d_u))
  boolAnd allPairsOk (boolAnd consOk (boolAnd (nthBit reach s_u) (boolNot (nthBit reach t_u))))

@[bitpoly] theorem checkCutAnswerBits_bitPoly {m : ℕ}
    {fd fw fcap ffl fs ft freach : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hfl : BitPoly ffl)
    (hs : BitPoly fs) (ht : BitPoly ft) (hreach : BitPoly freach) :
    BitPoly (fun v => checkCutAnswerBits (fd v) (fw v) (fcap v) (ffl v) (fs v) (ft v) (freach v)) := by bitpoly

/-- Max-flow solver returning `packPair status (packPair flowMat reachMask)`, where
`status = [true]` means a certified min-cut was found, `status = []` means exhausted/failed. -/
def solveCutStep (d_u w_u capMat s_u t_u st : List Bool) : List Bool :=
  let done := unpackFst st
  let rest := unpackSnd st
  let ok := unpackFst rest
  let rest2 := unpackSnd rest
  let flowMat := unpackFst rest2
  let reach := unpackSnd rest2
  iteBits done st
    (let ptab := residualPathsBits d_u w_u capMat flowMat s_u
     let r := unpackFst ptab
     let pmat := unpackSnd ptab
     iteBits (nthBit r t_u)
       (let arcs := tracePathArcs d_u s_u t_u pmat
        let nextFlow := augmentFlowBits d_u w_u flowMat arcs
        packPair [] (packPair [] (packPair nextFlow reach)))
       (let certOk := checkCutAnswerBits d_u w_u capMat flowMat s_u t_u r
        packPair [true] (packPair certOk (packPair flowMat r))))

@[bitpoly] theorem solveCutStep_bitPoly {m : ℕ}
    {fd fw fcap fs ft fst : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hs : BitPoly fs) (ht : BitPoly ft) (hst : BitPoly fst) :
    BitPoly (fun v => solveCutStep (fd v) (fw v) (fcap v) (fs v) (ft v) (fst v)) := by bitpoly

def solveCutBits (d_u w_u capMat s_u t_u fuel_u : List Bool) : List Bool :=
  let cellW := w_u.length + 1
  let matLen := d_u.length * d_u.length * cellW
  let loopCap := List.replicate (2 * matLen + d_u.length + 20) true
  let zeroFlow := List.replicate matLen false
  let initSt := packPair [] (packPair [] (packPair zeroFlow (List.replicate d_u.length false)))
  let finSt := fixedLoop loopCap initSt (fun _ st => solveCutStep d_u w_u capMat s_u t_u st) fuel_u
  let rest := unpackSnd finSt
  packPair (boolAnd (unpackFst finSt) (unpackFst rest)) (unpackSnd (unpackSnd rest))

@[bitpoly] theorem solveCutBits_bitPoly {m : ℕ}
    {fd fw fcap fs ft ffuel : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hs : BitPoly fs) (ht : BitPoly ft) (hfuel : BitPoly ffuel) :
    BitPoly (fun v => solveCutBits (fd v) (fw v) (fcap v) (fs v) (ft v) (ffuel v)) := by bitpoly

end BitPolyCutSolver
end MMN.RandomizedQuartic
