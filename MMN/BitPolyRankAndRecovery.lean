/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyMatching
import MMN.BitPolyTactic

/-!
# Bitstring rank search and certificate recovery

Internal pairing, weighted Tutte determinants, maximal minors and isolation.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyRankAndRecovery

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching

/-! ## 1. Internal pairing extraction (`extractInternalPairingBits`) -/

/-- Build the mask of all internal vertices (`pos ≥ k`) in a graph of order `v = k + n`. -/
def internalMaskBits (k_u n_u : List Bool) : List Bool :=
  List.replicate k_u.length false ++ List.replicate n_u.length true

@[bitpoly] theorem internalMaskBits_bitPoly {m : ℕ} {fk fn : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) :
    BitPoly (fun v => internalMaskBits (fk v) (fn v)) := by bitpoly

/-- Extract an internal matching on `(k_u, n_u, adj)` using principal width `t_u` and `tape`.
Returns `extractMatchingBits (k_u ++ n_u) t_u adj tape (internalMaskBits k_u n_u)`. -/
def extractInternalPairingBits (k_u n_u t_u adj tape : List Bool) : List Bool :=
  extractMatchingBits (k_u ++ n_u) t_u adj tape (internalMaskBits k_u n_u)

@[bitpoly] theorem extractInternalPairingBits_bitPoly {m : ℕ}
    {fk fn ft fadj ftape : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (hadj : BitPoly fadj) (htape : BitPoly ftape) :
    BitPoly (fun v => extractInternalPairingBits (fk v) (fn v) (ft v) (fadj v) (ftape v)) := by bitpoly

/-! ## 2. Weighted Tutte dual determinant (`weightedTutteDualDetBits`) -/

/-- Shift a binary word left by `shift_u.length` bits (multiply by `2 ^ shift_u.length`). -/
def binShiftLeft (shift_u mag : List Bool) : List Bool :=
  List.replicate shift_u.length false ++ mag

@[bitpoly] theorem binShiftLeft_bitPoly {m : ℕ} {fs fmag : (Fin m → List Bool) → List Bool}
    (hs : BitPoly fs) (hmag : BitPoly fmag) :
    BitPoly (fun v => binShiftLeft (fs v) (fmag v)) := by bitpoly

/-- Evaluate the `(i, j)`-th entry of the weighted dual Tutte matrix on a submatrix of order `d_u`
whose row/column vertex indices are given by `rowIdxMap` and `colIdxMap` (each `d_u` rows of
`v_u`-padded unary indices), with edge weights `wMat` (`v*v` blocks of `wWidth`-padded unary weights),
block shift `j_u`, multiplier tape `yTape` (width `c_u`), and optional log-derivative direction
`(hasDir, dirA_u, dirB_u)`. -/
def weightedTutteEntry (v_u c_u j_u wWidth_u W_u adj yTape wMat hasDir dirA_u dirB_u u_u wv_u : List Bool) : List Bool :=
  let hasEdge := nthBit adj (List.replicate (u_u.length * v_u.length) true ++ wv_u)
  let lo := unaryMin u_u wv_u
  let hi := unaryMax u_u wv_u
  let eIdx := List.replicate (lo.length * v_u.length) true ++ hi
  let wt_u := countTrue (sliceAt wWidth_u wMat eIdx)
  let shift_u := List.replicate (j_u.length * wt_u.length) true
  let mag := binShiftLeft shift_u (drawEdgeWord v_u c_u yTape u_u wv_u)
  let isDir := boolAnd hasDir (boolAnd (unaryEq lo dirA_u) (unaryEq hi dirB_u))
  let reWord := iteBits (unaryLt u_u wv_u) (false :: mag) (true :: mag)
  let duWord := iteBits isDir reWord []
  iteBits hasEdge (padDual W_u reWord duWord) (padDualZero W_u)

@[bitpoly] theorem weightedTutteEntry_bitPoly {m : ℕ}
    {fv fc fj fww fW fadj fy fwMat fhd fda fdb fu fwv : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hc : BitPoly fc) (hj : BitPoly fj) (hww : BitPoly fww) (hW : BitPoly fW)
    (hadj : BitPoly fadj) (hy : BitPoly fy) (hwMat : BitPoly fwMat)
    (hhd : BitPoly fhd) (hda : BitPoly fda) (hdb : BitPoly fdb) (hu : BitPoly fu) (hwv : BitPoly fwv) :
    BitPoly (fun v => weightedTutteEntry (fv v) (fc v) (fj v) (fww v) (fW v) (fadj v) (fy v)
      (fwMat v) (fhd v) (fda v) (fdb v) (fu v) (fwv v)) := by bitpoly

/-- Evaluate the dual Bird determinant on a `d_u × d_u` submatrix specified by `rowMap` and `colMap`. -/
def weightedTutteDualDetBits (v_u d_u c_u j_u wWidth_u W_u adj yTape wMat hasDir dirA_u dirB_u rowMap colMap : List Bool) : List Bool :=
  let M := concatRows (fun i_u =>
    let u_u := countTrue (sliceAt v_u rowMap i_u)
    concatRows (fun col_u =>
      let wv_u := countTrue (sliceAt v_u colMap col_u)
      weightedTutteEntry v_u c_u j_u wWidth_u W_u adj yTape wMat hasDir dirA_u dirB_u u_u wv_u) d_u) d_u
  birdDetBits d_u W_u M

@[bitpoly] theorem weightedTutteDualDetBits_bitPoly {m : ℕ}
    {fv fd fc fj fww fW fadj fy fwMat fhd fda fdb frm fcm : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hd : BitPoly fd) (hc : BitPoly fc) (hj : BitPoly fj) (hww : BitPoly fww) (hW : BitPoly fW)
    (hadj : BitPoly fadj) (hy : BitPoly fy) (hwMat : BitPoly fwMat)
    (hhd : BitPoly fhd) (hda : BitPoly fda) (hdb : BitPoly fdb) (hrm : BitPoly frm) (hcm : BitPoly fcm) :
    BitPoly (fun v => weightedTutteDualDetBits (fv v) (fd v) (fc v) (fj v) (fww v) (fW v) (fadj v) (fy v)
      (fwMat v) (fhd v) (fda v) (fdb v) (frm v) (fcm v)) := by bitpoly

/-! ## 3. Cleared numerator determinant & certificate rank profile search -/

/-- Build the `n_u`-element internal vertex map `[k, k+1, ..., k+n-1]` padded to `v_u`. -/
def internalIdxMap (k_u n_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  concatRows (fun i_u => padFalse v_u (k_u ++ List.replicate i_u.length true)) n_u

@[bitpoly] theorem internalIdxMap_bitPoly {m : ℕ} {fk fn : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) :
    BitPoly (fun v => internalIdxMap (fk v) (fn v)) := by bitpoly

/-- Cleared Jacobian numerator determinant `det [D * L_e H_{ij} - H_{ij} * L_e D]` for an `r_u`-order
profile encoded as `(rowPairs, colEdges)` where:
- `rowPairs` has `r_u` blocks of `packPair`? For fixed-width indexing, we store `rowA`, `rowB`, `colA`, `colB`
  as 4 flat `v_u`-padded tables of `r_u` unary indices. -/
def clearedNumeratorDetBits (k_u n_u r_u c_u j_u wWidth_u W_inner W_outer adj yTape wMat rowA rowB colA colB : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let intMap := internalIdxMap k_u n_u
  let h1_u := true :: n_u
  let M := concatRows (fun a_u =>
    let ti_u := countTrue (sliceAt v_u rowA a_u)
    let tj_u := countTrue (sliceAt v_u rowB a_u)
    let rMap := intMap ++ padFalse v_u ti_u
    let cMap := intMap ++ padFalse v_u tj_u
    concatRows (fun b_u =>
      let ea_u := countTrue (sliceAt v_u colA b_u)
      let eb_u := countTrue (sliceAt v_u colB b_u)
      let dDual := weightedTutteDualDetBits v_u n_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u intMap intMap
      let hDual := weightedTutteDualDetBits v_u h1_u c_u j_u wWidth_u W_inner adj yTape wMat [true] ea_u eb_u rMap cMap
      let d0 := dDual.take (W_inner.length + 1)
      let d1 := dDual.drop (W_inner.length + 1)
      let h0 := hDual.take (W_inner.length + 1)
      let h1 := hDual.drop (W_inner.length + 1)
      let entry := signedAddBits (signedMulBits d0 h1) (signedNegBits (signedMulBits h0 d1))
      padDual W_outer entry []) r_u) r_u
  birdDetBits r_u W_outer M

@[bitpoly] theorem clearedNumeratorDetBits_bitPoly {m : ℕ}
    {fk fn fr fc fj fww fWi fWo fadj fy fwMat frA frB fcA fcB : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hr : BitPoly fr) (hc : BitPoly fc) (hj : BitPoly fj)
    (hww : BitPoly fww) (hWi : BitPoly fWi) (hWo : BitPoly fWo) (hadj : BitPoly fadj) (hy : BitPoly fy)
    (hwMat : BitPoly fwMat) (hrA : BitPoly frA) (hrB : BitPoly frB) (hcA : BitPoly fcA) (hcB : BitPoly fcB) :
    BitPoly (fun v => clearedNumeratorDetBits (fk v) (fn v) (fr v) (fc v) (fj v) (fww v) (fWi v) (fWo v)
      (fadj v) (fy v) (fwMat v) (frA v) (frB v) (fcA v) (fcB v)) := by bitpoly

/-! ## 4. Certificate weight query (`queryCertWeightBits`) -/

/-- Query `μ_P(w) + (k - 1 - 2r) * μ_D(w)` in `BitPoly`.
Returns `packPair [true] val_u` if both determinants are nonzero and the corrected value is `≥ 0`,
or `packPair [] []` on failure. -/
def queryCertWeightBits (k_u n_u r_u c_u wWidth_u adj yTape wMat rowA rowB colA colB : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let jP_u := evalBlockWidthNumUnary n_u r_u c_u
  let jD_u := evalBlockWidthDenUnary n_u c_u
  let bP_u := c_u ++ List.replicate (jP_u.length * wWidth_u.length) true
  let bD_u := c_u ++ List.replicate (jD_u.length * wWidth_u.length) true
  let W_inP := birdWidthUnary (true :: n_u) bP_u
  let W_outP := birdWidthUnary r_u (W_inP ++ W_inP ++ [true, true])
  let W_D := birdWidthUnary n_u bD_u
  let numDual := clearedNumeratorDetBits k_u n_u r_u c_u jP_u wWidth_u W_inP W_outP adj yTape wMat rowA rowB colA colB
  let numRe := numDual.take (W_outP.length + 1)
  let intMap := internalIdxMap k_u n_u
  let denDual := weightedTutteDualDetBits v_u n_u c_u jD_u wWidth_u W_D adj yTape wMat [] [] [] intMap intMap
  let denRe := denDual.take (W_D.length + 1)
  let numOk := boolNot (signedIsZeroBits numRe)
  let denOk := boolNot (signedIsZeroBits denRe)
  let p_u := unaryDiv (leadingFalses numRe.tail) jP_u
  let d_u := unaryDiv (leadingFalses denRe.tail) jD_u
  let s0_u := k_u.tail
  let r2_u := r_u ++ r_u
  let posTerm := p_u ++ List.replicate (s0_u.length * d_u.length) true
  let negTerm := List.replicate (r2_u.length * d_u.length) true
  let corrOk := unaryLe negTerm posTerm
  let corrVal := posTerm.drop negTerm.length
  iteBits (boolAnd numOk (boolAnd denOk corrOk)) (packPair [true] corrVal) (packPair [] [])

@[bitpoly] theorem queryCertWeightBits_bitPoly {m : ℕ}
    {fk fn fr fc fww fadj fy fwMat frA frB fcA fcB : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hr : BitPoly fr) (hc : BitPoly fc) (hww : BitPoly fww)
    (hadj : BitPoly fadj) (hy : BitPoly fy) (hwMat : BitPoly fwMat)
    (hrA : BitPoly frA) (hrB : BitPoly frB) (hcA : BitPoly fcA) (hcB : BitPoly fcB) :
    BitPoly (fun v => queryCertWeightBits (fk v) (fn v) (fr v) (fc v) (fww v)
      (fadj v) (fy v) (fwMat v) (frA v) (frB v) (fcA v) (fcB v)) := by bitpoly

end BitPolyRankAndRecovery
end MMN.RandomizedQuartic
