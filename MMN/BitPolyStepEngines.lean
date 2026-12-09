/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyStepCore
import MMN.BitPolyTactic

/-! # Bitstring reduction step

The reduction step extracts a matching, searches for tight cuts, and
contracts a cut or reduces an unmarked pair. Each operation belongs to
`BitPoly`.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyStepEngines

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyCutSolver BitPolyRankAndRecovery BitPolyStepCore

/-! ## Shared helpers -/

/-- Read the `i`-th unary index from a table of `w`-padded unary blocks. -/
def readPaddedIdx (w_u table idx_u : List Bool) : List Bool :=
  countTrue (sliceAt w_u table idx_u)

@[bitpoly] theorem readPaddedIdx_bitPoly {m : ℕ} {fw ft fi : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (ht : BitPoly ft) (hi : BitPoly fi) :
    BitPoly (fun v => readPaddedIdx (fw v) (ft v) (fi v)) := by bitpoly

/-- Set bit `setPos` of a length-`len_u` bitmask `mask` to `true`. -/
def maskWithBit (len_u mask setPos : List Bool) : List Bool :=
  buildRow (fun u =>
    match boolOr (nthBit mask u) (unaryEq u setPos) with | true :: _ => true | _ => false) len_u

@[bitpoly] theorem maskWithBit_bitPoly {m : ℕ} {fl fm fp : (Fin m → List Bool) → List Bool}
    (hl : BitPoly fl) (hm : BitPoly fm) (hp : BitPoly fp) :
    BitPoly (fun v => maskWithBit (fl v) (fm v) (fp v)) := by bitpoly

/-! ## 1. Internal pairing data extraction (`extractPairingDataBits`) -/

/-- Given partner matrix `pmat` on `v = k + n` vertices, find internal partner `g(i) < n`
of internal vertex `i < n` (returns `i` if no internal partner exists, matching `internalPartnerOf`). -/
def internalPartnerBits (k_u n_u pmat i_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let rowOff := List.replicate ((k_u.length + i_u.length) * v_u.length) true
  let found := firstIdxAux (fun j_u => nthBit pmat (rowOff ++ k_u ++ j_u)) n_u
  iteBits (unpackFst found) (unpackSnd found) i_u

@[bitpoly] theorem internalPartnerBits_bitPoly {m : ℕ}
    {fk fn fp fi : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hi : BitPoly fi) :
    BitPoly (fun v => internalPartnerBits (fk v) (fn v) (fp v) (fi v)) := by bitpoly

/-- Extract internal pairing matching `extractInternalPairing G x`.
Returns `packPair ok (packPair p_u (packPair pairF pairT))` where `pairF` and `pairT`
are `p` blocks of `n`-padded unary internal indices (`pairF[j] < pairT[j]`). -/
def extractPairingDataBits (k_u n_u t_u adj xTape : List Bool) : List Bool :=
  let res := extractInternalPairingBits k_u n_u t_u adj xTape
  let okM := unpackFst res
  let pmat := unpackSnd (unpackSnd res)
  let invOk := boolNot (unpackFst (firstIdxAux (fun i_u =>
    let gi := internalPartnerBits k_u n_u pmat i_u
    let ggi := internalPartnerBits k_u n_u pmat gi
    boolOr (boolNot (unaryEq ggi i_u)) (unaryEq i_u gi)) n_u))
  let ok := boolAnd okM invOk
  let repMask := buildRow (fun i_u =>
    match unaryLt i_u (internalPartnerBits k_u n_u pmat i_u) with | true :: _ => true | _ => false) n_u
  let p_u := countTrue repMask
  let pairF := concatRows (fun j_u => padFalse n_u (maskNthActive n_u repMask j_u)) p_u
  let pairT := concatRows (fun j_u => padFalse n_u (internalPartnerBits k_u n_u pmat (maskNthActive n_u repMask j_u))) p_u
  packPair ok (packPair p_u (packPair pairF pairT))

@[bitpoly] theorem extractPairingDataBits_bitPoly {m : ℕ}
    {fk fn ft fadj fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (hadj : BitPoly fadj) (hx : BitPoly fx) :
    BitPoly (fun v => extractPairingDataBits (fk v) (fn v) (ft v) (fadj v) (fx v)) := by bitpoly

/-! ## 2. Quotient capacity matrix and tight cut scan (`findTightCutBits`) -/

/-- Read `exponentEdgeWeights f u v` as a unary bitstring from `expMat` (block width `s + 1`). -/
def expWeightUnary (v_u s1_u expMat a_u b_u : List Bool) : List Bool :=
  let lo := unaryMin a_u b_u
  let hi := unaryMax a_u b_u
  let idx := List.replicate (lo.length * v_u.length) true ++ hi
  countTrue (sliceAt s1_u expMat idx)

@[bitpoly] theorem expWeightUnary_bitPoly {m : ℕ}
    {fv fs1 fexp fa fb : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hs1 : BitPoly fs1) (hexp : BitPoly fexp) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => expWeightUnary (fv v) (fs1 v) (fexp v) (fa v) (fb v)) := by bitpoly

/-- Map a `CutSearch.Vertex k p` index `idx < k + 2*p` to its `MMN.Vertex k n` index `< k + n`:
`0..k-1 ↦ idx`; `k + 2*j ↦ k + pairF[j]`; `k + 2*j + 1 ↦ k + pairT[j]`. -/
def pairedVertexToOrig (k_u n_u pairF pairT idx_u : List Bool) : List Bool :=
  iteBits (unaryLt idx_u k_u) idx_u
    (let off := idx_u.drop k_u.length
     let j_u := unaryDiv off [true, true]
     let twoJ := j_u ++ j_u
     let isTrue := unaryLt twoJ off
     k_u ++ iteBits isTrue (readPaddedIdx n_u pairT j_u) (readPaddedIdx n_u pairF j_u))

@[bitpoly] theorem pairedVertexToOrig_bitPoly {m : ℕ}
    {fk fn fpf fpt fidx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hidx : BitPoly fidx) :
    BitPoly (fun v => pairedVertexToOrig (fk v) (fn v) (fpf v) (fpt v) (fidx v)) := by bitpoly

/-- Map a `CutSearch.Vertex k p` index `idx < k + 2*p` to its quotient node index `< p + 2`
under query `(qCross, qOrient, qInside)` where `0 = source`, `1 = sink`, `2 + j = .inr j`. -/
def quotientLabelIdx (k_u qCross qOrient qInside idx_u : List Bool) : List Bool :=
  iteBits (unaryLt idx_u k_u) [true]
    (let off := idx_u.drop k_u.length
     let j_u := unaryDiv off [true, true]
     let twoJ := j_u ++ j_u
     let isTrue := unaryLt twoJ off
     iteBits (unaryEq j_u qCross)
       (iteBits (boolOr (boolAnd isTrue qOrient) (boolAnd (boolNot isTrue) (boolNot qOrient))) [] [true])
       (iteBits (unaryEq j_u qInside) [] (true :: true :: j_u)))

@[bitpoly] theorem quotientLabelIdx_bitPoly {m : ℕ}
    {fk fcr fori fins fidx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hcr : BitPoly fcr) (hori : BitPoly fori) (hins : BitPoly fins) (hidx : BitPoly fidx) :
    BitPoly (fun v => quotientLabelIdx (fk v) (fcr v) (fori v) (fins v) (fidx v)) := by bitpoly

/-- Compute one entry `(x_u, y_u)` of `quotientCapacity q (pairedCapacity pair w)` as a
`w_u`-padded signed integer (always nonnegative). -/
def quotientCapEntryBits (k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside x_u y_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let pv_u := k_u ++ p_u ++ p_u
  signedSumLoop w_u (fun u_u =>
    let lu := quotientLabelIdx k_u qCross qOrient qInside u_u
    iteBits (unaryEq lu x_u)
      (let ou := pairedVertexToOrig k_u n_u pairF pairT u_u
       let jU := unaryDiv (u_u.drop k_u.length) [true, true]
       signedSumLoop w_u (fun wv_u =>
         let lw := quotientLabelIdx k_u qCross qOrient qInside wv_u
         iteBits (unaryEq lw y_u)
           (let ew := expWeightUnary v_u s1_u expMat ou (pairedVertexToOrig k_u n_u pairF pairT wv_u)
            let jW := unaryDiv (wv_u.drop k_u.length) [true, true]
            let isMatch := boolAnd (boolNot (unaryLt u_u k_u))
              (boolAnd (boolNot (unaryLt wv_u k_u))
                (boolAnd (unaryEq jU jW) (boolNot (unaryEq u_u wv_u))))
            padSignedOfUnary w_u (iteBits isMatch (true :: ew) ew))
           (padSignedZero w_u)) pv_u)
      (padSignedZero w_u)) pv_u

@[bitpoly] theorem quotientCapEntryBits_bitPoly {m : ℕ}
    {fk fn fp fs1 fw fpf fpt fexp fcr fori fins fx fy : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hs1 : BitPoly fs1) (hw : BitPoly fw)
    (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hexp : BitPoly fexp)
    (hcr : BitPoly fcr) (hori : BitPoly fori) (hins : BitPoly fins) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => quotientCapEntryBits (fk v) (fn v) (fp v) (fs1 v) (fw v)
      (fpf v) (fpt v) (fexp v) (fcr v) (fori v) (fins v) (fx v) (fy v)) := by bitpoly

/-- Build the `(p + 2) × (p + 2)` signed capacity matrix for query `(qCross, qOrient, qInside)`. -/
def buildQuotientCapMatBits (k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside : List Bool) : List Bool :=
  let d_u := true :: true :: p_u
  concatRows (fun x_u =>
    concatRows (fun y_u =>
      quotientCapEntryBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside x_u y_u) d_u) d_u

@[bitpoly] theorem buildQuotientCapMatBits_bitPoly {m : ℕ}
    {fk fn fp fs1 fw fpf fpt fexp fcr fori fins : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hs1 : BitPoly fs1) (hw : BitPoly fw)
    (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hexp : BitPoly fexp)
    (hcr : BitPoly fcr) (hori : BitPoly fori) (hins : BitPoly fins) :
    BitPoly (fun v => buildQuotientCapMatBits (fk v) (fn v) (fp v) (fs1 v) (fw v)
      (fpf v) (fpt v) (fexp v) (fcr v) (fori v) (fins v)) := by bitpoly

/-- Cut weight of `reach` in a `(d × d)` signed capacity matrix `capMat` (as a `w_u`-padded signed int). -/
def cutWeightBits (d_u w_u capMat reach : List Bool) : List Bool :=
  signedSumLoop w_u (fun x_u =>
    iteBits (nthBit reach x_u)
      (signedSumLoop w_u (fun y_u =>
        iteBits (boolNot (nthBit reach y_u)) (sMatGet d_u w_u capMat x_u y_u) (padSignedZero w_u)) d_u)
      (padSignedZero w_u)) d_u

@[bitpoly] theorem cutWeightBits_bitPoly {m : ℕ}
    {fd fw fcap fr : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (hcap : BitPoly fcap) (hr : BitPoly fr) :
    BitPoly (fun v => cutWeightBits (fd v) (fw v) (fcap v) (fr v)) := by bitpoly

/-- Evaluate a single tight-cut query `(qCross, qOrient, qInside)`.
Returns `packPair status (packPair reach qPack)` where:
- `status = []` means solver failed or `cutW < threshold` (abort with `none`)
- `status = [true]` means `cutW = threshold` (found tight cut)
- `status = [true, true]` means `cutW > threshold` (continue scanning). -/
def evalTightCutQueryBits (k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat qCross qOrient qInside : List Bool) : List Bool :=
  let d_u := true :: true :: p_u
  let capMat := buildQuotientCapMatBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside
  let sol := solveCutBits d_u w_u capMat [] [true] fuel_u
  let ok := unpackFst sol
  let reach := unpackSnd sol
  let cw := cutWeightBits d_u w_u capMat reach
  let st := iteBits (boolNot ok) []
    (iteBits (signedLtBits cw thresh_s) []
      (iteBits (signedEqBits cw thresh_s) [true] [true, true]))
  packPair st reach

@[bitpoly] theorem evalTightCutQueryBits_bitPoly {m : ℕ}
    {fk fn fp fs1 fw ffl fth fpf fpt fexp fcr fori fins : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hs1 : BitPoly fs1) (hw : BitPoly fw)
    (hfl : BitPoly ffl) (hth : BitPoly fth) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hexp : BitPoly fexp)
    (hcr : BitPoly fcr) (hori : BitPoly fori) (hins : BitPoly fins) :
    BitPoly (fun v => evalTightCutQueryBits (fk v) (fn v) (fp v) (fs1 v) (fw v) (ffl v) (fth v)
      (fpf v) (fpt v) (fexp v) (fcr v) (fori v) (fins v)) := by bitpoly

/-- Scan all queries `(i, b, j)` in exact `CutSearch.queries p` order.
Returns `packPair ok (packPair found (packPair qCross (packPair qOrient (packPair qInside reach))))`
where `ok = []` means `none`, `ok = [true], found = []` means `some none`,
`ok = [true], found = [true]` means `some (some (q, liftSide q reach))`. -/
def findTightCutBits (k_u n_u p_u s1_u pairF pairT expMat : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let pv_u := k_u ++ p_u ++ p_u
  let maxCap_u := List.replicate (pv_u.length * pv_u.length * s1_u.length + 4) true
  let w_u := true :: true :: boxWidthUnary maxCap_u
  let fuel_u := true :: maxCap_u
  let thresh_u := true :: (k_u.tail ++ k_u.tail)
  let thresh_s := padSignedOfUnary w_u thresh_u
  -- Total query slots: 2 * p * p (skipping j = i)
  let qSlots := List.replicate (2 * p_u.length * p_u.length) true
  let stopIdx := firstIdxAux (fun qIdx =>
    let qDivP := unaryDiv qIdx p_u
    let j_u := qIdx.drop (qDivP.length * p_u.length)
    let i_u := unaryDiv qDivP [true, true]
    let orient := unaryLt (i_u ++ i_u) qDivP
    iteBits (unaryEq j_u i_u) []
      (let ev := evalTightCutQueryBits k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat i_u orient j_u
       boolNot (unaryEq (unpackFst ev) [true, true]))) qSlots
  iteBits (unpackFst stopIdx)
    (let qIdx := unpackSnd stopIdx
     let qDivP := unaryDiv qIdx p_u
     let j_u := qIdx.drop (qDivP.length * p_u.length)
     let i_u := unaryDiv qDivP [true, true]
     let orient := unaryLt (i_u ++ i_u) qDivP
     let ev := evalTightCutQueryBits k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat i_u orient j_u
     iteBits (unaryEq (unpackFst ev) [true])
       (packPair [true] (packPair [true] (packPair i_u (packPair orient (packPair j_u (unpackSnd ev))))))
       (packPair [] (packPair [] (packPair [] (packPair [] (packPair [] []))))))
    (packPair [true] (packPair [] (packPair [] (packPair [] (packPair [] [])))))

@[bitpoly] theorem findTightCutBits_bitPoly {m : ℕ}
    {fk fn fp fs1 fpf fpt fexp : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hs1 : BitPoly fs1)
    (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hexp : BitPoly fexp) :
    BitPoly (fun v => findTightCutBits (fk v) (fn v) (fp v) (fs1 v) (fpf v) (fpt v) (fexp v)) := by
  have hpv := BitPoly.append (BitPoly.append hk hp) hp
  have hmaxCap : BitPoly (fun v => List.replicate ((fk v ++ fp v ++ fp v).length * (fk v ++ fp v ++ fp v).length * (fs1 v).length + 4) true) :=
    (BitPoly.append (BitPoly.unaryMul (BitPoly.unaryMul hpv hpv) hs1) (BitPoly.const (List.replicate 4 true))).of_eq fun _ => by
      simp only [List.length_replicate, List.length_append, List.length_cons, ← List.replicate_add]
  have hw := BitPoly.cons true (BitPoly.cons true (boxWidthUnary_bitPoly hmaxCap))
  have hfuel := BitPoly.cons true hmaxCap
  have hthreshU := BitPoly.cons true (BitPoly.append (BitPoly.tail hk) (BitPoly.tail hk))
  have hthreshS := padSignedOfUnary_bitPoly hw hthreshU
  have hqSlots : BitPoly (fun v => List.replicate (2 * (fp v).length * (fp v).length) true) :=
    (BitPoly.unaryMul (BitPoly.append hp hp) hp).of_eq fun _ => by
      simp only [List.length_replicate, List.length_append, List.length_cons, ← List.replicate_add]; congr 1; ring
  have l1 : ∀ {p : ℕ} {f : (Fin p → List Bool) → List Bool}, BitPoly f →
      BitPoly (fun u : Fin (p + 1) → List Bool => f (Fin.tail u)) := fun hf =>
    BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)
  have hqDiv1 := unaryDiv_bitPoly (BitPoly.proj (m := m + 1) 0) (l1 hp)
  have hj1 := BitPoly.drop (BitPoly.unaryMul hqDiv1 (l1 hp)) (BitPoly.proj 0)
  have hi1 := unaryDiv_bitPoly hqDiv1 (BitPoly.const [true, true])
  have hori1 := BitPoly.unaryLt (BitPoly.append hi1 hi1) hqDiv1
  have hev1 := evalTightCutQueryBits_bitPoly (l1 hk) (l1 hn) (l1 hp) (l1 hs1) (l1 hw) (l1 hfuel)
    (l1 hthreshS) (l1 hpf) (l1 hpt) (l1 hexp) hi1 hori1 hj1
  have hstop := firstIdxAux_bitPoly
    (iteBits_bitPoly (BitPoly.unaryEq hj1 hi1) (BitPoly.nil (m := m + 1))
      (BitPoly.boolNot (BitPoly.unaryEq (BitPoly.unpackFst hev1) (BitPoly.const [true, true])))) hqSlots
  have hqIdx := BitPoly.unpackSnd hstop
  have hqDiv := unaryDiv_bitPoly hqIdx hp
  have hj := BitPoly.drop (BitPoly.unaryMul hqDiv hp) hqIdx
  have hi := unaryDiv_bitPoly hqDiv (BitPoly.const [true, true])
  have hori := BitPoly.unaryLt (BitPoly.append hi hi) hqDiv
  have hev := evalTightCutQueryBits_bitPoly hk hn hp hs1 hw hfuel hthreshS hpf hpt hexp hi hori hj
  refine (iteBits_bitPoly (BitPoly.unpackFst hstop)
    (iteBits_bitPoly (BitPoly.unaryEq (BitPoly.unpackFst hev) (BitPoly.const [true]))
      (BitPoly.packPair (BitPoly.const [true]) (BitPoly.packPair (BitPoly.const [true])
        (BitPoly.packPair hi (BitPoly.packPair hori (BitPoly.packPair hj (BitPoly.unpackSnd hev))))))
      (BitPoly.const (packPair [] (packPair [] (packPair [] (packPair [] (packPair [] [])))))))
    (BitPoly.const (packPair [true] (packPair [] (packPair [] (packPair [] (packPair [] []))))))).of_eq fun v => ?_
  simp only [findTightCutBits, Fin.cons_zero, Fin.tail_cons, List.length_replicate, List.length_append, List.length_cons]

/-! ## 3. Tight cut contraction (`contractReturnedCutBits`) -/

/-- Materialize `contractReturnedCut G pair q B x` into `packPair n'_u adj'`. -/
def contractReturnedCutBits (k_u n_u t_u adj xTape p_u pairF pairT qCross qOrient qInside reach : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let pv_u := k_u ++ p_u ++ p_u
  -- maskD[u] = true iff u ∈ graphCutVertices pair (liftSide q reach)
  let maskD := buildRow (fun u_u =>
    let foundPv := firstIdxAux (fun pvIdx => unaryEq (pairedVertexToOrig k_u n_u pairF pairT pvIdx) u_u) pv_u
    let lbl := quotientLabelIdx k_u qCross qOrient qInside (unpackSnd foundPv)
    match boolAnd (unpackFst foundPv) (nthBit reach lbl) with | true :: _ => true | _ => false) v_u
  let root_u := k_u ++ iteBits qOrient (readPaddedIdx n_u pairT qCross) (readPaddedIdx n_u pairF qCross)
  -- nbrMask[y] = true iff y ∉ D ∧ principalDecisionBits(insert y D)
  let nbrMask := buildRow (fun y_u =>
    match boolAnd (boolNot (nthBit maskD y_u))
      (principalDecisionBits v_u t_u adj xTape (maskWithBit v_u maskD y_u)) with
    | true :: _ => true | _ => false) v_u
  -- keepMask[i] = true iff (k + i ∉ D) ∨ (k + i = root)
  let keepMask := buildRow (fun i_u =>
    let ki := k_u ++ i_u
    match boolOr (boolNot (nthBit maskD ki)) (unaryEq ki root_u) with | true :: _ => true | _ => false) n_u
  let n'_u := countTrue keepMask
  let v'_u := k_u ++ n'_u
  let keepToOrig := fun z_u =>
    iteBits (unaryLt z_u k_u) z_u (k_u ++ maskNthActive n_u keepMask (z_u.drop k_u.length))
  let adj' := concatRows (fun x_u =>
    buildRow (fun y_u =>
      let ox := keepToOrig x_u
      let oy := keepToOrig y_u
      let bit := iteBits (unaryEq ox oy) []
        (iteBits (unaryEq ox root_u) (nthBit nbrMask oy)
          (iteBits (unaryEq oy root_u) (nthBit nbrMask ox)
            (nthBit adj (List.replicate (ox.length * v_u.length) true ++ oy))))
      match bit with | true :: _ => true | _ => false) v'_u) v'_u
  packPair n'_u adj'

@[bitpoly] theorem contractReturnedCutBits_bitPoly {m : ℕ}
    {fk fn ft fadj fx fp fpf fpt fcr fori fins freach : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (hadj : BitPoly fadj) (hx : BitPoly fx)
    (hp : BitPoly fp) (hpf : BitPoly fpf) (hpt : BitPoly fpt)
    (hcr : BitPoly fcr) (hori : BitPoly fori) (hins : BitPoly fins) (hreach : BitPoly freach) :
    BitPoly (fun v => contractReturnedCutBits (fk v) (fn v) (ft v) (fadj v) (fx v)
      (fp v) (fpf v) (fpt v) (fcr v) (fori v) (fins v) (freach v)) := by bitpoly

/-! ## 4. Clone graph columns, layered marking, and pair reduction (`cloneMarkAndReduceBits`) -/

/-- Adjacency bit of `pairedCloneGraph G pair` on vertex indices `a_u, b_u < (k + n) + 2*p`. -/
def cloneAdjBit (k_u n_u adj pairF pairT a_u b_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let aOld := unaryLt a_u v_u
  let bOld := unaryLt b_u v_u
  iteBits (boolAnd aOld bOld)
    (nthBit adj (List.replicate (a_u.length * v_u.length) true ++ b_u))
    (iteBits (boolAnd aOld (boolNot bOld))
      (let off := b_u.drop v_u.length
       let j_u := unaryDiv off [true, true]
       let isT := unaryLt (j_u ++ j_u) off
       let pf := k_u ++ readPaddedIdx n_u pairF j_u
       let pt := k_u ++ readPaddedIdx n_u pairT j_u
       let target := iteBits isT pt pf
       boolAnd (boolAnd (boolNot (unaryEq a_u pf)) (boolNot (unaryEq a_u pt)))
         (nthBit adj (List.replicate (a_u.length * v_u.length) true ++ target)))
      (iteBits (boolAnd (boolNot aOld) bOld)
        (let off := a_u.drop v_u.length
         let j_u := unaryDiv off [true, true]
         let isT := unaryLt (j_u ++ j_u) off
         let pf := k_u ++ readPaddedIdx n_u pairF j_u
         let pt := k_u ++ readPaddedIdx n_u pairT j_u
         let target := iteBits isT pt pf
         boolAnd (boolAnd (boolNot (unaryEq b_u pf)) (boolNot (unaryEq b_u pt)))
           (nthBit adj (List.replicate (b_u.length * v_u.length) true ++ target)))
        (let offA := a_u.drop v_u.length; let jA := unaryDiv offA [true, true]; let tA := unaryLt (jA ++ jA) offA
         let offB := b_u.drop v_u.length; let jB := unaryDiv offB [true, true]; let tB := unaryLt (jB ++ jB) offB
         boolAnd (unaryEq jA jB) (boolNot (unaryEq tA tB)))))

@[bitpoly] theorem cloneAdjBit_bitPoly {m : ℕ}
    {fk fn fadj fpf fpt fa fb : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt)
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => cloneAdjBit (fk v) (fn v) (fadj v) (fpf v) (fpt v) (fa v) (fb v)) := by bitpoly

/-- Evaluated Tutte entry of `pairedCloneGraph G pair` at clone tape `zTape` (padded to `w_u`). -/
def cloneTutteEntryBits (k_u n_u p_u d_u w_u adj pairF pairT zTape a_u b_u : List Bool) : List Bool :=
  let cv_u := k_u ++ n_u ++ p_u ++ p_u
  iteBits (cloneAdjBit k_u n_u adj pairF pairT a_u b_u)
    (let mag := drawEdgeWord cv_u d_u zTape a_u b_u
     padSigned w_u (iteBits (unaryLt a_u b_u) (false :: mag) (true :: mag)))
    (padSignedZero w_u)

@[bitpoly] theorem cloneTutteEntryBits_bitPoly {m : ℕ}
    {fk fn fp fd fw fadj fpf fpt fz fa fb : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hd : BitPoly fd) (hw : BitPoly fw)
    (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hz : BitPoly fz) (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => cloneTutteEntryBits (fk v) (fn v) (fp v) (fd v) (fw v)
      (fadj v) (fpf v) (fpt v) (fz v) (fa v) (fb v)) := by
  have hcv := BitPoly.append (BitPoly.append (BitPoly.append hk hn) hp) hp
  have hmag := drawEdgeWord_bitPoly hcv hd hz ha hb
  exact iteBits_bitPoly (cloneAdjBit_bitPoly hk hn hadj hpf hpt ha hb)
    (padSigned_bitPoly hw (iteBits_bitPoly (BitPoly.unaryLt ha hb) (BitPoly.cons false hmag) (BitPoly.cons true hmag)))
    (padSigned_bitPoly hw (BitPoly.nil (m := m)))

/-- Bordered determinant `B(optI, optJ)` of size `(n + 1) × (n + 1)` in `clearedResponseColumns`,
where `optI, optJ` are vertex indices in `CloneVertex k n p` (`0..k-1` for terminals,
`k + n + 2*j + b` for clone copies). -/
def cloneBorderDetBits (k_u n_u p_u d_u w_in w_out adj pairF pairT zTape optI optJ : List Bool) : List Bool :=
  let n1_u := true :: n_u
  let mat := concatRows (fun a_u =>
    concatRows (fun b_u =>
      let aLt := unaryLt a_u n_u
      let bLt := unaryLt b_u n_u
      let entry := iteBits (boolAnd aLt bLt)
        (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u))
        (iteBits (boolAnd aLt (boolNot bLt))
          (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) optJ)
          (iteBits (boolAnd (boolNot aLt) bLt)
            (padSigned w_in (signedNegBits (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ b_u) optI)))
            (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape optI optJ)))
      padDual w_out entry []) n1_u) n1_u
  (birdDetBits n1_u w_out mat).take (w_out.length + 1)

@[bitpoly] theorem cloneBorderDetBits_bitPoly {m : ℕ}
    {fk fn fp fd fwi fwo fadj fpf fpt fz foi foj : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hd : BitPoly fd)
    (hwi : BitPoly fwi) (hwo : BitPoly fwo)
    (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hz : BitPoly fz)
    (hoi : BitPoly foi) (hoj : BitPoly foj) :
    BitPoly (fun v => cloneBorderDetBits (fk v) (fn v) (fp v) (fd v) (fwi v) (fwo v)
      (fadj v) (fpf v) (fpt v) (fz v) (foi v) (foj v)) := by bitpoly

/-- Evaluate the integer clone column entry `col(j_u, (t1_u, t2_u))` as a `wCol`-padded signed int. -/
def cloneColEntryBits (k_u n_u p_u d_u w_in w_B w_col detZero adj pairF pairT zTape j_u t1_u t2_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let cF := v_u ++ j_u ++ j_u
  let cT := true :: cF
  iteBits detZero (padSignedZero w_col)
    (let b1F := cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape t1_u cF
     let b2T := cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape t2_u cT
     let b1T := cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape t1_u cT
     let b2F := cloneBorderDetBits k_u n_u p_u d_u w_in w_B adj pairF pairT zTape t2_u cF
     padSigned w_col (signedAddBits (signedMulBits b1F b2T) (signedNegBits (signedMulBits b1T b2F))))

@[bitpoly] theorem cloneColEntryBits_bitPoly {m : ℕ}
    {fk fn fp fd fwi fwB fwc fdz fadj fpf fpt fz fj ft1 ft2 : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hd : BitPoly fd)
    (hwi : BitPoly fwi) (hwB : BitPoly fwB) (hwc : BitPoly fwc) (hdz : BitPoly fdz)
    (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hz : BitPoly fz)
    (hj : BitPoly fj) (ht1 : BitPoly ft1) (ht2 : BitPoly ft2) :
    BitPoly (fun v => cloneColEntryBits (fk v) (fn v) (fp v) (fd v) (fwi v) (fwB v) (fwc v) (fdz v)
      (fadj v) (fpf v) (fpt v) (fz v) (fj v) (ft1 v) (ft2 v)) := by bitpoly

/-- Precompute the full `p × (k * k)` table of clone column entries (only upper pairs `t1 < t2` used). -/
def buildCloneColTableBits (k_u n_u p_u d_u w_col adj pairF pairT zTape : List Bool) : List Bool :=
  let w_in := true :: true :: d_u
  let w_B := birdWidthUnary (true :: n_u) w_in
  let jMat := concatRows (fun a_u =>
    concatRows (fun b_u =>
      padDual w_B (cloneTutteEntryBits k_u n_u p_u d_u w_in adj pairF pairT zTape (k_u ++ a_u) (k_u ++ b_u)) []) n_u) n_u
  let detJ := (birdDetBits n_u w_B jMat).take (w_B.length + 1)
  let detZero := signedIsZeroBits detJ
  concatRows (fun j_u =>
    concatRows (fun t1_u =>
      concatRows (fun t2_u =>
        iteBits (unaryLt t1_u t2_u)
          (cloneColEntryBits k_u n_u p_u d_u w_in w_B w_col detZero adj pairF pairT zTape j_u t1_u t2_u)
          (padSignedZero w_col)) k_u) k_u) p_u

@[bitpoly] theorem buildCloneColTableBits_bitPoly {m : ℕ}
    {fk fn fp fd fwc fadj fpf fpt fz : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hd : BitPoly fd) (hwc : BitPoly fwc)
    (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hz : BitPoly fz) :
    BitPoly (fun v => buildCloneColTableBits (fk v) (fn v) (fp v) (fd v) (fwc v)
      (fadj v) (fpf v) (fpt v) (fz v)) := by bitpoly

/-- Test whether extending the current column-selection minor `(sz_u, rowA, rowB, cols)`
by `(t1_u, t2_u)` and column `j_u` yields a nonzero determinant in `colTable`. -/
def cloneExtNonzeroBits (k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u : List Bool) : List Bool :=
  let sz1_u := true :: sz_u
  let rA' := rowA ++ padFalse k_u t1_u
  let rB' := rowB ++ padFalse k_u t2_u
  let c' := cols ++ padFalse p_u j_u
  let k2_u := List.replicate (k_u.length * k_u.length) true
  let w_out := birdWidthUnary sz1_u w_col
  let mat := concatRows (fun a_u =>
    let ta := readPaddedIdx k_u rA' a_u
    let tb := readPaddedIdx k_u rB' a_u
    let pairOff := List.replicate (ta.length * k_u.length) true ++ tb
    concatRows (fun b_u =>
      let cj := readPaddedIdx p_u c' b_u
      let idx := List.replicate (cj.length * k2_u.length) true ++ pairOff
      padDual w_out (sliceAt (true :: w_col) colTable idx) []) sz1_u) sz1_u
  boolNot (signedIsZeroBits ((birdDetBits sz1_u w_out mat).take (w_out.length + 1)))

@[bitpoly] theorem cloneExtNonzeroBits_bitPoly {m : ℕ}
    {fk fp fwc fct fsz frA frB fc ft1 ft2 fj : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hp : BitPoly fp) (hwc : BitPoly fwc) (hct : BitPoly fct)
    (hsz : BitPoly fsz) (hrA : BitPoly frA) (hrB : BitPoly frB) (hc : BitPoly fc)
    (ht1 : BitPoly ft1) (ht2 : BitPoly ft2) (hj : BitPoly fj) :
    BitPoly (fun v => cloneExtNonzeroBits (fk v) (fp v) (fwc v) (fct v)
      (fsz v) (frA v) (frB v) (fc v) (ft1 v) (ft2 v) (fj v)) := by bitpoly

/-- One greedy extension step of `selectIntegralColumns` over `upperPairList k` × active `sMask`. -/
def selectColStepBits (k_u p_u w_col colTable sMask st : List Bool) : List Bool :=
  let done := unpackFst st
  let r1 := unpackSnd st; let sz_u := unpackFst r1
  let r2 := unpackSnd r1; let rowA := unpackFst r2
  let r3 := unpackSnd r2; let rowB := unpackFst r3
  let cols := unpackSnd r3
  iteBits done st
    (let found := firstIdxAux (fun t1_u =>
      unpackFst (firstIdxAux (fun t2_u =>
        boolAnd (unaryLt t1_u t2_u)
          (unpackFst (firstIdxAux (fun j_u =>
            boolAnd (nthBit sMask j_u)
              (cloneExtNonzeroBits k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u)) p_u))) k_u)) k_u
     iteBits (unpackFst found)
       (let t1_u := unpackSnd found
        let f2 := firstIdxAux (fun t2_u =>
          boolAnd (unaryLt t1_u t2_u)
            (unpackFst (firstIdxAux (fun j_u =>
              boolAnd (nthBit sMask j_u)
                (cloneExtNonzeroBits k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u)) p_u))) k_u
        let t2_u := unpackSnd f2
        let f3 := firstIdxAux (fun j_u =>
          boolAnd (nthBit sMask j_u)
            (cloneExtNonzeroBits k_u p_u w_col colTable sz_u rowA rowB cols t1_u t2_u j_u)) p_u
        let j_u := unpackSnd f3
        packPair [] (packPair (true :: sz_u)
          (packPair (rowA ++ padFalse k_u t1_u)
            (packPair (rowB ++ padFalse k_u t2_u) (cols ++ padFalse p_u j_u)))))
       (packPair [true] (packPair sz_u (packPair rowA (packPair rowB cols)))))

@[bitpoly] theorem selectColStepBits_bitPoly {m : ℕ}
    {fk fp fwc fct fsm fst : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hp : BitPoly fp) (hwc : BitPoly fwc) (hct : BitPoly fct)
    (hsm : BitPoly fsm) (hst : BitPoly fst) :
    BitPoly (fun v => selectColStepBits (fk v) (fp v) (fwc v) (fct v) (fsm v) (fst v)) := by bitpoly

/-- One layer of `markLayers`: run `selectIntegralColumns` on active mask `sMask` and remove selected cols. -/
def markLayerStepBits (k_u p_u w_col colTable sMask : List Bool) : List Bool :=
  let fuel_u := true :: List.replicate (k_u.length.choose 2) true
  let cap := List.replicate (10 * fuel_u.length * (k_u.length + p_u.length + 1) + 40) true
  let initSt := packPair [] (packPair [] (packPair [] (packPair [] [])))
  let finSt := fixedLoop cap initSt (fun _ st => selectColStepBits k_u p_u w_col colTable sMask st) fuel_u
  let r1 := unpackSnd finSt; let sz_u := unpackFst r1
  let cols := unpackSnd (unpackSnd (unpackSnd r1))
  buildRow (fun j_u =>
    let picked := unpackFst (firstIdxAux (fun a_u => unaryEq (readPaddedIdx p_u cols a_u) j_u) sz_u)
    match boolAnd (nthBit sMask j_u) (boolNot picked) with | true :: _ => true | _ => false) p_u

@[bitpoly] theorem markLayerStepBits_bitPoly {m : ℕ}
    {fk fp fwc fct fsm : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hp : BitPoly fp) (hwc : BitPoly fwc) (hct : BitPoly fct) (hsm : BitPoly fsm) :
    BitPoly (fun v => markLayerStepBits (fk v) (fp v) (fwc v) (fct v) (fsm v)) := by bitpoly

/-- `reducePair G u v`: returns `packPair n'_u adj'`. -/
def reducePairBits (k_u n_u adj u_u v_u : List Bool) : List Bool :=
  let vTot := k_u ++ n_u
  let ku := k_u ++ u_u
  let kv := k_u ++ v_u
  let isCross := fun x_u y_u =>
    let neq := boolAnd (boolAnd (boolNot (unaryEq x_u ku)) (boolNot (unaryEq x_u kv)))
      (boolAnd (boolAnd (boolNot (unaryEq y_u ku)) (boolNot (unaryEq y_u kv))) (boolNot (unaryEq x_u y_u)))
    let path1 := boolAnd (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ ku))
      (nthBit adj (List.replicate (kv.length * vTot.length) true ++ y_u))
    let path2 := boolAnd (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ kv))
      (nthBit adj (List.replicate (ku.length * vTot.length) true ++ y_u))
    boolAnd (boolAnd neq (boolOr path1 path2))
      (boolNot (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ y_u)))
  let foundX := firstIdxAux (fun x_u => unpackFst (firstIdxAux (fun y_u => isCross x_u y_u) vTot)) vTot
  iteBits (unpackFst foundX)
    (let ax := unpackSnd foundX
     let ay := unpackSnd (firstIdxAux (fun y_u => isCross ax y_u) vTot)
     let adjAdd := concatRows (fun x_u =>
       buildRow (fun y_u =>
         let isNew := boolOr (boolAnd (unaryEq x_u ax) (unaryEq y_u ay))
           (boolAnd (unaryEq x_u ay) (unaryEq y_u ax))
         match boolOr (nthBit adj (List.replicate (x_u.length * vTot.length) true ++ y_u)) isNew with
         | true :: _ => true | _ => false) vTot) vTot
     packPair n_u adjAdd)
    (let keepMask := buildRow (fun i_u =>
       match boolAnd (boolNot (unaryEq i_u u_u)) (boolNot (unaryEq i_u v_u)) with
       | true :: _ => true | _ => false) n_u
     let n'_u := countTrue keepMask
     let v'_u := k_u ++ n'_u
     let keepToOrig := fun z_u =>
       iteBits (unaryLt z_u k_u) z_u (k_u ++ maskNthActive n_u keepMask (z_u.drop k_u.length))
     let adjDel := concatRows (fun x_u =>
       buildRow (fun y_u =>
         let ox := keepToOrig x_u; let oy := keepToOrig y_u
         match nthBit adj (List.replicate (ox.length * vTot.length) true ++ oy) with
         | true :: _ => true | _ => false) v'_u) v'_u
     packPair n'_u adjDel)

@[bitpoly] theorem reducePairBits_bitPoly {m : ℕ}
    {fk fn fadj fu fv : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hadj : BitPoly fadj) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => reducePairBits (fk w) (fn w) (fadj w) (fu w) (fv w)) := by bitpoly

/-- Complete clone marking + pair reduction branch: returns `packPair ok (packPair n'_u adj')`. -/
def cloneMarkAndReduceBits (k_u n_u p_u r_u d_u adj pairF pairT zTape : List Bool) : List Bool :=
  let w_in := true :: true :: d_u
  let w_B := birdWidthUnary (true :: n_u) w_in
  let w_col := w_B ++ w_B ++ [true, true]
  let colTable := buildCloneColTableBits k_u n_u p_u d_u w_col adj pairF pairT zTape
  let kSub2 := k_u.tail.tail
  let R_u := List.replicate (2 * k_u.length * kSub2.length) true ++ r_u
  let initMask := List.replicate p_u.length true
  let remMask := fixedLoop (true :: p_u) initMask
    (fun _ sm => markLayerStepBits k_u p_u w_col colTable sm) R_u
  let found := firstIdxAux (fun j_u => nthBit remMask j_u) p_u
  iteBits (unpackFst found)
    (let j_u := unpackSnd found
     packPair [true] (reducePairBits k_u n_u adj (readPaddedIdx n_u pairF j_u) (readPaddedIdx n_u pairT j_u)))
    (packPair [] (packPair [] []))

@[bitpoly] theorem cloneMarkAndReduceBits_bitPoly {m : ℕ}
    {fk fn fp fr fd fadj fpf fpt fz : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hp : BitPoly fp) (hr : BitPoly fr) (hd : BitPoly fd)
    (hadj : BitPoly fadj) (hpf : BitPoly fpf) (hpt : BitPoly fpt) (hz : BitPoly fz) :
    BitPoly (fun v => cloneMarkAndReduceBits (fk v) (fn v) (fp v) (fr v) (fd v)
      (fadj v) (fpf v) (fpt v) (fz v)) := by bitpoly

/-! ## 5. Top-level `stepWordsImpl` for `AdaptiveBits.stepWords` -/

/-- Complete `BitPoly` implementation of `AdaptiveBits.stepWords`:
`v 0 = clock (j_u)`, `v 1 = state (s)`, `v 2 = N_u`, `v 3 = b_u`, `v 4 = k_u`, `v 5 = tape`, `v 6 = unused`. -/
def stepWordsImpl (v : Fin 7 → List Bool) : List Bool :=
  let j_u := List.replicate (v 0).length true
  let s := v 1
  let N_u := List.replicate (v 2).length true
  let b_u := List.replicate (v 3).length true
  let k_u := List.replicate (v 4).length true
  let tape := v 5
  -- Decode `clampState N k s`
  let sHead := nthBit s []
  let xs := s.tail
  let ok1 := readUnaryOk xs; let n_u := readUnaryVal xs; let ys := readUnaryRest xs
  let ok2 := readUnaryOk ys; let m_u := readUnaryVal ys; let zs := readUnaryRest ys
  let v_u := k_u ++ n_u
  let v2_u := List.replicate (v_u.length * v_u.length) true
  let stScan := scanUnaryEdgesState v_u m_u zs
  let okValid := boolAnd (boolAnd sHead (boolAnd ok1 ok2))
    (boolAnd (unpackFst stScan) (boolAnd (unaryLe v_u N_u) (unaryLe m_u v2_u)))
  iteBits (boolNot okValid) [false]
    (iteBits (unaryLe n_u (normalizedInternalBoundUnary k_u))
      -- Already within bound: return `encodeState (some H)` = consumed prefix of `s`
      (let restLen := (unpackSnd stScan).length
       s.take (s.length - restLen))
      -- Run `globalAttempt N b j H (rawRoundSeed N b tape j)`
      (let e_u := roundPrecisionUnary N_u b_u
       let t_u := principalWidthUnary N_u e_u
       let a_u := isolationWidthUnary N_u
       let c_u := multiplierWidthUnary N_u e_u
       let L_u := retryCountUnary e_u
       let rb_u := roundBitsUnary N_u b_u
       let ab_u := attemptBitsUnary k_u n_u t_u a_u c_u t_u L_u
       iteBits (boolNot (unaryLe ab_u rb_u)) [false]
         (let roundTape := padFalse rb_u (tape.drop (rb_u.length * j_u.length))
          let lenA := v2_u.length * t_u.length
          let lenBC := L_u.length * (v2_u.length * (a_u.length + c_u.length))
          let lenD := (k_u.length + 2 * n_u.length) * (k_u.length + 2 * n_u.length) * t_u.length
          let xTape := roundTape.take lenA
          let rest1 := roundTape.drop lenA
          let trialsTape := rest1.take lenBC
          let zTape := (rest1.drop lenBC).take lenD
          let adj := buildAdjMatrix v_u m_u zs
          let pData := extractPairingDataBits k_u n_u t_u adj xTape
          let okP := unpackFst pData
          let p_u := unpackFst (unpackSnd pData)
          let pairF := unpackFst (unpackSnd (unpackSnd pData))
          let pairT := unpackSnd (unpackSnd (unpackSnd pData))
          iteBits (boolNot okP) [false]
            (let profSt := selectCertificateProfileBits k_u n_u t_u adj xTape
             let pr1 := unpackSnd profSt
             let r_u := unpackFst pr1
             let pr2 := unpackSnd pr1; let rowA := unpackFst pr2
             let pr3 := unpackSnd pr2; let rowB := unpackFst pr3
             let pr4 := unpackSnd pr3; let colA := unpackFst pr4; let colB := unpackSnd pr4
             iteBits (unaryEq r_u [])
               -- Zero-rank branch: `some ⟨0, zeroResponseGraph k⟩`
               (iteBits (unaryLe k_u N_u)
                 (encodeAdjAsState k_u [] (List.replicate (k_u.length * k_u.length) false))
                 [false])
               -- Positive-rank branch: isolation recovery -> tight cut or clone marking
               (let wMax_u := true :: true :: (isolationCapUnary N_u ++ isolationCapUnary N_u)
                let recRes := firstRecoveredBits k_u n_u r_u a_u c_u L_u wMax_u adj trialsTape rowA rowB colA colB
                iteBits (boolNot (unpackFst recRes)) [false]
                  (let expMat := unpackSnd recRes
                   let s1_u := true :: profileExponentBoundUnary k_u r_u
                   let cutRes := findTightCutBits k_u n_u p_u s1_u pairF pairT expMat
                   iteBits (boolNot (unpackFst cutRes)) [false]
                     (let c1 := unpackSnd cutRes
                      let outPair := iteBits (unpackFst c1)
                        (let c2 := unpackSnd c1; let qCr := unpackFst c2
                         let c3 := unpackSnd c2; let qOr := unpackFst c3
                         let c4 := unpackSnd c3; let qIn := unpackFst c4; let reach := unpackSnd c4
                         packPair [true] (contractReturnedCutBits k_u n_u t_u adj xTape p_u pairF pairT qCr qOr qIn reach))
                        (cloneMarkAndReduceBits k_u n_u p_u r_u t_u adj pairF pairT zTape)
                      iteBits (boolNot (unpackFst outPair)) [false]
                        (let n'_u := unpackFst (unpackSnd outPair)
                         let adj' := unpackSnd (unpackSnd outPair)
                         iteBits (unaryLe (k_u ++ n'_u) N_u)
                           (encodeAdjAsState k_u n'_u adj')
                           [false]))))))))

private theorem scanUnaryEdgesState_bitPoly {m : ℕ} {fv fm fz : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun v => scanUnaryEdgesState (fv v) (fm v) (fz v)) := by
  have hbase : BitPoly (fun w : Fin 2 → List Bool => packPair [true] (w 1)) :=
    BitPoly.packPair (BitPoly.const [true]) (BitPoly.proj 1)
  have hstep : BitPoly (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1)) :=
    BitPolyAlgebra.stepEdgeValid_bitPoly (BitPoly.proj 2) (BitPoly.proj 1)
  have hrec : BitPoly (fun v : Fin 3 → List Bool =>
      recBits (fun w : Fin 2 → List Bool => packPair [true] (w 1))
        (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1))
        (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1))
        (v 0) (Fin.tail v)) := by
    apply BitPoly.boundedRec 4 1 hbase hstep hstep
    intro clock env
    have hEq : recBits (fun w : Fin 2 → List Bool => packPair [true] (w 1))
        (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1))
        (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1))
        clock env = scanUnaryEdgesState (env 0) clock (env 1) := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change BitPolyAlgebra.stepEdgeValid (env 0) (recBits _ _ _ cs env) = _
           rw [ih, scanUnaryEdgesState])
    rw [hEq]
    have hlen := BitPolyAlgebra.scanUnaryEdgesState_length_le (env 0) clock (env 1)
    have h1 : (env 1).length ≤ tupleLen env := length_le_tupleLen env 1
    simp only [pow_one]
    omega
  have hcore : BitPoly (fun v : Fin 3 → List Bool => scanUnaryEdgesState (v 1) (v 0) (v 2)) := by
    refine hrec.of_eq fun v => ?_
    generalize v 0 = clock
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;>
        (change BitPolyAlgebra.stepEdgeValid (v 1) (recBits _ _ _ cs (Fin.tail v)) = _
         rw [ih, scanUnaryEdgesState])
  refine (BitPoly.comp hcore (hs := fun (i : Fin 3) v => match i with | 0 => fm v | 1 => fv v | 2 => fz v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hm
    · exact hv
    · exact hz
  · rfl

@[bitpoly] theorem stepWordsImpl_bitPoly : BitPoly stepWordsImpl := by
  have hj : BitPoly (fun v : Fin 7 → List Bool => List.replicate (v 0).length true) := BitPoly.replicateTrue (BitPoly.proj 0)
  have hs : BitPoly (fun v : Fin 7 → List Bool => v 1) := BitPoly.proj 1
  have hN : BitPoly (fun v : Fin 7 → List Bool => List.replicate (v 2).length true) := BitPoly.replicateTrue (BitPoly.proj 2)
  have hb : BitPoly (fun v : Fin 7 → List Bool => List.replicate (v 3).length true) := BitPoly.replicateTrue (BitPoly.proj 3)
  have hk : BitPoly (fun v : Fin 7 → List Bool => List.replicate (v 4).length true) := BitPoly.replicateTrue (BitPoly.proj 4)
  have htape : BitPoly (fun v : Fin 7 → List Bool => v 5) := BitPoly.proj 5
  have hsHead := BitPoly.nthBit hs (BitPoly.nil (m := 7))
  have hxs := BitPoly.tail hs
  have hok1 := BitPoly.readUnaryOk hxs; have hn := BitPoly.readUnaryVal hxs; have hys := BitPoly.readUnaryRest hxs
  have hok2 := BitPoly.readUnaryOk hys; have hm := BitPoly.readUnaryVal hys; have hzs := BitPoly.readUnaryRest hys
  have hv := BitPoly.append hk hn
  have hv2 := BitPoly.unaryMul hv hv
  have hstScan := scanUnaryEdgesState_bitPoly hv hm hzs
  have hokValid := BitPoly.boolAnd (BitPoly.boolAnd hsHead (BitPoly.boolAnd hok1 hok2))
    (BitPoly.boolAnd (BitPoly.unpackFst hstScan) (BitPoly.boolAnd (BitPoly.unaryLe hv hN) (BitPoly.unaryLe hm hv2)))
  have hconsumed : BitPoly (fun v : Fin 7 → List Bool => (v 1).take ((v 1).length - (unpackSnd (scanUnaryEdgesState
      (List.replicate (v 4).length true ++ readUnaryVal (v 1).tail) (readUnaryVal (readUnaryRest (v 1).tail)) (readUnaryRest (readUnaryRest (v 1).tail)))).length)) :=
    (BitPoly.take (BitPoly.drop (BitPoly.unpackSnd hstScan) hs) hs).of_eq fun _ => by simp [List.length_drop]
  have he := roundPrecisionUnary_bitPoly hN hb
  have ht := principalWidthUnary_bitPoly hN he
  have ha := isolationWidthUnary_bitPoly hN
  have hc := multiplierWidthUnary_bitPoly hN he
  have hL := retryCountUnary_bitPoly he
  have hrb := roundBitsUnary_bitPoly hN hb
  have hab := attemptBitsUnary_bitPoly hk hn ht ha hc ht hL
  have hroundTape := padFalse_bitPoly hrb (BitPoly.drop (BitPoly.unaryMul hrb hj) htape)
  have hlenA := BitPoly.unaryMul hv2 ht
  have hlenBC := BitPoly.unaryMul hL (BitPoly.unaryMul hv2 (BitPoly.append ha hc))
  have hk2n := BitPoly.append hk (BitPoly.append hn hn)
  have hlenD : BitPoly (fun v : Fin 7 → List Bool =>
      List.replicate (((List.replicate (v 4).length true).length + 2 * (readUnaryVal (v 1).tail).length) *
        ((List.replicate (v 4).length true).length + 2 * (readUnaryVal (v 1).tail).length) *
        (principalWidthUnary (List.replicate (v 2).length true) (roundPrecisionUnary (List.replicate (v 2).length true) (List.replicate (v 3).length true))).length) true) :=
    (BitPoly.unaryMul (BitPoly.unaryMul hk2n hk2n) ht).of_eq fun _ => by
      simp only [List.length_replicate, List.length_append, List.length_cons, ← List.replicate_add]; congr 1; ring
  have hxTape := BitPoly.take hlenA hroundTape
  have hrest1 := BitPoly.drop hlenA hroundTape
  have htrialsTape := BitPoly.take hlenBC hrest1
  have hzTape := BitPoly.take hlenD (BitPoly.drop hlenBC hrest1)
  have hadj := buildAdjMatrix_bitPoly hv hm hzs
  have hpData := extractPairingDataBits_bitPoly hk hn ht hadj hxTape
  have hokP := BitPoly.unpackFst hpData
  have hp := BitPoly.unpackFst (BitPoly.unpackSnd hpData)
  have hpf := BitPoly.unpackFst (BitPoly.unpackSnd (BitPoly.unpackSnd hpData))
  have hpt := BitPoly.unpackSnd (BitPoly.unpackSnd (BitPoly.unpackSnd hpData))
  have hprofSt := selectCertificateProfileBits_bitPoly hk hn ht hadj hxTape
  have hpr1 := BitPoly.unpackSnd hprofSt; have hr := BitPoly.unpackFst hpr1
  have hpr2 := BitPoly.unpackSnd hpr1; have hrowA := BitPoly.unpackFst hpr2
  have hpr3 := BitPoly.unpackSnd hpr2; have hrowB := BitPoly.unpackFst hpr3
  have hpr4 := BitPoly.unpackSnd hpr3; have hcolA := BitPoly.unpackFst hpr4; have hcolB := BitPoly.unpackSnd hpr4
  have hzeroAdj : BitPoly (fun v : Fin 7 → List Bool => List.replicate ((List.replicate (v 4).length true).length * (List.replicate (v 4).length true).length) false) :=
    (padFalse_bitPoly (BitPoly.unaryMul hk hk) (BitPoly.nil (m := 7))).of_eq fun _ => by simp [padFalse]
  have hzeroBranch := iteBits_bitPoly (BitPoly.unaryLe hk hN)
    (encodeAdjAsState_bitPoly hk (BitPoly.nil (m := 7)) hzeroAdj) (BitPoly.const [false])
  have hisoCap : BitPoly (fun v : Fin 7 → List Bool => isolationCapUnary (List.replicate (v 2).length true)) := by
    have hn2 := BitPoly.unaryMul hN hN
    have hp := BitPoly.unaryMul hn2 (BitPoly.append (BitPoly.append hN hN) (BitPoly.append hn2 hn2))
    exact BitPoly.append hp hp
  have hwMax : BitPoly (fun v : Fin 7 → List Bool => true :: true :: (isolationCapUnary (List.replicate (v 2).length true) ++ isolationCapUnary (List.replicate (v 2).length true))) :=
    BitPoly.cons true (BitPoly.cons true (BitPoly.append hisoCap hisoCap))
  have hrecRes := firstRecoveredBits_bitPoly hk hn hr ha hc hL hwMax hadj htrialsTape hrowA hrowB hcolA hcolB
  have hexpMat := BitPoly.unpackSnd hrecRes
  have hs1 := BitPoly.cons true (profileExponentBoundUnary_bitPoly hk hr)
  have hcutRes := findTightCutBits_bitPoly hk hn hp hs1 hpf hpt hexpMat
  have hc1 := BitPoly.unpackSnd hcutRes
  have hc2 := BitPoly.unpackSnd hc1; have hqCr := BitPoly.unpackFst hc2
  have hc3 := BitPoly.unpackSnd hc2; have hqOr := BitPoly.unpackFst hc3
  have hc4 := BitPoly.unpackSnd hc3; have hqIn := BitPoly.unpackFst hc4; have hreach := BitPoly.unpackSnd hc4
  have houtPair := iteBits_bitPoly (BitPoly.unpackFst hc1)
    (BitPoly.packPair (BitPoly.const [true])
      (contractReturnedCutBits_bitPoly hk hn ht hadj hxTape hp hpf hpt hqCr hqOr hqIn hreach))
    (cloneMarkAndReduceBits_bitPoly hk hn hp hr ht hadj hpf hpt hzTape)
  have hn' := BitPoly.unpackFst (BitPoly.unpackSnd houtPair)
  have hadj' := BitPoly.unpackSnd (BitPoly.unpackSnd houtPair)
  have hposBranch := iteBits_bitPoly (BitPoly.boolNot (BitPoly.unpackFst hrecRes)) (BitPoly.const [false])
    (iteBits_bitPoly (BitPoly.boolNot (BitPoly.unpackFst hcutRes)) (BitPoly.const [false])
      (iteBits_bitPoly (BitPoly.boolNot (BitPoly.unpackFst houtPair)) (BitPoly.const [false])
        (iteBits_bitPoly (BitPoly.unaryLe (BitPoly.append hk hn') hN)
          (encodeAdjAsState_bitPoly hk hn' hadj') (BitPoly.const [false]))))
  exact (iteBits_bitPoly (BitPoly.boolNot hokValid) (BitPoly.const [false])
    (iteBits_bitPoly (BitPoly.unaryLe hn (normalizedInternalBoundUnary_bitPoly hk)) hconsumed
      (iteBits_bitPoly (BitPoly.boolNot (BitPoly.unaryLe hab hrb)) (BitPoly.const [false])
        (iteBits_bitPoly (BitPoly.boolNot hokP) (BitPoly.const [false])
          (iteBits_bitPoly (BitPoly.unaryEq hr (BitPoly.nil (m := 7))) hzeroBranch hposBranch))))).of_eq fun v => by
    simp only [stepWordsImpl, List.length_replicate, List.length_append, List.length_cons]

end BitPolyStepEngines
end MMN.RandomizedQuartic
