/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyRankAndRecoveryCorrect
import MMN.BitPolyCutSolverCorrect
import MMN.BitPolyTactic

/-! # Certificate and support recovery on bitstrings

The rank-profile search and integer valuation queries belong to `BitPoly`.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyStepCore

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyCutSolver BitPolyRankAndRecovery

/-! ## 1. Greedy certificate rank profile search (`selectCertificateProfileBits`) -/

/-- Test whether extending `(r_u, rowA, rowB, colA, colB)` by terminal pair `(ti_u, tj_u)` and
oriented edge `(ea_u, eb_u)` yields a nonzero cleared Jacobian minor (at zero weights). -/
def certExtNonzero (k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let r1_u := true :: r_u
  let rA' := rowA ++ padFalse v_u ti_u
  let rB' := rowB ++ padFalse v_u tj_u
  let cA' := colA ++ padFalse v_u ea_u
  let cB' := colB ++ padFalse v_u eb_u
  let W_in := birdWidthUnary (true :: n_u) (true :: t_u)
  let W_out := birdWidthUnary r1_u (W_in ++ W_in ++ [true, true])
  let detDual := clearedNumeratorDetBits k_u n_u r1_u t_u [] [] W_in W_out adj xTape [] rA' rB' cA' cB'
  boolNot (signedIsZeroBits (detDual.take (W_out.length + 1)))

@[bitpoly] theorem certExtNonzero_bitPoly {m : ℕ}
    {fk fn fr ft fadj fx frA frB fcA fcB fti ftj fea feb : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hr : BitPoly fr) (ht : BitPoly ft)
    (hadj : BitPoly fadj) (hx : BitPoly fx) (hrA : BitPoly frA) (hrB : BitPoly frB)
    (hcA : BitPoly fcA) (hcB : BitPoly fcB) (hti : BitPoly fti) (htj : BitPoly ftj)
    (hea : BitPoly fea) (heb : BitPoly feb) :
    BitPoly (fun v => certExtNonzero (fk v) (fn v) (fr v) (ft v) (fadj v) (fx v)
      (frA v) (frB v) (fcA v) (fcB v) (fti v) (ftj v) (fea v) (feb v)) := by bitpoly

/-- One extension step of `selectCertificateProfileBits`: scans all upper terminal pairs `(ti < tj < k)`
and oriented edges `(ea < eb < v, adj(ea, eb))` in lexicographic order and appends the first
nonsingular extension. -/
def selectProfileStep (k_u n_u t_u adj xTape st : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let done := unpackFst st
  let r1 := unpackSnd st; let r_u := unpackFst r1
  let r2 := unpackSnd r1; let rowA := unpackFst r2
  let r3 := unpackSnd r2; let rowB := unpackFst r3
  let r4 := unpackSnd r3; let colA := unpackFst r4
  let colB := unpackSnd r4
  iteBits done st
    (let found := firstIdxAux (fun ti_u =>
      unpackFst (firstIdxAux (fun tj_u =>
        boolAnd (unaryLt ti_u tj_u)
          (unpackFst (firstIdxAux (fun ea_u =>
            unpackFst (firstIdxAux (fun eb_u =>
              boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * v_u.length) true ++ eb_u)))
                (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) v_u)) v_u))) k_u)) k_u
     iteBits (unpackFst found)
       (let ti_u := unpackSnd found
        let f2 := firstIdxAux (fun tj_u =>
          boolAnd (unaryLt ti_u tj_u)
            (unpackFst (firstIdxAux (fun ea_u =>
              unpackFst (firstIdxAux (fun eb_u =>
                boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * v_u.length) true ++ eb_u)))
                  (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) v_u)) v_u))) k_u
        let tj_u := unpackSnd f2
        let f3 := firstIdxAux (fun ea_u =>
          unpackFst (firstIdxAux (fun eb_u =>
            boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * v_u.length) true ++ eb_u)))
              (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) v_u)) v_u
        let ea_u := unpackSnd f3
        let f4 := firstIdxAux (fun eb_u =>
          boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * v_u.length) true ++ eb_u)))
            (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) v_u
        let eb_u := unpackSnd f4
        packPair [] (packPair (true :: r_u)
          (packPair (rowA ++ padFalse v_u ti_u)
            (packPair (rowB ++ padFalse v_u tj_u)
              (packPair (colA ++ padFalse v_u ea_u) (colB ++ padFalse v_u eb_u))))))
       (packPair [true] (packPair r_u (packPair rowA (packPair rowB (packPair colA colB))))))

@[bitpoly] theorem selectProfileStep_bitPoly {m : ℕ}
    {fk fn ft fadj fx fst : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (hadj : BitPoly fadj) (hx : BitPoly fx) (hst : BitPoly fst) :
    BitPoly (fun v => selectProfileStep (fk v) (fn v) (ft v) (fadj v) (fx v) (fst v)) := by bitpoly

def selectCertificateProfileBits (k_u n_u t_u adj xTape : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let fuel_u := true :: List.replicate (k_u.length.choose 2) true
  let cap := List.replicate (10 * fuel_u.length * (v_u.length + 1) + 40) true
  let initSt := packPair [] (packPair [] (packPair [] (packPair [] (packPair [] []))))
  fixedLoop cap initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) fuel_u

@[bitpoly] theorem selectCertificateProfileBits_bitPoly {m : ℕ}
    {fk fn ft fadj fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft) (hadj : BitPoly fadj) (hx : BitPoly fx) :
    BitPoly (fun v => selectCertificateProfileBits (fk v) (fn v) (ft v) (fadj v) (fx v)) := by bitpoly

/-! ## 2. Perturbed weight recovery and `L`-trial isolation retry (`firstRecoveredBits`) -/

/-- Build the perturbed weight table `(s + 1) * w ± e_{idx}` padded to `wWidth_u`. -/
def buildPerturbedWeightMat (v_u s_u wWidth_u baseWMat idx_u isPlus : List Bool) : List Bool :=
  let v2_u := List.replicate (v_u.length * v_u.length) true
  let sp1 := true :: s_u
  concatRows (fun e_u =>
    let w_u := countTrue (sliceAt wWidth_u baseWMat e_u)
    let scaled := List.replicate (sp1.length * w_u.length) true
    let val_u := iteBits (unaryEq e_u idx_u) (iteBits isPlus (true :: scaled) scaled.tail) scaled
    padFalse wWidth_u val_u) v2_u

@[bitpoly] theorem buildPerturbedWeightMat_bitPoly {m : ℕ}
    {fv fs fww fbw fidx fip : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hs : BitPoly fs) (hww : BitPoly fww) (hbw : BitPoly fbw) (hidx : BitPoly fidx) (hip : BitPoly fip) :
    BitPoly (fun v => buildPerturbedWeightMat (fv v) (fs v) (fww v) (fbw v) (fidx v) (fip v)) := by bitpoly

/-- Recover all `v^2` coordinates for a single isolation trial `(wTape, yTape)` and return
`packPair ok expMat` where `expMat` has `v^2` blocks of `(s + 1)`-padded unary exponents. -/
def recoverProfileBits (k_u n_u r_u a_u c_u wMax_u adj wTape yTape rowA rowB colA colB : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let v2_u := List.replicate (v_u.length * v_u.length) true
  let s_u := profileExponentBoundUnary k_u r_u
  let wWidth_u := true :: List.replicate ((s_u.length + 1) * wMax_u.length + 2) true
  let baseWMat := concatRows (fun e_u =>
    let dec := binToUnaryBounded wMax_u (drawDyadicWord a_u wTape e_u)
    padFalse wWidth_u (unpackSnd dec)) v2_u
  let qBase := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape baseWMat rowA rowB colA colB
  let baseOk := unpackFst qBase
  let baseVal := List.replicate ((s_u.length + 1) * (unpackSnd qBase).length) true
  let coordCheck := fun e_u =>
    let rIdx := unaryDiv e_u v_u
    let cIdx := e_u.drop (rIdx.length * v_u.length)
    iteBits (unaryLe rIdx cIdx)
      (let wPlus := buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u [true]
       let wMinus := buildPerturbedWeightMat v_u s_u wWidth_u baseWMat e_u []
       let qP := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wPlus rowA rowB colA colB
       let qM := queryCertWeightBits k_u n_u r_u c_u wWidth_u adj yTape wMinus rowA rowB colA colB
       let uP := unpackSnd qP; let uM := unpackSnd qM
       let ok1 := boolAnd (unpackFst qP) (unpackFst qM)
       let ok2 := boolAnd (unaryLe baseVal uP) (unaryLe uM baseVal)
       let d1 := uP.drop baseVal.length; let d2 := baseVal.drop uM.length
       let ok3 := boolAnd (unaryEq d1 d2) (unaryLe d1 s_u)
       packPair (boolAnd ok1 (boolAnd ok2 ok3)) (padFalse (true :: s_u) d1))
      (packPair [true] (padFalse (true :: s_u) []))
  let allOk := boolAnd baseOk (boolNot (unpackFst (firstIdxAux (fun e_u => boolNot (unpackFst (coordCheck e_u))) v2_u)))
  let expMat := concatRows (fun e_u => unpackSnd (coordCheck e_u)) v2_u
  packPair allOk expMat

@[bitpoly] theorem recoverProfileBits_bitPoly {m : ℕ}
    {fk fn fr fa fc fwMax fadj fwt fyt frA frB fcA fcB : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hr : BitPoly fr) (ha : BitPoly fa) (hc : BitPoly fc)
    (hwMax : BitPoly fwMax) (hadj : BitPoly fadj) (hwt : BitPoly fwt) (hyt : BitPoly fyt)
    (hrA : BitPoly frA) (hrB : BitPoly frB) (hcA : BitPoly fcA) (hcB : BitPoly fcB) :
    BitPoly (fun v => recoverProfileBits (fk v) (fn v) (fr v) (fa v) (fc v) (fwMax v)
      (fadj v) (fwt v) (fyt v) (frA v) (frB v) (fcA v) (fcB v)) := by
  have hv := BitPoly.append hk hn
  have hv2 := BitPoly.unaryMul hv hv
  have hs := profileExponentBoundUnary_bitPoly hk hr
  have hww : BitPoly (fun v => true :: List.replicate (((profileExponentBoundUnary (fk v) (fr v)).length + 1) *
      (fwMax v).length + 2) true) :=
    (BitPoly.cons true (BitPoly.append (BitPoly.unaryMul (BitPoly.cons true hs) hwMax) (BitPoly.const [true, true]))).of_eq fun _ => by
      simp [List.replicate_add]
  have l1 : ∀ {f : (Fin m → List Bool) → List Bool}, BitPoly f →
      BitPoly (fun u : Fin (m + 1) → List Bool => f (Fin.tail u)) := fun hf =>
    BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)
  have hbaseW := concatRows_bitPoly
    (padFalse_bitPoly (l1 hww) (BitPoly.unpackSnd (binToUnaryBounded_bitPoly (l1 hwMax)
      (drawDyadicWord_bitPoly (l1 ha) (l1 hwt) (BitPoly.proj 0))))) hv2
  have hqBase := queryCertWeightBits_bitPoly hk hn hr hc hww hadj hyt hbaseW hrA hrB hcA hcB
  have hbaseVal := BitPoly.unaryMul (BitPoly.cons true hs) (BitPoly.unpackSnd hqBase)
  have hrIdx := unaryDiv_bitPoly (BitPoly.proj (m := m + 1) 0) (l1 hv)
  have hcIdx := BitPoly.drop (BitPoly.unaryMul hrIdx (l1 hv)) (BitPoly.proj 0)
  have hwP := buildPerturbedWeightMat_bitPoly (l1 hv) (l1 hs) (l1 hww) (l1 hbaseW) (BitPoly.proj 0) (BitPoly.const [true])
  have hwM := buildPerturbedWeightMat_bitPoly (l1 hv) (l1 hs) (l1 hww) (l1 hbaseW) (BitPoly.proj 0) (BitPoly.nil (m := m + 1))
  have hqP := queryCertWeightBits_bitPoly (l1 hk) (l1 hn) (l1 hr) (l1 hc) (l1 hww) (l1 hadj) (l1 hyt) hwP (l1 hrA) (l1 hrB) (l1 hcA) (l1 hcB)
  have hqM := queryCertWeightBits_bitPoly (l1 hk) (l1 hn) (l1 hr) (l1 hc) (l1 hww) (l1 hadj) (l1 hyt) hwM (l1 hrA) (l1 hrB) (l1 hcA) (l1 hcB)
  have hd1 := BitPoly.drop (l1 hbaseVal) (BitPoly.unpackSnd hqP)
  have hd2 := BitPoly.drop (BitPoly.unpackSnd hqM) (l1 hbaseVal)
  have hcoord := iteBits_bitPoly (BitPoly.unaryLe hrIdx hcIdx)
    (BitPoly.packPair (BitPoly.boolAnd (BitPoly.boolAnd (BitPoly.unpackFst hqP) (BitPoly.unpackFst hqM))
      (BitPoly.boolAnd (BitPoly.boolAnd (BitPoly.unaryLe (l1 hbaseVal) (BitPoly.unpackSnd hqP)) (BitPoly.unaryLe (BitPoly.unpackSnd hqM) (l1 hbaseVal)))
        (BitPoly.boolAnd (BitPoly.unaryEq hd1 hd2) (BitPoly.unaryLe hd1 (l1 hs)))))
      (padFalse_bitPoly (BitPoly.cons true (l1 hs)) hd1))
    (BitPoly.packPair (BitPoly.const [true]) (padFalse_bitPoly (BitPoly.cons true (l1 hs)) (BitPoly.nil (m := m + 1))))
  have hallOk := BitPoly.boolAnd (BitPoly.unpackFst hqBase)
    (BitPoly.boolNot (BitPoly.unpackFst (firstIdxAux_bitPoly (BitPoly.boolNot (BitPoly.unpackFst hcoord)) hv2)))
  refine (BitPoly.packPair hallOk (concatRows_bitPoly (BitPoly.unpackSnd hcoord) hv2)).of_eq fun v => ?_
  simp only [recoverProfileBits, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, List.length_replicate, List.length_append, List.length_cons]


/-- `L`-trial isolation retry loop: returns `packPair [true] expMat` for the first accepted trial,
or `packPair [] []` if all `L` trials fail. -/
def firstRecoveredBits (k_u n_u r_u a_u c_u L_u wMax_u adj trialsTape rowA rowB colA colB : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let v2 := v_u.length * v_u.length
  let trialW := List.replicate (v2 * (a_u.length + c_u.length)) true
  let wLen := List.replicate (v2 * a_u.length) true
  let found := firstIdxAux (fun i_u =>
    let slice := sliceAt trialW trialsTape i_u
    unpackFst (recoverProfileBits k_u n_u r_u a_u c_u wMax_u adj (slice.take wLen.length) (slice.drop wLen.length) rowA rowB colA colB)) L_u
  iteBits (unpackFst found)
    (let slice := sliceAt trialW trialsTape (unpackSnd found)
     recoverProfileBits k_u n_u r_u a_u c_u wMax_u adj (slice.take wLen.length) (slice.drop wLen.length) rowA rowB colA colB)
    (packPair [] [])

@[bitpoly] theorem firstRecoveredBits_bitPoly {m : ℕ}
    {fk fn fr fa fc fL fwMax fadj ft frA frB fcA fcB : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (hr : BitPoly fr) (ha : BitPoly fa) (hc : BitPoly fc) (hL : BitPoly fL)
    (hwMax : BitPoly fwMax) (hadj : BitPoly fadj) (ht : BitPoly ft) (hrA : BitPoly frA) (hrB : BitPoly frB) (hcA : BitPoly fcA) (hcB : BitPoly fcB) :
    BitPoly (fun v => firstRecoveredBits (fk v) (fn v) (fr v) (fa v) (fc v) (fL v) (fwMax v)
      (fadj v) (ft v) (frA v) (frB v) (fcA v) (fcB v)) := by bitpoly

end BitPolyStepCore
end MMN.RandomizedQuartic
