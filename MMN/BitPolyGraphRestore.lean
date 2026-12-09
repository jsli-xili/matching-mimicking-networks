/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyCombinators

/-! # Restoring and serializing a terminal graph

The restoration program validates an edge stream, forms its adjacency
matrix, restores the terminal labels by leaf flips and serializes the graph.
Each operation belongs to `BitPoly`.
-/
namespace MMN.RandomizedQuartic
namespace BitPolyAlgebra

/-! ## Unary bit counter and `outputBound` -/

/-- Count the number of `true` bits in `xs` as a unary list of `true`s. -/
def countTrue : List Bool → List Bool
  | [] => []
  | false :: xs => countTrue xs
  | true :: xs => true :: countTrue xs

theorem countTrue_length (xs : List Bool) : (countTrue xs).length = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [countTrue, List.count_cons, ih]

theorem countTrue_length_le (xs : List Bool) : (countTrue xs).length ≤ xs.length := by
  rw [countTrue_length]
  exact List.count_le_length

private theorem countTrue_eq_recBits (xs : List Bool) :
    recBits (fun _ : Fin 0 → List Bool => [])
      (fun w : Fin 2 → List Bool => w 1)
      (fun w : Fin 2 → List Bool => true :: w 1)
      xs ![] = countTrue xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change recBits _ _ _ bs ![] = countTrue bs
      exact ih
    | true =>
      change true :: recBits _ _ _ bs ![] = true :: countTrue bs
      rw [ih]

theorem countTrue_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyAlgebra.countTrue (f v)) := by
  have hcore : BitPoly (fun v : Fin 1 → List Bool => BitPolyAlgebra.countTrue (v 0)) := by
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => w 1)
          (fun w : Fin 2 → List Bool => true :: w 1)
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0))
        (BitPoly.proj 1) (BitPoly.cons true (BitPoly.proj 1))
      intro clock v
      have hv : v = ![] := Subsingleton.elim _ _
      subst hv
      rw [countTrue_eq_recBits]
      have h := countTrue_length_le clock
      simp only [pow_one, one_mul]
      omega
    refine hrec.of_eq fun v => ?_
    have hv : Fin.tail v = ![] := Subsingleton.elim _ _
    rw [hv, countTrue_eq_recBits]
  exact (BitPoly.comp1 hcore hf).of_eq fun _ => rfl

/-- Unary `outputBound k` matching `MMN.RandomizedQuartic.outputBound k_u.length`. -/
def outputBoundBits (k_u : List Bool) : List Bool :=
  match k_u with
  | [] => [true]
  | _ :: _ =>
    let k := k_u.length
    let c2 := k.choose 2
    List.replicate (2 * k + 2 * c2 * (2 * k * (k - 2) + c2)) true

theorem outputBoundBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyAlgebra.outputBoundBits (f v)) := by
  have hk : BitPoly (fun v => List.replicate (f v).length true) := BitPoly.replicateTrue hf
  have h2k : BitPoly (fun v => List.replicate (2 * (f v).length) true) := by
    refine (BitPoly.append hk hk).of_eq fun v => ?_
    rw [← List.replicate_add]; congr 1; omega
  have hc2 : BitPoly (fun v => List.replicate ((f v).length.choose 2) true) := BitPoly.unaryChoose2 hf
  have h2c2 : BitPoly (fun v => List.replicate (2 * (f v).length.choose 2) true) := by
    refine (BitPoly.append hc2 hc2).of_eq fun v => ?_
    rw [← List.replicate_add]; congr 1; omega
  have hksub2 : BitPoly (fun v => List.replicate ((f v).length - 2) true) := by
    refine (BitPoly.tail (BitPoly.tail hk)).of_eq fun v => ?_
    cases h : (f v).length with
    | zero => rfl
    | succ a =>
      cases a with
      | zero => rfl
      | succ b => simp [List.replicate_succ]
  have hterm1 : BitPoly (fun v => List.replicate (2 * (f v).length * ((f v).length - 2)) true) := by
    refine (BitPoly.unaryMul h2k hksub2).of_eq fun v => ?_
    simp [List.length_replicate]
  have hsum : BitPoly (fun v => List.replicate (2 * (f v).length * ((f v).length - 2) + (f v).length.choose 2) true) := by
    refine (BitPoly.append hterm1 hc2).of_eq fun v => ?_
    rw [← List.replicate_add]
  have hprod : BitPoly (fun v => List.replicate (2 * (f v).length.choose 2 * (2 * (f v).length * ((f v).length - 2) + (f v).length.choose 2)) true) := by
    refine (BitPoly.unaryMul h2c2 hsum).of_eq fun v => ?_
    simp [List.length_replicate]
  have hpos : BitPoly (fun v => List.replicate (2 * (f v).length + 2 * (f v).length.choose 2 * (2 * (f v).length * ((f v).length - 2) + (f v).length.choose 2)) true) := by
    refine (BitPoly.append h2k hprod).of_eq fun v => ?_
    rw [← List.replicate_add]
  refine (BitPoly.cond hf (BitPoly.const [true]) hpos hpos).of_eq fun v => ?_
  unfold BitPolyAlgebra.outputBoundBits
  cases f v with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-! ## Unary edge-stream validation and adjacency query -/

/-- Validate one unary edge pair `(a, b)` in stream `zs` with `a < v_u.length` and `b < v_u.length`,
returning `packPair ok rest`. -/
def stepEdgeValid (v_u st : List Bool) : List Bool :=
  let ok := unpackFst st
  let zs := unpackSnd st
  match ok with
  | true :: _ =>
    let a := readUnaryVal zs
    let r1 := readUnaryRest zs
    let b := readUnaryVal r1
    let r2 := readUnaryRest r1
    let ok' := boolAnd (boolAnd (readUnaryOk zs) (unaryLt a v_u))
                       (boolAnd (readUnaryOk r1) (unaryLt b v_u))
    packPair ok' r2
  | _ => packPair [] []

theorem stepEdgeValid_bitPoly {m : ℕ} {fv fs : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hs : BitPoly fs) :
    BitPoly (fun v => BitPolyAlgebra.stepEdgeValid (fv v) (fs v)) := by
  have hok := BitPoly.unpackFst hs
  have hzs := BitPoly.unpackSnd hs
  have ha := BitPoly.readUnaryVal hzs
  have hr1 := BitPoly.readUnaryRest hzs
  have hb := BitPoly.readUnaryVal hr1
  have hr2 := BitPoly.readUnaryRest hr1
  have hok' := BitPoly.boolAnd
    (BitPoly.boolAnd (BitPoly.readUnaryOk hzs) (BitPoly.unaryLt ha hv))
    (BitPoly.boolAnd (BitPoly.readUnaryOk hr1) (BitPoly.unaryLt hb hv))
  have htrue := BitPoly.packPair hok' hr2
  have hfalse := BitPoly.const (m := m) (packPair [] [])
  refine (BitPoly.cond hok hfalse hfalse htrue).of_eq fun v => ?_
  unfold BitPolyAlgebra.stepEdgeValid
  cases unpackFst (fs v) with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Validate `m_u.length` unary edge pairs in `zs`, all `< v_u.length`. -/
def scanUnaryEdgesState (v_u : List Bool) : List Bool → List Bool → List Bool
  | [], zs => packPair [true] zs
  | _ :: ms, zs => stepEdgeValid v_u (scanUnaryEdgesState v_u ms zs)

theorem scanUnaryEdgesState_snd_le (v_u m_u zs : List Bool) :
    (unpackSnd (scanUnaryEdgesState v_u m_u zs)).length ≤ zs.length := by
  induction m_u with
  | nil => simp [scanUnaryEdgesState]
  | cons _ ms ih =>
    unfold scanUnaryEdgesState stepEdgeValid
    cases unpackFst (scanUnaryEdgesState v_u ms zs) with
    | nil => simp
    | cons b bs =>
      cases b with
      | false => simp
      | true =>
        simp only [unpackSnd_packPair]
        have hr2 : (readUnaryRest (readUnaryRest (unpackSnd (scanUnaryEdgesState v_u ms zs)))).length ≤
            (unpackSnd (scanUnaryEdgesState v_u ms zs)).length := by
          unfold readUnaryRest; simp only [List.length_tail, List.length_drop]; omega
        exact hr2.trans ih

theorem scanUnaryEdgesState_fst_le (v_u m_u zs : List Bool) :
    (unpackFst (scanUnaryEdgesState v_u m_u zs)).length ≤ 1 := by
  induction m_u with
  | nil => simp [scanUnaryEdgesState]
  | cons _ ms _ =>
    unfold scanUnaryEdgesState stepEdgeValid
    cases unpackFst (scanUnaryEdgesState v_u ms zs) with
    | nil => simp
    | cons b bs =>
      cases b with
      | false => simp
      | true =>
        simp only [unpackFst_packPair]
        unfold boolAnd
        split <;> try simp
        split <;> simp

theorem scanUnaryEdgesState_length_le (v_u m_u zs : List Bool) :
    (scanUnaryEdgesState v_u m_u zs).length ≤ zs.length + 3 := by
  have h1 := scanUnaryEdgesState_fst_le v_u m_u zs
  have h2 := scanUnaryEdgesState_snd_le v_u m_u zs
  cases m_u with
  | nil => simp [scanUnaryEdgesState, packPair_length]; omega
  | cons _ ms =>
    unfold scanUnaryEdgesState stepEdgeValid
    cases h : unpackFst (scanUnaryEdgesState v_u ms zs) with
    | nil => simp [packPair_length]
    | cons b bs =>
      cases b with
      | false => simp [packPair_length]
      | true =>
        simp only [packPair_length]
        have hok : (boolAnd (boolAnd (readUnaryOk (unpackSnd (scanUnaryEdgesState v_u ms zs)))
            (unaryLt (readUnaryVal (unpackSnd (scanUnaryEdgesState v_u ms zs))) v_u))
            (boolAnd (readUnaryOk (readUnaryRest (unpackSnd (scanUnaryEdgesState v_u ms zs))))
            (unaryLt (readUnaryVal (readUnaryRest (unpackSnd (scanUnaryEdgesState v_u ms zs)))) v_u))).length ≤ 1 := by
          unfold boolAnd
          split <;> try simp
          split <;> simp
        have hr2 : (readUnaryRest (readUnaryRest (unpackSnd (scanUnaryEdgesState v_u ms zs)))).length ≤ zs.length := by
          have hstep : (readUnaryRest (readUnaryRest (unpackSnd (scanUnaryEdgesState v_u ms zs)))).length ≤
              (unpackSnd (scanUnaryEdgesState v_u ms zs)).length := by
            unfold readUnaryRest; simp only [List.length_tail, List.length_drop]; omega
          exact hstep.trans (scanUnaryEdgesState_snd_le v_u ms zs)
        omega

/-- Returns `[true]` iff `zs` contains `m_u.length` valid unary edge pairs `< v_u.length`. -/
def scanUnaryEdgesOk (v_u m_u zs : List Bool) : List Bool :=
  unpackFst (scanUnaryEdgesState v_u m_u zs)

theorem scanUnaryEdgesOk_bitPoly {m : ℕ} {fv fm fz : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun v => BitPolyAlgebra.scanUnaryEdgesOk (fv v) (fm v) (fz v)) := by
  have hbase : BitPoly (fun w : Fin 2 → List Bool => packPair [true] (w 1)) :=
    BitPoly.packPair (BitPoly.const [true]) (BitPoly.proj 1)
  have hstep : BitPoly (fun w : Fin 4 → List Bool => BitPolyAlgebra.stepEdgeValid (w 2) (w 1)) :=
    stepEdgeValid_bitPoly (BitPoly.proj 2) (BitPoly.proj 1)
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
    have hlen := scanUnaryEdgesState_length_le (env 0) clock (env 1)
    have h1 : (env 1).length ≤ tupleLen env := length_le_tupleLen env 1
    simp only [pow_one]
    omega
  have hcore : BitPoly (fun v : Fin 3 → List Bool => BitPolyAlgebra.scanUnaryEdgesOk (v 1) (v 0) (v 2)) := by
    refine (BitPoly.unpackFst hrec).of_eq fun v => ?_
    congr 1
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

/-! ## Unary edge-stream adjacency check -/

/-- One step of scanning unary edge pairs `(a, b)` for adjacency between `x_u` and `y_u`. -/
def stepAdjScan (x_u y_u st : List Bool) : List Bool :=
  let found := unpackFst st
  let zs := unpackSnd st
  let a := readUnaryVal zs
  let r1 := readUnaryRest zs
  let b := readUnaryVal r1
  let r2 := readUnaryRest r1
  let hit := boolOr (boolAnd (unaryEq a x_u) (unaryEq b y_u))
                    (boolAnd (unaryEq a y_u) (unaryEq b x_u))
  packPair (boolOr found hit) r2

theorem stepAdjScan_bitPoly {m : ℕ} {fx fy fs : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) (hs : BitPoly fs) :
    BitPoly (fun v => BitPolyAlgebra.stepAdjScan (fx v) (fy v) (fs v)) := by
  have hfound := BitPoly.unpackFst hs
  have hzs := BitPoly.unpackSnd hs
  have ha := BitPoly.readUnaryVal hzs
  have hr1 := BitPoly.readUnaryRest hzs
  have hb := BitPoly.readUnaryVal hr1
  have hr2 := BitPoly.readUnaryRest hr1
  have hhit := BitPoly.boolOr
    (BitPoly.boolAnd (BitPoly.unaryEq ha hx) (BitPoly.unaryEq hb hy))
    (BitPoly.boolAnd (BitPoly.unaryEq ha hy) (BitPoly.unaryEq hb hx))
  exact BitPoly.packPair (BitPoly.boolOr hfound hhit) hr2

def adjScanState (x_u y_u : List Bool) : List Bool → List Bool → List Bool
  | [], zs => packPair [] zs
  | _ :: ms, zs => stepAdjScan x_u y_u (adjScanState x_u y_u ms zs)

private theorem adjScanState_snd_le (x_u y_u m_u zs : List Bool) :
    (unpackSnd (adjScanState x_u y_u m_u zs)).length ≤ zs.length := by
  induction m_u with
  | nil => simp [adjScanState]
  | cons _ ms ih =>
    unfold adjScanState stepAdjScan
    simp only [unpackSnd_packPair]
    have hr2 : (readUnaryRest (readUnaryRest (unpackSnd (adjScanState x_u y_u ms zs)))).length ≤
        (unpackSnd (adjScanState x_u y_u ms zs)).length := by
      unfold readUnaryRest; simp only [List.length_tail, List.length_drop]; omega
    exact hr2.trans ih

private theorem adjScanState_length_le (x_u y_u m_u zs : List Bool) :
    (adjScanState x_u y_u m_u zs).length ≤ zs.length + 3 := by
  cases m_u with
  | nil => simp [adjScanState, packPair_length]; omega
  | cons _ ms =>
    unfold adjScanState stepAdjScan
    simp only [packPair_length]
    have h1 : (boolOr (unpackFst (adjScanState x_u y_u ms zs))
        (boolOr (boolAnd (unaryEq (readUnaryVal (unpackSnd (adjScanState x_u y_u ms zs))) x_u)
          (unaryEq (readUnaryVal (readUnaryRest (unpackSnd (adjScanState x_u y_u ms zs)))) y_u))
          (boolAnd (unaryEq (readUnaryVal (unpackSnd (adjScanState x_u y_u ms zs))) y_u)
          (unaryEq (readUnaryVal (readUnaryRest (unpackSnd (adjScanState x_u y_u ms zs)))) x_u)))).length ≤ 1 := by
      unfold boolOr
      split <;> try simp
      split <;> simp
    have h2 : (readUnaryRest (readUnaryRest (unpackSnd (adjScanState x_u y_u ms zs)))).length ≤ zs.length := by
      have hstep : (readUnaryRest (readUnaryRest (unpackSnd (adjScanState x_u y_u ms zs)))).length ≤
          (unpackSnd (adjScanState x_u y_u ms zs)).length := by
        unfold readUnaryRest; simp only [List.length_tail, List.length_drop]; omega
      exact hstep.trans (adjScanState_snd_le x_u y_u ms zs)
    omega

/-- Returns `[true]` iff `x_u.length ≠ y_u.length` and `{x, y}` appears among the first
`m_u.length` unary edge pairs of `zs`. -/
def edgeStreamAdjBit (m_u zs x_u y_u : List Bool) : List Bool :=
  boolAnd (boolNot (unaryEq x_u y_u)) (unpackFst (adjScanState x_u y_u m_u zs))

theorem edgeStreamAdjBit_bitPoly {m : ℕ} {fm fz fx fy : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hz : BitPoly fz) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => BitPolyAlgebra.edgeStreamAdjBit (fm v) (fz v) (fx v) (fy v)) := by
  have hbase : BitPoly (fun w : Fin 3 → List Bool => packPair [] (w 0)) :=
    BitPoly.packPair (BitPoly.nil (m := 3)) (BitPoly.proj 0)
  have hstep : BitPoly (fun w : Fin 5 → List Bool => BitPolyAlgebra.stepAdjScan (w 3) (w 4) (w 1)) :=
    stepAdjScan_bitPoly (BitPoly.proj 3) (BitPoly.proj 4) (BitPoly.proj 1)
  have hrec : BitPoly (fun v : Fin 4 → List Bool =>
      recBits (fun w : Fin 3 → List Bool => packPair [] (w 0))
        (fun w : Fin 5 → List Bool => BitPolyAlgebra.stepAdjScan (w 3) (w 4) (w 1))
        (fun w : Fin 5 → List Bool => BitPolyAlgebra.stepAdjScan (w 3) (w 4) (w 1))
        (v 0) (Fin.tail v)) := by
    apply BitPoly.boundedRec 4 1 hbase hstep hstep
    intro clock env
    have hEq : recBits (fun w : Fin 3 → List Bool => packPair [] (w 0))
        (fun w : Fin 5 → List Bool => BitPolyAlgebra.stepAdjScan (w 3) (w 4) (w 1))
        (fun w : Fin 5 → List Bool => BitPolyAlgebra.stepAdjScan (w 3) (w 4) (w 1))
        clock env = adjScanState (env 1) (env 2) clock (env 0) := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change BitPolyAlgebra.stepAdjScan (env 1) (env 2) (recBits _ _ _ cs env) = _
           rw [ih, adjScanState])
    rw [hEq]
    have hlen := adjScanState_length_le (env 1) (env 2) clock (env 0)
    have h0 : (env 0).length ≤ tupleLen env := length_le_tupleLen env 0
    simp only [pow_one]
    omega
  have hscan : BitPoly (fun v : Fin 4 → List Bool => unpackFst (adjScanState (v 2) (v 3) (v 0) (v 1))) := by
    refine (BitPoly.unpackFst hrec).of_eq fun v => ?_
    congr 1
    generalize v 0 = clock
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;>
        (change BitPolyAlgebra.stepAdjScan (v 2) (v 3) (recBits _ _ _ cs (Fin.tail v)) = _
         rw [ih, adjScanState])
  have hcore : BitPoly (fun v : Fin 4 → List Bool =>
      BitPolyAlgebra.edgeStreamAdjBit (v 0) (v 1) (v 2) (v 3)) :=
    BitPoly.boolAnd (BitPoly.boolNot (BitPoly.unaryEq (BitPoly.proj (m := 4) 2) (BitPoly.proj (m := 4) 3))) hscan
  refine (BitPoly.comp hcore (hs := fun (i : Fin 4) v => match i with | 0 => fm v | 1 => fz v | 2 => fx v | 3 => fy v) ?_).of_eq fun v => ?_
  · intro i; fin_cases i
    · exact hm
    · exact hz
    · exact hx
    · exact hy
  · rfl

/-! ## Generic `BitPoly` flat matrix builder (2D table of bits) -/

/-- Build a length-`cols.length` bitvector `[pred 0, pred 1, ..., pred (cols.length - 1)]`
by reversing the accumulation from `recBits`. -/
def buildRowAux (pred : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | _ :: cs => pred cs :: buildRowAux pred cs

theorem buildRowAux_length (pred : List Bool → Bool) (cols : List Bool) :
    (buildRowAux pred cols).length = cols.length := by
  induction cols with
  | nil => rfl
  | cons _ cs ih => simp [buildRowAux, ih]

/-- Build `[pred 0, ..., pred (cols.length - 1)]` in ascending index order. -/
def buildRow (pred : List Bool → Bool) (cols : List Bool) : List Bool :=
  (buildRowAux pred cols).reverse

theorem buildRow_length (pred : List Bool → Bool) (cols : List Bool) :
    (buildRow pred cols).length = cols.length := by
  simp [buildRow, buildRowAux_length]

theorem buildRow_bitPoly {m : ℕ}
    {fpred : (Fin (m + 1) → List Bool) → List Bool}
    {fcols : (Fin m → List Bool) → List Bool}
    (hpred : BitPoly fpred) (hcols : BitPoly fcols) :
    BitPoly (fun v =>
      BitPolyAlgebra.buildRow (fun i_u => match fpred (Fin.cons i_u v) with | true :: _ => true | _ => false) (fcols v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
      | true :: _ => true :: w 1
      | _ => false :: w 1) := by
    have hp : BitPoly (fun w : Fin (m + 2) → List Bool => fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hpred (hs := fun i w => match i with
        | ⟨0, _⟩ => w 0
        | ⟨j + 1, hj⟩ => w ⟨j + 2, by omega⟩) ?_).of_eq fun w => ?_
      · intro i
        cases i using Fin.cases with
        | zero => exact BitPoly.proj 0
        | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
      · congr 1; funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
    refine (BitPoly.cond hp (BitPoly.cons false (BitPoly.proj 1))
      (BitPoly.cons false (BitPoly.proj 1)) (BitPoly.cons true (BitPoly.proj 1))).of_eq fun w => ?_
    cases fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := m)) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        clock env = buildRowAux (fun i_u => match fpred (Fin.cons i_u env) with | true :: _ => true | _ => false) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change (match fpred (Fin.cons cs env) with | true :: _ => true :: recBits _ _ _ cs env | _ => false :: recBits _ _ _ cs env) = _
           rw [ih]; dsimp only [buildRowAux]; cases fpred (Fin.cons cs env) with
           | nil => rfl
           | cons c _ => cases c <;> rfl)
    rw [hEq, buildRowAux_length]
    simp only [pow_one, one_mul]; omega
  have hcomp := BitPoly.reverse (BitPoly.comp hrec (hs := fun i (v : Fin m → List Bool) => (Fin.cons (fcols v) v : Fin (m + 1) → List Bool) i) (fun i => by
      cases i using Fin.cases with
      | zero => exact hcols
      | succ j => exact BitPoly.proj j))
  refine hcomp.of_eq fun v => ?_
  unfold BitPolyAlgebra.buildRow
  congr 1
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize fcols v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change (match fpred (Fin.cons cs v) with | true :: _ => true :: recBits _ _ _ cs v | _ => false :: recBits _ _ _ cs v) = _
       rw [ih]; dsimp only [buildRowAux]; cases fpred (Fin.cons cs v) with
       | nil => rfl
       | cons c _ => cases c <;> rfl)

/-- Concatenate row-valued functions `rowFn 0 ++ rowFn 1 ++ ... ++ rowFn (rows.length - 1)`. -/
def concatRows (rowFn : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | _ :: cs => concatRows rowFn cs ++ rowFn cs

theorem concatRows_length_le (rowFn : List Bool → List Bool) (rows : List Bool) (B : ℕ)
    (hB : ∀ c, c.length ≤ rows.length → (rowFn c).length ≤ B) :
    (concatRows rowFn rows).length ≤ rows.length * B := by
  induction rows with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    rw [concatRows, List.length_append]
    have h1 := ih (fun c hc => hB c (Nat.le_succ_of_le hc))
    have h2 := hB cs (Nat.le_succ _)
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem concatRows_bitPoly {m : ℕ}
    {frow : (Fin (m + 1) → List Bool) → List Bool}
    {frows : (Fin m → List Bool) → List Bool}
    (hrow : BitPoly frow) (hrows : BitPoly frows) :
    BitPoly (fun v => BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u v)) (frows v)) := by
  obtain ⟨Cr, Dr, hrlen⟩ := BitPoly.length_poly hrow
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
    have hr : BitPoly (fun w : Fin (m + 2) → List Bool => frow (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hrow (hs := fun i w => match i with
        | ⟨0, _⟩ => w 0
        | ⟨j + 1, hj⟩ => w ⟨j + 2, by omega⟩) ?_).of_eq fun w => ?_
      · intro i
        cases i using Fin.cases with
        | zero => exact BitPoly.proj 0
        | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
      · congr 1; funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
    exact BitPoly.append (BitPoly.proj 1) hr
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec Cr (Dr + 1) (BitPoly.nil (m := m)) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        clock env = BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u env)) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change recBits _ _ _ cs env ++ frow (Fin.cons cs env) = _
           rw [ih, BitPolyAlgebra.concatRows])
    rw [hEq]
    let B := Cr * (clock.length + tupleLen env + 1) ^ Dr
    have hB : ∀ c, c.length ≤ clock.length → (frow (Fin.cons c env)).length ≤ B := by
      intro c hc
      have h1 := hrlen (Fin.cons c env)
      have ht : tupleLen (Fin.cons c env) = c.length + tupleLen env := tupleLen_cons c env
      rw [ht] at h1
      exact h1.trans (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_left (by omega) Dr))
    have hcat := concatRows_length_le (fun i_u => frow (Fin.cons i_u env)) clock B hB
    calc
      (BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u env)) clock).length
          ≤ clock.length * B := hcat
      _ ≤ (clock.length + tupleLen env + 1) * (Cr * (clock.length + tupleLen env + 1) ^ Dr) :=
        Nat.mul_le_mul (by omega) le_rfl
      _ = Cr * (clock.length + tupleLen env + 1) ^ (Dr + 1) := by rw [pow_succ]; ring
  have hcomp := BitPoly.comp hrec (hs := fun i (v : Fin m → List Bool) => (Fin.cons (frows v) v : Fin (m + 1) → List Bool) i) (fun i => by
      cases i using Fin.cases with
      | zero => exact hrows
      | succ j => exact BitPoly.proj j)
  refine hcomp.of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize frows v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change recBits _ _ _ cs v ++ frow (Fin.cons cs v) = _
       rw [ih, BitPolyAlgebra.concatRows])

/-! ## Flat adjacency matrix construction, leaf-flip update, and canonical serialization -/

/-- Build the flat `(v.length * v.length)` adjacency bitvector from a unary edge stream. -/
def buildAdjMatrix (v_u m_u zs : List Bool) : List Bool :=
  concatRows (fun x_u =>
    buildRow (fun y_u => match edgeStreamAdjBit m_u zs x_u y_u with | true :: _ => true | _ => false) v_u) v_u

theorem buildAdjMatrix_bitPoly {m : ℕ} {fv fm fz : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hm : BitPoly fm) (hz : BitPoly fz) :
    BitPoly (fun v => BitPolyAlgebra.buildAdjMatrix (fv v) (fm v) (fz v)) := by
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyAlgebra.buildRow (fun y_u =>
        match BitPolyAlgebra.edgeStreamAdjBit (fm (Fin.tail u)) (fz (Fin.tail u)) (u 0) y_u with
        | true :: _ => true | _ => false) (fv (Fin.tail u))) := by
    have hpred : BitPoly (fun w : Fin (m + 2) → List Bool =>
        BitPolyAlgebra.edgeStreamAdjBit (fm (Fin.tail (Fin.tail w))) (fz (Fin.tail (Fin.tail w)))
          (w 1) (w 0)) := by
      have hm' : BitPoly (fun w : Fin (m + 2) → List Bool => fm (Fin.tail (Fin.tail w))) :=
        BitPoly.comp hm (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun j => BitPoly.proj _)
      have hz' : BitPoly (fun w : Fin (m + 2) → List Bool => fz (Fin.tail (Fin.tail w))) :=
        BitPoly.comp hz (hs := fun j w => w ⟨j.val + 2, by omega⟩) (fun j => BitPoly.proj _)
      exact edgeStreamAdjBit_bitPoly hm' hz' (BitPoly.proj 1) (BitPoly.proj 0)
    have hv' : BitPoly (fun u : Fin (m + 1) → List Bool => fv (Fin.tail u)) :=
      BitPoly.comp hv (hs := fun j u => u j.succ) (fun j => BitPoly.proj _)
    exact buildRow_bitPoly hpred hv'
  exact concatRows_bitPoly hrow hv

/-- Leaf-flip adjacency lookup on flat `(k + n) × (k + n)` adjacency matrix `adj`:
computes `leafAdjacency G t (leafRelabel t x) (leafRelabel t y)` where `x, y < k + n + 1`. -/
def leafAdjBit (k_u n_u t_u adj x_u y_u : List Bool) : List Bool :=
  let v_old := k_u ++ n_u
  let isXnone := unaryEq x_u t_u
  let isYnone := unaryEq y_u t_u
  let mapIdx (z : List Bool) : List Bool :=
    match unaryEq z k_u with
    | true :: _ => t_u
    | _ =>
      match unaryLt k_u z with
      | true :: _ => z.tail
      | _ => z
  let mx := mapIdx x_u
  let my := mapIdx y_u
  match isXnone with
  | true :: _ =>
    match isYnone with
    | true :: _ => []
    | _ => unaryEq my t_u
  | _ =>
    match isYnone with
    | true :: _ => unaryEq mx t_u
    | _ => nthBit adj (List.replicate (mx.length * v_old.length) true ++ my)

theorem leafAdjBit_bitPoly {m : ℕ}
    {fk fn ft fa fx fy : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ht : BitPoly ft)
    (ha : BitPoly fa) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => BitPolyAlgebra.leafAdjBit (fk v) (fn v) (ft v) (fa v) (fx v) (fy v)) := by
  have hv_old := BitPoly.append hk hn
  have hisX := BitPoly.unaryEq hx ht
  have hisY := BitPoly.unaryEq hy ht
  have mkMap : ∀ {fz : (Fin m → List Bool) → List Bool}, BitPoly fz →
      BitPoly (fun v =>
        match unaryEq (fz v) (fk v) with
        | true :: _ => ft v
        | _ => match unaryLt (fk v) (fz v) with | true :: _ => (fz v).tail | _ => fz v) := by
    intro fz hz
    have hinner := BitPoly.cond (BitPoly.unaryLt hk hz) hz hz (BitPoly.tail hz)
    refine (BitPoly.cond (BitPoly.unaryEq hz hk) hinner hinner ht).of_eq fun v => ?_
    cases unaryEq (fz v) (fk v) with
    | nil =>
      cases unaryLt (fk v) (fz v) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    | cons b _ =>
      cases b with
      | true => rfl
      | false =>
        cases unaryLt (fk v) (fz v) with
        | nil => rfl
        | cons c _ => cases c <;> rfl
  have hmx := mkMap hx
  have hmy := mkMap hy
  have hidx := BitPoly.append (BitPoly.unaryMul hmx hv_old) hmy
  have hlookup := BitPoly.nthBit ha hidx
  have hXtrue := BitPoly.cond hisY (BitPoly.unaryEq hmy ht) (BitPoly.unaryEq hmy ht) (BitPoly.nil (m := m))
  have hXfalse := BitPoly.cond hisY hlookup hlookup (BitPoly.unaryEq hmx ht)
  refine (BitPoly.cond hisX hXfalse hXfalse hXtrue).of_eq fun v => ?_
  unfold BitPolyAlgebra.leafAdjBit
  dsimp only
  cases unaryEq (fx v) (ft v) with
  | nil =>
    cases unaryEq (fy v) (ft v) with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  | cons b _ =>
    cases b with
    | false =>
      cases unaryEq (fy v) (ft v) with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    | true =>
      cases unaryEq (fy v) (ft v) with
      | nil => rfl
      | cons c _ => cases c <;> rfl

/-- Single-terminal leaf flip on flat adjacency state `packPair n_u adj`, returning
`packPair (true :: n_u) adj'`. -/
def flipAdjStep (k_u t_u st : List Bool) : List Bool :=
  let n_u := unpackFst st
  let adj := unpackSnd st
  let v_new := true :: (k_u ++ n_u)
  let adj' := concatRows (fun x_u =>
    buildRow (fun y_u => match leafAdjBit k_u n_u t_u adj x_u y_u with | true :: _ => true | _ => false) v_new) v_new
  packPair (true :: n_u) adj'

theorem flipAdjStep_fst (k_u t_u st : List Bool) :
    unpackFst (flipAdjStep k_u t_u st) = true :: unpackFst st := by
  simp [flipAdjStep]

theorem flipAdjStep_snd_length (k_u t_u st : List Bool) :
    (unpackSnd (flipAdjStep k_u t_u st)).length = (k_u.length + (unpackFst st).length + 1) * (k_u.length + (unpackFst st).length + 1) := by
  simp only [flipAdjStep, unpackSnd_packPair]
  have hlen : ∀ (rowFn : List Bool → List Bool) (rows : List Bool) (B : ℕ),
      (∀ c, (rowFn c).length = B) → (concatRows rowFn rows).length = rows.length * B := by
    intro rowFn rows B hB
    induction rows with
    | nil => simp [concatRows]
    | cons _ cs ih =>
      rw [concatRows, List.length_append, ih, hB]
      simp only [List.length_cons, Nat.succ_mul]
  rw [hlen _ _ (k_u.length + (unpackFst st).length + 1)]
  · simp
  · intro c; rw [buildRow_length]; simp

theorem flipAdjStep_bitPoly {m : ℕ} {fk ft fs : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (ht : BitPoly ft) (hs : BitPoly fs) :
    BitPoly (fun v => BitPolyAlgebra.flipAdjStep (fk v) (ft v) (fs v)) := by
  have hn := BitPoly.unpackFst hs
  have hadj := BitPoly.unpackSnd hs
  have hv_new := BitPoly.cons true (BitPoly.append hk hn)
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyAlgebra.buildRow (fun y_u =>
        match BitPolyAlgebra.leafAdjBit (fk (Fin.tail u)) (unpackFst (fs (Fin.tail u)))
          (ft (Fin.tail u)) (unpackSnd (fs (Fin.tail u))) (u 0) y_u with
        | true :: _ => true | _ => false) (true :: (fk (Fin.tail u) ++ unpackFst (fs (Fin.tail u))))) := by
    have hpred : BitPoly (fun w : Fin (m + 2) → List Bool =>
        BitPolyAlgebra.leafAdjBit (fk (Fin.tail (Fin.tail w))) (unpackFst (fs (Fin.tail (Fin.tail w))))
          (ft (Fin.tail (Fin.tail w))) (unpackSnd (fs (Fin.tail (Fin.tail w)))) (w 1) (w 0)) := by
      have hk' : BitPoly (fun w : Fin (m + 2) → List Bool => fk (Fin.tail (Fin.tail w))) :=
        BitPoly.comp hk (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      have hn' : BitPoly (fun w : Fin (m + 2) → List Bool => unpackFst (fs (Fin.tail (Fin.tail w)))) :=
        BitPoly.comp hn (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      have ht' : BitPoly (fun w : Fin (m + 2) → List Bool => ft (Fin.tail (Fin.tail w))) :=
        BitPoly.comp ht (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      have ha' : BitPoly (fun w : Fin (m + 2) → List Bool => unpackSnd (fs (Fin.tail (Fin.tail w)))) :=
        BitPoly.comp hadj (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      exact leafAdjBit_bitPoly hk' hn' ht' ha' (BitPoly.proj 1) (BitPoly.proj 0)
    have hv' := BitPoly.comp hv_new (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)
    exact buildRow_bitPoly hpred hv'
  exact BitPoly.packPair (BitPoly.cons true hn) (concatRows_bitPoly hrow hv_new)

/-- Iterate terminal leaf flips in descending order `t = k-1, k-2, ..., 0`
(matching `flipEdgeListLabels G Y.sort`, which applies the largest element first!). -/
def flipAdjLoop (k_u flipBits initSt : List Bool) : List Bool → List Bool
  | [] => initSt
  | _ :: cs =>
    let st := flipAdjLoop k_u flipBits initSt cs
    let t_u := k_u.drop (cs.length + 1)
    match nthBit flipBits t_u with
    | true :: _ => flipAdjStep k_u t_u st
    | _ => st

theorem flipAdjLoop_bounds (k_u flipBits initSt clock : List Bool) :
    (unpackFst (flipAdjLoop k_u flipBits initSt clock)).length ≤
      (unpackFst initSt).length + clock.length ∧
    (unpackSnd (flipAdjLoop k_u flipBits initSt clock)).length ≤
      max (unpackSnd initSt).length
        ((k_u.length + (unpackFst initSt).length + clock.length) *
         (k_u.length + (unpackFst initSt).length + clock.length)) := by
  induction clock with
  | nil => simp [flipAdjLoop]
  | cons _ cs ih =>
    rcases ih with ⟨h1, h2⟩
    dsimp only [flipAdjLoop]
    cases nthBit flipBits (k_u.drop (cs.length + 1)) with
    | nil =>
      refine ⟨by simp only [List.length_cons]; omega, h2.trans (max_le_max_left _ ?_)⟩
      exact Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    | cons b _ =>
      cases b with
      | false =>
        refine ⟨by simp only [List.length_cons]; omega, h2.trans (max_le_max_left _ ?_)⟩
        exact Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      | true =>
        rw [flipAdjStep_fst, flipAdjStep_snd_length]
        refine ⟨by simp only [List.length_cons]; omega, le_max_of_le_right ?_⟩
        exact Nat.mul_le_mul (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)

theorem flipAdjLoop_bitPoly {m : ℕ} {fk ffl fst fcl : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hfl : BitPoly ffl) (hst : BitPoly fst) (hcl : BitPoly fcl) :
    BitPoly (fun v => BitPolyAlgebra.flipAdjLoop (fk v) (ffl v) (fst v) (fcl v)) := by
  have hstep : BitPoly (fun w : Fin 5 → List Bool =>
      let t_u := (w 2).drop ((w 0).length + 1)
      match nthBit (w 3) t_u with
      | true :: _ => BitPolyAlgebra.flipAdjStep (w 2) t_u (w 1)
      | _ => w 1) := by
    have ht : BitPoly (fun w : Fin 5 → List Bool => (w 2).drop ((w 0).length + 1)) :=
      BitPoly.drop (BitPoly.cons true (BitPoly.proj 0)) (BitPoly.proj 2)
    have hcond := BitPoly.nthBit (BitPoly.proj 3) ht
    have htrue := flipAdjStep_bitPoly (BitPoly.proj 2) ht (BitPoly.proj 1)
    refine (BitPoly.cond hcond (BitPoly.proj 1) (BitPoly.proj 1) htrue).of_eq fun w => ?_
    dsimp only
    cases nthBit (w 3) ((w 2).drop ((w 0).length + 1)) with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  have hrec : BitPoly (fun v : Fin 4 → List Bool =>
      recBits (fun env : Fin 3 → List Bool => env 2)
        (fun w : Fin 5 → List Bool =>
          let t_u := (w 2).drop ((w 0).length + 1)
          match nthBit (w 3) t_u with
          | true :: _ => BitPolyAlgebra.flipAdjStep (w 2) t_u (w 1)
          | _ => w 1)
        (fun w : Fin 5 → List Bool =>
          let t_u := (w 2).drop ((w 0).length + 1)
          match nthBit (w 3) t_u with
          | true :: _ => BitPolyAlgebra.flipAdjStep (w 2) t_u (w 1)
          | _ => w 1)
        (v 0) (Fin.tail v)) := by
    apply BitPoly.boundedRec 5 2 (BitPoly.proj 2) hstep hstep
    intro clock env
    have hEq : recBits (fun env : Fin 3 → List Bool => env 2)
        (fun w : Fin 5 → List Bool =>
          let t_u := (w 2).drop ((w 0).length + 1)
          match nthBit (w 3) t_u with
          | true :: _ => BitPolyAlgebra.flipAdjStep (w 2) t_u (w 1)
          | _ => w 1)
        (fun w : Fin 5 → List Bool =>
          let t_u := (w 2).drop ((w 0).length + 1)
          match nthBit (w 3) t_u with
          | true :: _ => BitPolyAlgebra.flipAdjStep (w 2) t_u (w 1)
          | _ => w 1)
        clock env = BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change (match nthBit (env 1) ((env 0).drop (cs.length + 1)) with
            | true :: _ => BitPolyAlgebra.flipAdjStep (env 0) ((env 0).drop (cs.length + 1)) (recBits _ _ _ cs env)
            | _ => recBits _ _ _ cs env) = _
           rw [ih, BitPolyAlgebra.flipAdjLoop])
    rw [hEq]
    rcases flipAdjLoop_bounds (env 0) (env 1) (env 2) clock with ⟨hfst, hsnd⟩
    -- An empty clock returns `env 2`; a nonempty clock returns `env 2` or a `packPair`.
    have hlen_all : ∀ cl,
        (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cl).length ≤
          5 * (cl.length + tupleLen env + 1) ^ 2 := by
      intro cl
      induction cl with
      | nil =>
        have h2 : (env 2).length ≤ tupleLen env := length_le_tupleLen env 2
        have hsq : tupleLen env + 1 ≤ (tupleLen env + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        simp only [BitPolyAlgebra.flipAdjLoop, List.length_nil, zero_add]
        omega
      | cons _ cs ihc =>
        dsimp only [BitPolyAlgebra.flipAdjLoop]
        cases nthBit (env 1) ((env 0).drop (cs.length + 1)) with
        | nil =>
          exact ihc.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
        | cons b _ =>
          cases b with
          | false =>
            exact ihc.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
          | true =>
            rcases flipAdjLoop_bounds (env 0) (env 1) (env 2) cs with ⟨hf1, _⟩
            have hfst2 : (unpackFst (env 2)).length ≤ (env 2).length := by
              unfold unpackFst; simp only [List.length_take, List.length_drop]; omega
            have h0 : (env 0).length ≤ tupleLen env := length_le_tupleLen env 0
            have h2 : (env 2).length ≤ tupleLen env := length_le_tupleLen env 2
            simp only [BitPolyAlgebra.flipAdjStep, packPair_length]
            have hrowlen : (concatRows (fun x_u => buildRow (fun y_u =>
                match leafAdjBit (env 0) (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs))
                  ((env 0).drop (cs.length + 1)) (unpackSnd (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)) x_u y_u with
                | true :: _ => true | _ => false)
                (true :: (env 0 ++ unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs))))
                (true :: (env 0 ++ unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)))).length ≤
                ((env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1) *
                ((env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1) := by
              have hc := concatRows_length_le
                (fun x_u => buildRow (fun y_u =>
                  match leafAdjBit (env 0) (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs))
                    ((env 0).drop (cs.length + 1)) (unpackSnd (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)) x_u y_u with
                  | true :: _ => true | _ => false)
                  (true :: (env 0 ++ unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs))))
                (true :: (env 0 ++ unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)))
                ((env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1)
                (fun _ _ => by rw [buildRow_length]; simp)
              simpa [List.length_cons, List.length_append] using hc
            let U := (cs.length + 1) + tupleLen env + 1
            have hsum : (env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1 ≤ 2 * U := by
              dsimp [U]; omega
            have hsq : ((env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1) *
                ((env 0).length + (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1) ≤ 4 * U ^ 2 := by
              calc
                _ ≤ (2 * U) * (2 * U) := Nat.mul_le_mul hsum hsum
                _ = 4 * U ^ 2 := by ring
            have hlin : 2 * ((unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1) + 1 ≤ U ^ 2 := by
              have hU1 : 2 ≤ U := by dsimp [U]; omega
              have hleU : (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length + 1 ≤ U := by dsimp [U]; omega
              have h3 : 3 * U ≤ U ^ 2 ∨ U = 2 := by
                by_cases hU3 : 3 ≤ U
                · left; rw [sq]; exact Nat.mul_le_mul_right U hU3
                · right; omega
              rcases h3 with h3 | hU2
              · omega
              · have hzero : (unpackFst (BitPolyAlgebra.flipAdjLoop (env 0) (env 1) (env 2) cs)).length = 0 := by
                  have : cs.length = 0 ∧ tupleLen env = 0 := by dsimp [U] at hU2; omega
                  omega
                rw [hzero, hU2]; decide
            simp only [List.length_cons]
            have hUeq : (cs.length + 1 + tupleLen env + 1) = U := rfl
            rw [hUeq]
            omega
    exact hlen_all clock
  have hcomp := BitPoly.comp hrec (hs := fun (i : Fin 4) v => match i with | 0 => fcl v | 1 => fk v | 2 => ffl v | 3 => fst v) (fun i => by
    fin_cases i
    · exact hcl
    · exact hk
    · exact hfl
    · exact hst)
  refine hcomp.of_eq fun v => ?_
  have htail : Fin.tail (fun i : Fin 4 => match i with | 0 => fcl v | 1 => fk v | 2 => ffl v | 3 => fst v) =
      ![fk v, ffl v, fst v] := by
    funext j; fin_cases j <;> rfl
  rw [htail]
  generalize fcl v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change (match nthBit (ffl v) ((fk v).drop (cs.length + 1)) with
        | true :: _ => BitPolyAlgebra.flipAdjStep (fk v) ((fk v).drop (cs.length + 1)) (recBits _ _ _ cs ![fk v, ffl v, fst v])
        | _ => recBits _ _ _ cs ![fk v, ffl v, fst v]) = _
       rw [ih, BitPolyAlgebra.flipAdjLoop])

/-- Serialize `(k_u, n_u, adj)` in exact `encodeGraphOutput (some H)` format. -/
def serializeAdjGraph (k_u n_u adj : List Bool) : List Bool :=
  let v_u := k_u ++ n_u
  let edgeBits := concatRows (fun x_u =>
    concatRows (fun y_u =>
      match nthBit adj (List.replicate (x_u.length * v_u.length) true ++ y_u) with
      | true :: _ => encodeUnaryNatBits x_u ++ encodeUnaryNatBits y_u
      | _ => []) v_u) v_u
  true :: (encodeUnaryNatBits k_u ++ encodeUnaryNatBits n_u ++
    encodeUnaryNatBits (countTrue adj) ++ edgeBits)

theorem serializeAdjGraph_bitPoly {m : ℕ} {fk fn fa : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hn : BitPoly fn) (ha : BitPoly fa) :
    BitPoly (fun v => BitPolyAlgebra.serializeAdjGraph (fk v) (fn v) (fa v)) := by
  have hv_u := BitPoly.append hk hn
  have hinner : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyAlgebra.concatRows (fun y_u =>
        match nthBit (fa (Fin.tail u))
            (List.replicate ((u 0).length * (fk (Fin.tail u) ++ fn (Fin.tail u)).length) true ++ y_u) with
        | true :: _ => encodeUnaryNatBits (u 0) ++ encodeUnaryNatBits y_u
        | _ => []) (fk (Fin.tail u) ++ fn (Fin.tail u))) := by
    have hcell : BitPoly (fun w : Fin (m + 2) → List Bool =>
        match nthBit (fa (Fin.tail (Fin.tail w)))
            (List.replicate ((w 1).length * (fk (Fin.tail (Fin.tail w)) ++ fn (Fin.tail (Fin.tail w))).length) true ++ w 0) with
        | true :: _ => encodeUnaryNatBits (w 1) ++ encodeUnaryNatBits (w 0)
        | _ => []) := by
      have ha' : BitPoly (fun w : Fin (m + 2) → List Bool => fa (Fin.tail (Fin.tail w))) :=
        BitPoly.comp ha (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      have hv' : BitPoly (fun w : Fin (m + 2) → List Bool => fk (Fin.tail (Fin.tail w)) ++ fn (Fin.tail (Fin.tail w))) :=
        BitPoly.comp hv_u (hs := fun j (w : Fin (m + 2) → List Bool) => w ⟨j.val + 2, by omega⟩) (fun _ => BitPoly.proj _)
      have hidx := BitPoly.append (BitPoly.unaryMul (BitPoly.proj (m := m + 2) 1) hv') (BitPoly.proj (m := m + 2) 0)
      have hbit := BitPoly.nthBit ha' hidx
      have hemit := BitPoly.append (BitPoly.encodeUnaryNatBits (BitPoly.proj (m := m + 2) 1))
        (BitPoly.encodeUnaryNatBits (BitPoly.proj (m := m + 2) 0))
      refine (BitPoly.cond hbit (BitPoly.nil (m := m + 2)) (BitPoly.nil (m := m + 2)) hemit).of_eq fun w => ?_
      cases nthBit (fa (Fin.tail (Fin.tail w)))
          (List.replicate ((w 1).length * (fk (Fin.tail (Fin.tail w)) ++ fn (Fin.tail (Fin.tail w))).length) true ++ w 0) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    have hv' := BitPoly.comp hv_u (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)
    exact concatRows_bitPoly hcell hv'
  have hedgeBits := concatRows_bitPoly hinner hv_u
  exact BitPoly.cons true
    (BitPoly.append
      (BitPoly.append
        (BitPoly.append (BitPoly.encodeUnaryNatBits hk) (BitPoly.encodeUnaryNatBits hn))
        (BitPoly.encodeUnaryNatBits (countTrue_bitPoly ha)))
      hedgeBits)

/-- Complete `BitPoly`-computable implementation of Stage 3 (`restoreBitStage`). -/
def restoreBitStageImpl (s : List Bool) : List Bool :=
  match s with
  | [] => [false]
  | false :: _ => [false]
  | true :: rest =>
    match rest with
    | [] => [false]
    | false :: k_u =>
      true :: (encodeUnaryNatBits k_u ++ encodeUnaryNatBits [true] ++ encodeUnaryNatBits [])
    | true :: payload =>
      let k_u := unpackFst payload
      let r1 := unpackSnd payload
      let flipBits := unpackFst r1
      let finalState := unpackSnd r1
      match finalState with
      | [] => [false]
      | false :: _ => [false]
      | true :: xs =>
        let n_u := readUnaryVal xs
        let ys := readUnaryRest xs
        let m_u := readUnaryVal ys
        let zs := readUnaryRest ys
        let v_u := k_u ++ n_u
        let ok := boolAnd (boolAnd (readUnaryOk xs) (readUnaryOk ys)) (scanUnaryEdgesOk v_u m_u zs)
        match ok with
        | true :: _ =>
          let yCard := countTrue (flipBits.take k_u.length)
          match unaryLe (k_u ++ n_u ++ yCard) (outputBoundBits k_u) with
          | true :: _ =>
            let adj0 := buildAdjMatrix v_u m_u zs
            let stFin := flipAdjLoop k_u flipBits (packPair n_u adj0) k_u
            serializeAdjGraph k_u (unpackFst stFin) (unpackSnd stFin)
          | _ => [false]
        | _ => [false]

theorem restoreBitStageImpl_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => restoreBitStageImpl (v 0)) := by
  let payload : (Fin 1 → List Bool) → List Bool := fun v => (v 0).tail.tail
  have hpay : BitPoly payload := BitPoly.tail (BitPoly.tail (BitPoly.proj 0))
  have hk := BitPoly.unpackFst hpay
  have hr1 := BitPoly.unpackSnd hpay
  have hfl := BitPoly.unpackFst hr1
  have hfs := BitPoly.unpackSnd hr1
  have hxs := BitPoly.tail hfs
  have hn := BitPoly.readUnaryVal hxs
  have hys := BitPoly.readUnaryRest hxs
  have hm := BitPoly.readUnaryVal hys
  have hzs := BitPoly.readUnaryRest hys
  have hv := BitPoly.append hk hn
  have hok := BitPoly.boolAnd
    (BitPoly.boolAnd (BitPoly.readUnaryOk hxs) (BitPoly.readUnaryOk hys))
    (scanUnaryEdgesOk_bitPoly hv hm hzs)
  have hyCard := countTrue_bitPoly (BitPoly.take hk hfl)
  have hboundOk := BitPoly.unaryLe (BitPoly.append (BitPoly.append hk hn) hyCard)
    (outputBoundBits_bitPoly hk)
  have hadj0 := buildAdjMatrix_bitPoly hv hm hzs
  have hstFin := flipAdjLoop_bitPoly hk hfl (BitPoly.packPair hn hadj0) hk
  have hser := serializeAdjGraph_bitPoly hk (BitPoly.unpackFst hstFin) (BitPoly.unpackSnd hstFin)
  have hboundBranch := BitPoly.cond hboundOk (BitPoly.const [false]) (BitPoly.const [false]) hser
  have hokBranch := BitPoly.cond hok (BitPoly.const [false]) (BitPoly.const [false]) hboundBranch
  have hfsBranch := BitPoly.cond hfs (BitPoly.const [false]) (BitPoly.const [false]) hokBranch
  have hemptyBranch : BitPoly (fun v : Fin 1 → List Bool =>
      true :: (encodeUnaryNatBits (payload v) ++ encodeUnaryNatBits [true] ++ encodeUnaryNatBits [])) :=
    BitPoly.cons true (BitPoly.append
      (BitPoly.append (BitPoly.encodeUnaryNatBits hpay) (BitPoly.const (encodeUnaryNatBits [true])))
      (BitPoly.const (encodeUnaryNatBits [])))
  have hinner := BitPoly.cond (BitPoly.tail (BitPoly.proj 0)) (BitPoly.const [false]) hemptyBranch hfsBranch
  have houter := BitPoly.cond (BitPoly.proj 0) (BitPoly.const [false]) (BitPoly.const [false]) hinner
  refine houter.of_eq fun v => ?_
  dsimp only [payload]
  cases hv0 : v 0 with
  | nil => rfl
  | cons b1 rest =>
    cases b1 with
    | false => rfl
    | true =>
      cases rest with
      | nil => rfl
      | cons b2 rest2 =>
        cases b2 with
        | false => simp [hv0, restoreBitStageImpl]
        | true =>
          simp only [hv0, List.tail_cons, restoreBitStageImpl]
          cases unpackSnd (unpackSnd rest2) with
          | nil => rfl
          | cons b3 xs =>
            cases b3 with
            | false => rfl
            | true =>
              simp only [List.tail_cons]
              cases boolAnd (boolAnd (readUnaryOk xs) (readUnaryOk (readUnaryRest xs)))
                  (scanUnaryEdgesOk (unpackFst rest2 ++ readUnaryVal xs)
                    (readUnaryVal (readUnaryRest xs)) (readUnaryRest (readUnaryRest xs))) with
              | nil => rfl
              | cons b4 _ =>
                cases b4 with
                | false => rfl
                | true =>
                  cases unaryLe (unpackFst rest2 ++ readUnaryVal xs ++
                      countTrue ((unpackFst (unpackSnd rest2)).take (unpackFst rest2).length))
                      (outputBoundBits (unpackFst rest2)) with
                  | nil => rfl
                  | cons b5 _ => cases b5 <;> rfl

end BitPolyAlgebra
end MMN.RandomizedQuartic
