/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DetConstructMachine
import MMN.ConstructionRound

/-!
# Deterministic graph operations and state search

Correctness of adjacency encoding, terminal masks, padding and initial matching search.
-/

namespace MMN.RandomizedQuartic
namespace DeterministicPhaseCorrectness

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases DetConstructMachine
open RandomizedInitialization RandomizedRestoration MMN.Edmonds
open scoped symmDiff

/-! ## 1. Basic Helper Lemmas on `encNat`, `encMask`, `encAdj`, `AdjRep` -/

theorem encNat_length (n : ℕ) : (encNat n).length = n := List.length_replicate

theorem encNat_add (a b : ℕ) : encNat a ++ encNat b = encNat (a + b) := by
  unfold encNat; rw [List.replicate_add]

theorem encMask_length (m : ℕ) (p : Fin m → Bool) : (encMask m p).length = m := by
  unfold encMask; rw [buildRow_length, encNat_length]

theorem encMask_getElem {m : ℕ} (p : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (encMask m p)[i]'(by rw [encMask_length]; exact hi) = p ⟨i, hi⟩ := by
  unfold encMask
  rw [BitPolyEdmondsCorrect.buildRow_getElem _ m i hi]
  simp [encNat, hi]

theorem encAdj_length (m : ℕ) (adj : Fin m → Fin m → Bool) : (encAdj m adj).length = m * m := by
  unfold encAdj
  rw [concatRows_length_const _ _ m (fun _ => by rw [buildRow_length, encNat_length]), encNat_length]

theorem encEdgeListAdj_eq_encAdj {k n : ℕ} (G : EdgeListGraph k n) :
    encEdgeListAdj G =
      encAdj (k + n) (fun x y => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)) := by
  unfold encEdgeListAdj
  congr 1; funext x y
  by_cases h : x = y
  · subst h; simp [EdgeListGraph.adjacent]
  · simp [h]

theorem adjRep_encEdgeListAdj {k n : ℕ} (G : EdgeListGraph k n) :
    AdjRep G (encEdgeListAdj G) := by
  rw [encEdgeListAdj_eq_encAdj]
  refine ⟨encAdj_length _ _, fun x y idx hidx => ?_⟩
  have hget := adjGetBits_encAdj (fun x y => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)) x y
  unfold adjGetBits at hget
  rw [nthBit_eq] at hget ⊢
  rw [hidx]
  have hlen : (List.replicate ((encNat x.val).length * (encNat (k + n)).length) true ++ encNat y.val).length =
      x.val * (k + n) + y.val := by simp
  rw [hlen] at hget
  exact hget

theorem eq_encEdgeListAdj_of_adjRep {k n : ℕ} {G : EdgeListGraph k n} {adj : List Bool}
    (hrep : AdjRep G adj) : adj = encEdgeListAdj G := by
  have hrep2 := adjRep_encEdgeListAdj G
  apply List.ext_getElem (by rw [hrep.1, hrep2.1])
  intro idx h1 h2
  have hkn : 0 < k + n := by
    by_contra h0
    have : k + n = 0 := by omega
    rw [hrep.1, this] at h1; omega
  let x : Fin (k + n) := ⟨idx / (k + n), Nat.div_lt_of_lt_mul (by rw [hrep.1] at h1; omega)⟩
  let y : Fin (k + n) := ⟨idx % (k + n), Nat.mod_lt _ hkn⟩
  have hxy : x.val * (k + n) + y.val = idx := by
    have hdm := Nat.div_add_mod idx (k + n)
    dsimp only [x, y]; rw [Nat.mul_comm]; exact hdm
  have b1 := hrep.2 x y (encNat idx) (by simp [hxy])
  have b2 := hrep2.2 x y (encNat idx) (by simp [hxy])
  rw [← b2] at b1
  rw [nthBit_eq, nthBit_eq, encNat_length, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at b1
  cases h_a : adj[idx] <;> cases h_b : (encEdgeListAdj G)[idx] <;> simp_all

theorem padFalse_encMask {m : ℕ} (p : Fin m → Bool) :
    padFalse (encNat m) (encMask m p) = encMask m p :=
  padFalse_eq_self (encMask_length m p)

theorem countTrue_eq_encNat (xs : List Bool) : countTrue xs = encNat (countTrue xs).length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simpa [countTrue] using ih
    · simpa [countTrue, encNat, List.replicate_succ] using congrArg (true :: ·) ih

theorem countTrue_encMask_finset {k : ℕ} (X : Finset (Fin k)) :
    countTrue (encMask k (fun t => decide (t ∈ X))) = encNat X.card := by
  rw [countTrue_eq_encNat]
  congr 1
  rw [countTrue_length]
  have heq : encMask k (fun t => decide (t ∈ X)) =
      List.ofFn (fun t : Fin k => decide (t ∈ X)) := by
    apply List.ext_getElem (by rw [encMask_length, List.length_ofFn])
    intro i h1 h2
    rw [encMask_length] at h1
    rw [encMask_getElem _ i h1, List.getElem_ofFn]
  rw [heq, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1; ext t; simp

theorem maskToFinset_encMask {k : ℕ} (X : Finset (Fin k)) :
    maskToFinset k (encMask k (fun t => decide (t ∈ X))) = X := by
  ext t
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem?_eq_getElem (by rw [encMask_length]; exact t.isLt), encMask_getElem _ t.val t.isLt]
  simp

theorem encMask_maskToFinset {k : ℕ} (mask : List Bool) (hlen : mask.length = k) :
    encMask k (fun t => decide (t ∈ maskToFinset k mask)) = mask := by
  apply List.ext_getElem (by rw [encMask_length, hlen])
  intro i h1 h2
  rw [encMask_length] at h1
  rw [encMask_getElem _ i h1]
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem?_eq_getElem h2]
  cases mask[i] <;> simp

/-! ## 2. Input Tagging, Header Peeling & Edge Parsing -/

private theorem encodeBinaryNat_head_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ tl, encodeBinaryNat n = true :: tl := by
  unfold encodeBinaryNat
  have hne : (Computability.encodeNat n).length ≠ 0 := by
    intro h0
    have hnil : Computability.encodeNat n = [] := List.eq_nil_of_length_eq_zero h0
    have hdec : Computability.decodeNat (Computability.encodeNat n) = n := by
      simpa [Computability.decodeNat, Computability.encodeNat] using Computability.decode_encodeNum n
    rw [hnil] at hdec
    have : Computability.decodeNat [] = 0 := rfl
    omega
  cases hlen : (Computability.encodeNat n).length with
  | zero => exact absurd hlen hne
  | succ m =>
    refine ⟨List.replicate m true ++ [false] ++ Computability.encodeNat n, ?_⟩
    simp [hlen, List.replicate_succ]

private theorem encodeBinaryNat_zero : encodeBinaryNat 0 = [false] := rfl

theorem isInternalStateBits_internal (payload : List Bool) :
    isInternalStateBits (false :: false :: false :: false :: payload) = [true] := by
  unfold isInternalStateBits
  rw [nthBit_eq, nthBit_eq, nthBit_eq, nthBit_eq, unaryLt_eq]
  simp [boolAnd, boolNot]

private theorem boolAnd_nil_right (a : List Bool) : boolAnd a [] = [] := by
  cases a with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem isInternalStateBits_cons_true (tl : List Bool) :
    isInternalStateBits (true :: tl) = [] := by
  unfold isInternalStateBits
  rw [nthBit_eq]; simp only [List.length_nil, List.getElem?_cons_zero, boolNot]
  change boolAnd _ (boolAnd (boolAnd [] _) _) = []
  change boolAnd _ (boolAnd [] _) = []
  change boolAnd _ [] = []
  exact boolAnd_nil_right _

private theorem isInternalStateBits_false_true (tl : List Bool) :
    isInternalStateBits (false :: true :: tl) = [] := by
  unfold isInternalStateBits
  rw [nthBit_eq, nthBit_eq]
  simp only [List.length_nil, List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, boolNot]
  change boolAnd _ (boolAnd [] _) = []
  change boolAnd _ [] = []
  exact boolAnd_nil_right _

private theorem isInternalStateBits_false_false_true (tl : List Bool) :
    isInternalStateBits (false :: false :: true :: tl) = [] := by
  unfold isInternalStateBits
  rw [nthBit_eq, nthBit_eq, nthBit_eq]
  simp only [List.length_nil, List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, boolNot]
  change boolAnd _ (boolAnd [true] (boolAnd [] _)) = []
  change boolAnd _ (boolAnd [true] []) = []
  change boolAnd _ [] = []
  exact boolAnd_nil_right _

theorem isInternalStateBits_raw {k n : ℕ} (G : EdgeListGraph k n) (rest : List Bool)
    (hk0 : k = 0 → rest = []) :
    isInternalStateBits (encodeBinaryGraph G ++ rest) = [] := by
  unfold encodeBinaryGraph
  by_cases hk : 0 < k
  · obtain ⟨tl, htl⟩ := encodeBinaryNat_head_of_pos hk
    rw [htl]; simp only [List.cons_append]
    exact isInternalStateBits_cons_true _
  · have hk' : k = 0 := by omega
    subst hk'
    rw [hk0 rfl, List.append_nil, encodeBinaryNat_zero]
    by_cases hn : 0 < n
    · obtain ⟨tl, htl⟩ := encodeBinaryNat_head_of_pos hn
      rw [htl]; simp only [List.singleton_append, List.cons_append]
      exact isInternalStateBits_false_true _
    · have hn' : n = 0 := by omega
      subst hn'
      rw [encodeBinaryNat_zero]
      by_cases hm : 0 < G.edges.length
      · obtain ⟨tl, htl⟩ := encodeBinaryNat_head_of_pos hm
        rw [htl]; simp only [List.singleton_append, List.cons_append]
        exact isInternalStateBits_false_false_true _
      · have hnil : G.edges = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil, List.length_nil, encodeBinaryNat_zero]
        unfold isInternalStateBits
        rw [unaryLt_eq]; simp [boolAnd]

private theorem buildRow_eq_encNat (pred : List Bool → Bool) (xs : List Bool)
    (hdep : ∀ a b : List Bool, a.length = b.length → pred a = pred b) :
    buildRow pred xs = buildRow pred (encNat xs.length) := by
  unfold buildRow
  suffices h : ∀ (l1 l2 : List Bool), l1.length = l2.length → buildRowAux pred l1 = buildRowAux pred l2 from
    congrArg List.reverse (h xs (encNat xs.length) (by simp [encNat_length]))
  intro l1 l2
  induction l1 generalizing l2 with
  | nil => intro h; cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons _ t1 ih =>
    intro h; cases l2 with
    | nil => simp at h
    | cons _ t2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [buildRowAux, hdep t1 t2 h, ih t2 h]

private theorem tail_drop_eq (l : List Bool) (n : ℕ) : (l.drop n).tail = l.drop (n + 1) := by
  induction l generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

private theorem unarySub_eq_drop (xs ys : List Bool) : unarySub xs ys = xs.drop ys.length := by
  unfold unarySub
  induction ys with
  | nil => simp [iterBits_nil]
  | cons _ ys ih => rw [iterBits_cons, ih, List.length_cons, tail_drop_eq]

theorem reverseBits_eq_reverse (xs : List Bool) : reverseBits xs = xs.reverse := by
  unfold reverseBits
  rw [buildRow_eq_encNat _ xs (fun a b hab => by
    rw [unarySub_eq_drop, unarySub_eq_drop, List.length_cons, List.length_cons, hab])]
  apply List.ext_getElem (by rw [buildRow_length, encNat_length, List.length_reverse])
  intro i h1 h2
  rw [buildRow_length, encNat_length] at h1
  rw [BitPolyEdmondsCorrect.buildRow_getElem _ xs.length i h1]
  rw [nthBit_eq, unarySub_eq_drop, List.length_drop, List.length_cons, encNat_length]
  have hlt : xs.length - (i + 1) < xs.length := by omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_reverse]
  have heq : xs.length - (i + 1) = xs.length - 1 - i := by omega
  simp only [heq]
  cases xs[xs.length - 1 - i] <;> rfl

private theorem adaptive_readUnary_replicate_false (m : ℕ) (ys : List Bool) :
    AdaptiveBits.readUnary (List.replicate m true ++ false :: ys) = some (m, ys) := by
  induction m with
  | zero => simp [AdaptiveBits.readUnary]
  | succ m ih => simp [List.replicate_succ, AdaptiveBits.readUnary, ih]

theorem peelBinNatBits_encodeBinaryNat (m : ℕ) (rest : List Bool) :
    peelBinNatBits (encodeBinaryNat m ++ rest) =
      packPair (Computability.encodeNat m).reverse rest := by
  unfold peelBinNatBits encodeBinaryNat
  dsimp only
  have hrew : (List.replicate (Computability.encodeNat m).length true ++ [false] ++
      Computability.encodeNat m) ++ rest =
      List.replicate (Computability.encodeNat m).length true ++ false :: (Computability.encodeNat m ++ rest) := by
    simp [List.append_assoc]
  rw [hrew]
  have hru := RandomizedRestoration.readUnary_spec
    (List.replicate (Computability.encodeNat m).length true ++ false :: (Computability.encodeNat m ++ rest))
  rw [adaptive_readUnary_replicate_false] at hru
  rcases hru with ⟨_, hlen, hrest⟩
  rw [hlen, hrest, List.take_left, List.drop_left, reverseBits_eq_reverse]

/-- Shifting MSB-first bits of `(Computability.encodeNat n).reverse` into a unary accumulator
starting from `0` yields `n`. -/
theorem decodeNat_msb_fold (n : ℕ) :
    (Computability.encodeNat n).reverse.foldl (fun a b => if b then 2 * a + 1 else 2 * a) 0 = n := by
  have hpos : ∀ p : PosNum,
      (Computability.encodePosNum p).reverse.foldl (fun a b => if b then 2 * a + 1 else 2 * a) 0 = (p : ℕ) := by
    intro p
    induction p with
    | one => rfl
    | bit0 p ih =>
      simp only [Computability.encodePosNum, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Bool.false_eq_true, ↓reduceIte, ih]
      change 2 * (p : ℕ) = (PosNum.bit0 p : ℕ)
      simp [PosNum.cast_bit0]; ring
    | bit1 p ih =>
      simp only [Computability.encodePosNum, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ↓reduceIte, ih]
      change 2 * (p : ℕ) + 1 = (PosNum.bit1 p : ℕ)
      simp [PosNum.cast_bit1]; ring
  unfold Computability.encodeNat
  cases hn : (n : Num) with
  | zero =>
    have : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst this; rfl
  | pos p =>
    have hp : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this.symm
    simpa [Computability.encodeNum, hp] using hpos p

theorem decodeBinaryNat_encodeBinaryNat_eq (m : ℕ) (rest : List Bool) :
    BitProgram.decodeBinaryNat (encodeBinaryNat m ++ rest) = some (m, rest) := by
  rw [BitProgram.decodeBinaryNat_eq_readUnary]
  unfold encodeBinaryNat
  have hrew : (List.replicate (Computability.encodeNat m).length true ++ [false] ++
      Computability.encodeNat m) ++ rest =
      List.replicate (Computability.encodeNat m).length true ++ false :: (Computability.encodeNat m ++ rest) := by
    simp [List.append_assoc]
  rw [hrew, adaptive_readUnary_replicate_false]
  have hdec : Computability.decodeNat (Computability.encodeNat m) = m := by
    simpa [Computability.decodeNat, Computability.encodeNat] using Computability.decode_encodeNum m
  simp [List.take_left, List.drop_left, hdec]

theorem decodeBinaryEdges_encode {k n : ℕ} (es : List (EdgeListGraph.Edge k n)) (rest : List Bool) :
    BitProgram.decodeBinaryEdges k n es.length
      (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ rest) =
      some (es, rest) := by
  induction es with
  | nil => simp [BitProgram.decodeBinaryEdges]
  | cons e es ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, BitProgram.decodeBinaryEdges]
    have hv : ∀ (v : Vertex k n) (r : List Bool),
        BitProgram.decodeBinaryVertex k n (encodeBinaryVertex v ++ r) = some (v, r) := by
      intro v r
      unfold BitProgram.decodeBinaryVertex encodeBinaryVertex
      rw [decodeBinaryNat_encodeBinaryNat_eq]
      simp [(finSumFinEquiv v).isLt]
    rw [hv e.1]
    simp only [bind, Option.bind_some]
    rw [hv e.2]
    simp only [bind, Option.bind_some, ih]

theorem buildAdjFromBinEdges_encEdgeListAdj {k n : ℕ} (G : EdgeListGraph k n) (rest : List Bool) :
    buildAdjFromBinEdges (true :: encNat (k + n)) (encNat (k + n)) (encNat G.edges.length)
      (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ rest) =
      encEdgeListAdj G := by
  have hrep := buildAdjFromBinEdges_rep (true :: encNat (k + n)) (encNat (k + n))
    (encNat G.edges.length)
    (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ rest)
    (encNat_length (k + n)) (by simp [encNat_length]) G.edges rest
    (by rw [encNat_length]; exact decodeBinaryEdges_encode G.edges rest)
  exact eq_encEdgeListAdj_of_adjRep hrep

theorem scanBinEdgesState_rest {k n : ℕ} (G : EdgeListGraph k n) (rest : List Bool) :
    unpackSnd (scanBinEdgesState (true :: encNat (k + n)) (encNat (k + n)) (encNat G.edges.length)
      (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ rest)) = rest := by
  have hsc := scanBinEdgesState_spec (k := k) (n := n) (true :: encNat (k + n)) (encNat (k + n))
    (encNat G.edges.length)
    (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ rest)
    (encNat_length (k + n)) (by simp [encNat_length])
  rw [encNat_length, decodeBinaryEdges_encode G.edges rest] at hsc
  exact hsc.2

/-! ## 3. Graph & Mask Primitives -/

theorem xorMaskBits_spec {k : ℕ} (A B : Finset (Fin k)) :
    xorMaskBits (encNat k) (encMask k (fun t => decide (t ∈ A))) (encMask k (fun t => decide (t ∈ B))) =
      encMask k (fun t => decide (t ∈ A ∆ B)) := by
  unfold xorMaskBits encMask
  apply buildRow_congr
  intro i hi
  change (let a := nthBit (encMask k (fun t => decide (t ∈ A))) (encNat i)
          let b := nthBit (encMask k (fun t => decide (t ∈ B))) (encNat i)
          match boolOr (boolAnd a (boolNot b)) (boolAnd (boolNot a) b) with
          | true :: _ => true | _ => false) = _
  rw [nthBit_encMask _ ⟨i, hi⟩, nthBit_encMask _ ⟨i, hi⟩]
  simp only [encNat_length, hi, ↓reduceDIte]
  by_cases ha : (⟨i, hi⟩ : Fin k) ∈ A <;> by_cases hb : (⟨i, hi⟩ : Fin k) ∈ B <;>
    simp [ha, hb, Finset.mem_symmDiff, boolOr, boolAnd, boolNot]

theorem retainedMaskBits_spec {k n : ℕ} (X : Finset (Fin k)) :
    retainedMaskBits (encNat k) (encNat n) (encMask k (fun t => decide (t ∈ X))) =
      encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ retainedVertices (n := n) X)) := by
  unfold retainedMaskBits
  rw [padFalse_encMask]
  apply List.ext_getElem (by simp [encMask_length, buildRow_length, encNat_length])
  intro i h1 h2
  have hi_kn : i < k + n := by rwa [encMask_length] at h2
  rw [encMask_getElem _ i hi_kn]
  by_cases hi : i < k
  · rw [List.getElem_append_left (by rw [encMask_length]; exact hi), encMask_getElem _ i hi]
    have hsym : finSumFinEquiv.symm (⟨i, hi_kn⟩ : Fin (k + n)) = Sum.inl ⟨i, hi⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
    rw [hsym]
    apply Bool.eq_iff_iff.mpr
    simp [mem_retainedVertices, retained]
  · rw [List.getElem_append_right (by rw [encMask_length]; omega)]
    have hsub : i - (encMask k (fun t => decide (t ∈ X))).length = i - k := by rw [encMask_length]
    simp only [hsub]
    rw [BitPolyEdmondsCorrect.buildRow_getElem _ n (i - k) (by omega)]
    have hsym : finSumFinEquiv.symm (⟨i, hi_kn⟩ : Fin (k + n)) = Sum.inr ⟨i - k, by omega⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]; omega
    rw [hsym]
    symm
    exact decide_eq_true ((mem_retainedVertices X _).mpr trivial)

theorem addEdgeAdjBits_spec {k n : ℕ} (G : EdgeListGraph k n) (a b : Fin (k + n)) :
    addEdgeAdjBits (encNat (k + n)) (encEdgeListAdj G) (encNat a.val) (encNat b.val) =
      encEdgeListAdj (G.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm b)) := by
  rw [encEdgeListAdj_eq_encAdj, encEdgeListAdj_eq_encAdj]
  unfold addEdgeAdjBits encAdj
  apply concatRows_congr
  intro i hi
  apply buildRow_congr
  intro j hj
  change (let isNew := boolAnd (boolNot (unaryEq (encNat i) (encNat j)))
            (boolOr (boolAnd (unaryEq (encNat i) (encNat a.val)) (unaryEq (encNat j) (encNat b.val)))
                    (boolAnd (unaryEq (encNat i) (encNat b.val)) (unaryEq (encNat j) (encNat a.val))))
          match boolOr (adjGetBits (encNat (k + n))
            (encAdj (k + n) (fun x y => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)))
            (encNat i) (encNat j)) isNew with
          | true :: _ => true | _ => false) = _
  rw [adjGetBits_encAdj _ ⟨i, hi⟩ ⟨j, hj⟩, unaryEq_encNat, unaryEq_encNat, unaryEq_encNat,
    unaryEq_encNat, unaryEq_encNat]
  simp only [encNat_length, hi, hj, ↓reduceDIte]
  have hiff : (G.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm b)).adjacent
      (finSumFinEquiv.symm ⟨i, hi⟩) (finSumFinEquiv.symm ⟨j, hj⟩) = true ↔
      (G.adjacent (finSumFinEquiv.symm ⟨i, hi⟩) (finSumFinEquiv.symm ⟨j, hj⟩) = true ∨
        (i ≠ j ∧ ((i = a.val ∧ j = b.val) ∨ (i = b.val ∧ j = a.val)))) := by
    rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.toGraph_addEdge, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj, ← EdgeListGraph.adjacent_eq_true]
    constructor
    · rintro (h | ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hne⟩)
      · exact Or.inl h
      · right; exact ⟨fun he => hne (congrArg finSumFinEquiv.symm (Fin.ext he)),
          Or.inl ⟨congrArg Fin.val (finSumFinEquiv.symm.injective h1), congrArg Fin.val (finSumFinEquiv.symm.injective h2)⟩⟩
      · right; exact ⟨fun he => hne (congrArg finSumFinEquiv.symm (Fin.ext he)),
          Or.inr ⟨congrArg Fin.val (finSumFinEquiv.symm.injective h1), congrArg Fin.val (finSumFinEquiv.symm.injective h2)⟩⟩
    · rintro (h | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · exact Or.inl h
      · right; refine ⟨Or.inl ⟨congrArg finSumFinEquiv.symm (Fin.ext h1), congrArg finSumFinEquiv.symm (Fin.ext h2)⟩,
          fun he => hne (congrArg Fin.val (finSumFinEquiv.symm.injective he))⟩
      · right; refine ⟨Or.inr ⟨congrArg finSumFinEquiv.symm (Fin.ext h1), congrArg finSumFinEquiv.symm (Fin.ext h2)⟩,
          fun he => hne (congrArg Fin.val (finSumFinEquiv.symm.injective he))⟩
  have hbool : ∀ (p1 p2 p3 p4 p5 p6 : Bool),
      (match boolOr (if p1 then [true] else [])
        (boolAnd (boolNot (if p2 then [true] else []))
          (boolOr (boolAnd (if p3 then [true] else []) (if p4 then [true] else []))
                  (boolAnd (if p5 then [true] else []) (if p6 then [true] else [])))) with
       | true :: _ => true | _ => false) =
      (p1 || (!p2 && ((p3 && p4) || (p5 && p6)))) := by decide
  have h1 := hbool (G.adjacent (finSumFinEquiv.symm ⟨i, hi⟩) (finSumFinEquiv.symm ⟨j, hj⟩))
    (decide (i = j)) (decide (i = a.val)) (decide (j = b.val)) (decide (i = b.val)) (decide (j = a.val))
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [hiff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]

theorem repairBoundBits_spec (k : ℕ) : (repairBoundBits (encNat k)).length = repairBound k := by
  unfold repairBoundBits repairBound
  simp only [List.length_append, unaryDiv_length, List.length_replicate, encNat_length,
    List.length_tail, List.length_cons, List.length_nil]
  rw [Nat.choose_two_right (5 * k)]
  have h5 : k + k + k + k + k = 5 * k := by ring
  rw [h5]; omega

theorem internalBoundBits_spec (k : ℕ) : (internalBoundBits (encNat k)).length = internalBound k := by
  unfold internalBoundBits internalBound
  simp only [List.length_append, List.length_replicate, unaryDiv_length, encNat_length,
    List.length_tail, List.length_cons, List.length_nil, repairBoundBits_spec]
  rw [Nat.choose_two_right k]
  ring

theorem setWitValidBits_spec {v : ℕ} (w : Fin v → Fin v → Bool) (a b : Fin v) :
    setWitValidBits (encNat v) (encAdj v w) (encNat a.val) (encNat b.val) =
      encAdj v (fun x y => w x y || (decide (x = a) && decide (y = b))) := by
  unfold setWitValidBits encAdj
  apply concatRows_congr
  intro i hi
  apply buildRow_congr
  intro j hj
  change (match boolOr (adjGetBits (encNat v) (encAdj v w) (encNat i) (encNat j))
            (boolAnd (unaryEq (encNat i) (encNat a.val)) (unaryEq (encNat j) (encNat b.val))) with
          | true :: _ => true | _ => false) = _
  rw [adjGetBits_encAdj w ⟨i, hi⟩ ⟨j, hj⟩, unaryEq_encNat, unaryEq_encNat]
  simp only [encNat_length, hi, hj, ↓reduceDIte]
  by_cases hwx : w ⟨i, hi⟩ ⟨j, hj⟩ = true <;> by_cases hia : i = a.val <;> by_cases hjb : j = b.val <;>
    simp_all [Fin.ext_iff, boolOr, boolAnd]

/-! ## 4. `findMaxStateBits_spec` (Maximum-Cardinality Feasible State) -/

/-- The `q`-padded adjacency function on `Fin (k + n + q)`:
vertices `[0..k+n-1]` carry `G`, and the `q` padding vertices `[k+n..k+n+q-1]`
are adjacent to all `k` terminals `[0..k-1]`. -/
def paddedAdjFn {k n : ℕ} (G : EdgeListGraph k n) (q : ℕ) (x y : Fin (k + n + q)) : Bool :=
  if hx : x.val < k + n then
    if hy : y.val < k + n then
      G.adjacent (finSumFinEquiv.symm ⟨x.val, hx⟩) (finSumFinEquiv.symm ⟨y.val, hy⟩)
    else decide (x.val < k)
  else
    if hy : y.val < k + n then decide (y.val < k) else false

theorem paddedAdjFn_symmIrrefl {k n : ℕ} (G : EdgeListGraph k n) (q : ℕ) :
    SymmIrrefl (paddedAdjFn G q) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold paddedAdjFn
    by_cases hx : x.val < k + n <;> by_cases hy : y.val < k + n <;> simp [hx, hy]
    apply Bool.eq_iff_iff.mpr
    rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · unfold paddedAdjFn
    by_cases hx : x.val < k + n <;> simp [hx, EdgeListGraph.adjacent]

theorem paddedAdjBits_spec {k n : ℕ} (G : EdgeListGraph k n) (q : ℕ) :
    paddedAdjBits (encNat k) (encNat n) (encEdgeListAdj G) (encNat q) =
      encAdj (k + n + q) (paddedAdjFn G q) := by
  unfold paddedAdjBits
  dsimp only
  rw [encNat_add, encNat_add]
  unfold encAdj
  apply concatRows_congr
  intro i hi
  apply buildRow_congr
  intro j hj
  change (let bit := iteBits (boolAnd (unaryLt (encNat i) (encNat (k + n))) (unaryLt (encNat j) (encNat (k + n))))
            (adjGetBits (encNat (k + n)) (encEdgeListAdj G) (encNat i) (encNat j))
            (boolOr (boolAnd (unaryLt (encNat i) (encNat k)) (boolNot (unaryLt (encNat j) (encNat (k + n)))))
                    (boolAnd (boolNot (unaryLt (encNat i) (encNat (k + n)))) (unaryLt (encNat j) (encNat k))))
          match bit with | true :: _ => true | _ => false) = _
  simp only [encNat_length, hi, hj, ↓reduceDIte, unaryLt_encNat]
  unfold paddedAdjFn
  by_cases hix : i < k + n <;> by_cases hjy : j < k + n
  · simp only [hix, hjy, ↓reduceIte, ↓reduceDIte, boolAnd, iteBits]
    rw [encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ ⟨i, hix⟩ ⟨j, hjy⟩]
    cases G.adjacent (finSumFinEquiv.symm ⟨i, hix⟩) (finSumFinEquiv.symm ⟨j, hjy⟩) <;> rfl
  · simp only [hix, hjy, ↓reduceIte, ↓reduceDIte, boolAnd, boolNot, boolOr, iteBits]
    by_cases hik : i < k <;> by_cases hjk : j < k <;> simp [hik, hjk, boolAnd, boolOr]
  · simp only [hix, hjy, ↓reduceIte, ↓reduceDIte, boolAnd, boolNot, boolOr, iteBits]
    by_cases hik : i < k <;> by_cases hjk : j < k <;> simp [hik, hjk, boolAnd, boolOr]
  · have hik : ¬ i < k := by omega
    have hjk : ¬ j < k := by omega
    simp [hix, hjy, hik, hjk, boolAnd, boolNot, boolOr, iteBits]

/-- A `q`-padded perfect matching corresponds to a feasible state `X` of cardinality `k - q`. -/
theorem padded_matching_of_feasible {k n : ℕ} (G : EdgeListGraph k n) (X : Finset (Fin k))
    (hX : Feasible G.toGraph X) :
    ∃ M : Fin (k + n + (k - X.card)) → Fin (k + n + (k - X.card)),
      ValidMatching (paddedAdjFn G (k - X.card)) M ∧ ∀ v, M v ≠ v := by
  set q := k - X.card
  set m := k + n + q
  obtain ⟨f, hinv, hmatch⟩ := (feasible_iff_matchingOn G.toGraph X).mp hX
  let comp : Finset (Fin k) := Finset.univ \ X
  have hcomp_card : comp.card = q := by
    dsimp only [comp]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let eComp : Fin q ≃ comp := (comp.orderIsoOfFin hcomp_card).toEquiv
  let M : Fin m → Fin m := fun v =>
    if hv : v.val < k + n then
      match finSumFinEquiv.symm ⟨v.val, hv⟩ with
      | .inl t =>
        if ht : t ∈ X then
          ⟨(finSumFinEquiv (f (.inl t))).val, by have := (finSumFinEquiv (f (.inl t))).isLt; omega⟩
        else
          have htc : t ∈ comp := by simp [comp, ht]
          ⟨k + n + (eComp.symm ⟨t, htc⟩).val, by have := (eComp.symm ⟨t, htc⟩).isLt; omega⟩
      | .inr i =>
        ⟨(finSumFinEquiv (f (.inr i))).val, by have := (finSumFinEquiv (f (.inr i))).isLt; omega⟩
    else
      let j : Fin q := ⟨v.val - (k + n), by omega⟩
      ⟨(eComp j).1.val, by have := (eComp j).1.isLt; omega⟩
  have hM_ret : ∀ (w : Vertex k n), w ∈ retained X →
      M ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩ =
        ⟨(finSumFinEquiv (f w)).val, by have := (finSumFinEquiv (f w)).isLt; omega⟩ := by
    intro w hw
    dsimp only [M]
    rw [dif_pos (finSumFinEquiv w).isLt]
    simp only [Fin.eta, Equiv.symm_apply_apply]
    cases w with
    | inl t => exact dif_pos hw
    | inr i => rfl
  have hM_comp : ∀ (t : Fin k) (ht : t ∉ X),
      M ⟨t.val, by omega⟩ =
        ⟨k + n + (eComp.symm ⟨t, by simp [comp, ht]⟩).val, by have := (eComp.symm ⟨t, by simp [comp, ht]⟩).isLt; omega⟩ := by
    intro t ht
    dsimp only [M]
    have hlt : t.val < k + n := by omega
    rw [dif_pos hlt]
    have hsym : finSumFinEquiv.symm ⟨t.val, hlt⟩ = Sum.inl t := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
    rw [hsym]; exact dif_neg ht
  have hM_pad : ∀ (j : Fin q),
      M ⟨k + n + j.val, by have := j.isLt; omega⟩ =
        ⟨(eComp j).1.val, by have := (eComp j).1.isLt; omega⟩ := by
    intro j
    dsimp only [M]
    have hge : ¬ k + n + j.val < k + n := by omega
    rw [dif_neg hge]
    ext; dsimp; congr 2; ext; simp
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro u
    by_cases hu : u.val < k + n
    · let w := finSumFinEquiv.symm ⟨u.val, hu⟩
      have hu_eq : u = ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩ := by
        ext; simp [w]
      cases hw : w with
      | inr i =>
        have hret : w ∈ retained X := by rw [hw]; trivial
        rw [hu_eq, hM_ret w hret, hM_ret (f w) (hmatch w hret).2]; ext; simp [hinv w]
      | inl t =>
        by_cases ht : t ∈ X
        · have hret : w ∈ retained X := by rw [hw]; exact ht
          rw [hu_eq, hM_ret w hret, hM_ret (f w) (hmatch w hret).2]; ext; simp [hinv w]
        · have hu_t : u = ⟨t.val, by omega⟩ := by
            ext; have h1 := congrArg finSumFinEquiv hw
            dsimp only [w] at h1; rw [Equiv.apply_symm_apply] at h1
            have h2 := congrArg Fin.val h1; simpa [finSumFinEquiv] using h2
          rw [hu_t, hM_comp t ht, hM_pad]; ext; simp
    · let j : Fin q := ⟨u.val - (k + n), by omega⟩
      have hu_j : u = ⟨k + n + j.val, by have := j.isLt; omega⟩ := by ext; dsimp [j]; omega
      have hnt : (eComp j).1 ∉ X := (Finset.mem_sdiff.mp (eComp j).2).2
      rw [hu_j, hM_pad j, hM_comp (eComp j).1 hnt]
      have hsub : (⟨(eComp j).1, by simp [comp, hnt]⟩ : comp) = eComp j := by ext; rfl
      ext; simp [hsub]
  · intro u _
    by_cases hu : u.val < k + n
    · let w := finSumFinEquiv.symm ⟨u.val, hu⟩
      have hu_eq : u = ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩ := by
        ext; simp [w]
      cases hw : w with
      | inr i =>
        have hret : w ∈ retained X := by rw [hw]; trivial
        rw [hu_eq, hM_ret w hret]
        unfold paddedAdjFn
        rw [dif_pos (finSumFinEquiv w).isLt, dif_pos (finSumFinEquiv (f w)).isLt]
        simp only [Fin.eta, Equiv.symm_apply_apply]
        exact (EdgeListGraph.adjacent_eq_true G _ _).mpr (hmatch w hret).1
      | inl t =>
        by_cases ht : t ∈ X
        · have hret : w ∈ retained X := by rw [hw]; exact ht
          rw [hu_eq, hM_ret w hret]
          unfold paddedAdjFn
          rw [dif_pos (finSumFinEquiv w).isLt, dif_pos (finSumFinEquiv (f w)).isLt]
          simp only [Fin.eta, Equiv.symm_apply_apply]
          exact (EdgeListGraph.adjacent_eq_true G _ _).mpr (hmatch w hret).1
        · have hu_t : u = ⟨t.val, by omega⟩ := by
            ext; have h1 := congrArg finSumFinEquiv hw
            dsimp only [w] at h1; rw [Equiv.apply_symm_apply] at h1
            have h2 := congrArg Fin.val h1; simpa [finSumFinEquiv] using h2
          rw [hu_t, hM_comp t ht]
          unfold paddedAdjFn
          have h1 : t.val < k + n := by omega
          have h2 : ¬ k + n + (eComp.symm ⟨t, by simp [comp, ht]⟩).val < k + n := by omega
          rw [dif_pos h1, dif_neg h2]
          exact decide_eq_true t.isLt
    · let j : Fin q := ⟨u.val - (k + n), by omega⟩
      have hu_j : u = ⟨k + n + j.val, by have := j.isLt; omega⟩ := by ext; dsimp [j]; omega
      rw [hu_j, hM_pad j]
      unfold paddedAdjFn
      have h1 : ¬ k + n + j.val < k + n := by omega
      have h2 : (eComp j).1.val < k + n := by have := (eComp j).1.isLt; omega
      rw [dif_neg h1, dif_pos h2]
      exact decide_eq_true (eComp j).1.isLt
  · intro u heq
    by_cases hu : u.val < k + n
    · let w := finSumFinEquiv.symm ⟨u.val, hu⟩
      have hu_eq : u = ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩ := by
        ext; simp [w]
      cases hw : w with
      | inr i =>
        have hret : w ∈ retained X := by rw [hw]; trivial
        rw [hu_eq, hM_ret w hret] at heq
        have hfw : f w = w := finSumFinEquiv.injective (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
        exact (hmatch w hret).1.ne hfw.symm
      | inl t =>
        by_cases ht : t ∈ X
        · have hret : w ∈ retained X := by rw [hw]; exact ht
          rw [hu_eq, hM_ret w hret] at heq
          have hfw : f w = w := finSumFinEquiv.injective (Fin.ext (by have := congrArg Fin.val heq; simpa using this))
          exact (hmatch w hret).1.ne hfw.symm
        · have hu_t : u = ⟨t.val, by omega⟩ := by
            ext; have h1 := congrArg finSumFinEquiv hw
            dsimp only [w] at h1; rw [Equiv.apply_symm_apply] at h1
            have h2 := congrArg Fin.val h1; simpa [finSumFinEquiv] using h2
          rw [hu_t, hM_comp t ht] at heq
          have hval_eq := congrArg Fin.val heq; dsimp at hval_eq; omega
    · let j : Fin q := ⟨u.val - (k + n), by omega⟩
      have hu_j : u = ⟨k + n + j.val, by have := j.isLt; omega⟩ := by ext; dsimp [j]; omega
      rw [hu_j, hM_pad j] at heq
      have hval_eq := congrArg Fin.val heq; dsimp at hval_eq
      have hlt := (eComp j).1.isLt; omega

/-- From a perfect matching `M` of the `q`-padded graph, the terminals matched inside `G`
form a feasible state `Y` of cardinality `k - q`. -/
theorem feasible_of_padded_matching {k n q : ℕ} (G : EdgeListGraph k n)
    (M : Fin (k + n + q) → Fin (k + n + q))
    (hval : ValidMatching (paddedAdjFn G q) M) (hperf : ∀ v, M v ≠ v) :
    let Y : Finset (Fin k) := Finset.univ.filter (fun t => decide ((M ⟨t.val, by omega⟩).val < k + n))
    Feasible G.toGraph Y ∧ Y.card + q = k := by
  let Y : Finset (Fin k) := Finset.univ.filter (fun t => decide ((M ⟨t.val, by omega⟩).val < k + n))
  have hpad_to_term : ∀ (u : Fin (k + n + q)), k + n ≤ u.val → (M u).val < k := by
    intro u hu
    have hadj := hval.edge u (hperf u)
    unfold paddedAdjFn at hadj
    have hnot : ¬ u.val < k + n := by omega
    simp only [hnot, ↓reduceDIte] at hadj
    by_cases hv : (M u).val < k + n
    · rw [dif_pos hv] at hadj; exact of_decide_eq_true hadj
    · rw [dif_neg hv] at hadj; cases hadj
  have hint_inside : ∀ (u : Fin (k + n + q)), k ≤ u.val → u.val < k + n → (M u).val < k + n := by
    intro u hu1 hu2
    have hadj := hval.edge u (hperf u)
    unfold paddedAdjFn at hadj
    simp only [hu2, ↓reduceDIte] at hadj
    split_ifs at hadj with hv
    · exact hv
    · exact absurd (of_decide_eq_true hadj) (by omega)
  have hfeas : Feasible G.toGraph Y := by
    rw [feasible_iff_matchingOn]
    let f : Vertex k n → Vertex k n := fun w =>
      let v := M ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩
      if hv : v.val < k + n then finSumFinEquiv.symm ⟨v.val, hv⟩ else w
    have hf_step : ∀ w ∈ retained Y,
        let v := M ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩
        ∃ hvlt : v.val < k + n,
        G.toGraph.Adj w (finSumFinEquiv.symm ⟨v.val, hvlt⟩) ∧
        finSumFinEquiv.symm ⟨v.val, hvlt⟩ ∈ retained Y := by
      intro w hw
      let u : Fin (k + n + q) := ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩
      have hvlt : (M u).val < k + n := by
        cases w with
        | inl t =>
          have ht : t ∈ Y := hw
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht
          simpa [u, finSumFinEquiv] using ht
        | inr i =>
          exact hint_inside u (by simp [u, finSumFinEquiv]) (finSumFinEquiv (.inr i)).isLt
      have hadj : G.toGraph.Adj w (finSumFinEquiv.symm ⟨(M u).val, hvlt⟩) := by
        have ha := hval.edge u (hperf u)
        unfold paddedAdjFn at ha
        simp only [u, (finSumFinEquiv w).isLt, hvlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at ha
        exact (EdgeListGraph.adjacent_eq_true G _ _).mp ha
      have hvin : finSumFinEquiv.symm ⟨(M u).val, hvlt⟩ ∈ retained Y := by
        cases hveq : finSumFinEquiv.symm ⟨(M u).val, hvlt⟩ with
        | inr j => trivial
        | inl t =>
          show t ∈ Y
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hveq' : (⟨t.val, by omega⟩ : Fin (k + n + q)) = M u := by
            ext
            have h1 := congrArg finSumFinEquiv hveq
            rw [Equiv.apply_symm_apply] at h1
            have h2 := congrArg Fin.val h1
            simpa [finSumFinEquiv] using h2.symm
          rw [hveq', hval.inv u]
          exact (finSumFinEquiv w).isLt
      exact ⟨hvlt, hadj, hvin⟩
    refine ⟨f, ?_, ?_⟩
    · intro w
      by_cases hw : w ∈ retained Y
      · obtain ⟨hvlt, _, _⟩ := hf_step w hw
        have hfw : f w = finSumFinEquiv.symm ⟨(M ⟨(finSumFinEquiv w).val,
            by have := (finSumFinEquiv w).isLt; omega⟩).val, hvlt⟩ := by dsimp only [f]; rw [dif_pos hvlt]
        rw [hfw]; dsimp only [f]
        have heq : (⟨(finSumFinEquiv (finSumFinEquiv.symm ⟨(M ⟨(finSumFinEquiv w).val,
            by have := (finSumFinEquiv w).isLt; omega⟩).val, hvlt⟩)).val,
            by rw [Equiv.apply_symm_apply]; dsimp; omega⟩ : Fin (k + n + q)) =
            M ⟨(finSumFinEquiv w).val, by have := (finSumFinEquiv w).isLt; omega⟩ := by
          ext; simp
        rw [heq, hval.inv]
        have hwlt : (finSumFinEquiv w).val < k + n := (finSumFinEquiv w).isLt
        rw [dif_pos hwlt]; simp
      · cases w with
        | inr i => exact absurd trivial hw
        | inl t =>
          have hvge : ¬ (M ⟨(finSumFinEquiv (.inl t : Vertex k n)).val,
              by have := (finSumFinEquiv (.inl t : Vertex k n)).isLt; omega⟩).val < k + n := by
            intro hlt
            apply hw; show t ∈ Y
            simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            convert hlt using 2; ext; simp [finSumFinEquiv]
          have hfw : f (.inl t) = .inl t := by dsimp only [f]; rw [dif_neg hvge]
          rw [hfw, hfw]
    · intro w hw
      obtain ⟨hvlt, hadj, hvin⟩ := hf_step w hw
      have hfw : f w = finSumFinEquiv.symm ⟨(M ⟨(finSumFinEquiv w).val,
          by have := (finSumFinEquiv w).isLt; omega⟩).val, hvlt⟩ := by dsimp only [f]; rw [dif_pos hvlt]
      rw [hfw]; exact ⟨hadj, hvin⟩
  have hcard : Y.card + q = k := by
    let g : Fin q → Fin k := fun j => ⟨(M ⟨k + n + j.val, by have := j.isLt; omega⟩).val,
      hpad_to_term ⟨k + n + j.val, by have := j.isLt; omega⟩ (by dsimp; omega)⟩
    have hg_not_mem : ∀ j : Fin q, g j ∉ Y := by
      intro j hmem
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, g] at hmem
      have heq : (⟨(M ⟨k + n + j.val, by omega⟩).val, by
          have := (M ⟨k + n + j.val, by omega⟩).isLt; omega⟩ : Fin (k + n + q)) =
          M ⟨k + n + j.val, by omega⟩ := by ext; rfl
      rw [heq, hval.inv] at hmem
      dsimp at hmem; omega
    have hg_inj : Function.Injective g := by
      intro j1 j2 heq
      have hM : M ⟨k + n + j1.val, by omega⟩ = M ⟨k + n + j2.val, by omega⟩ :=
        Fin.ext (congrArg (fun t : Fin k => t.val) heq)
      have hinv := congrArg M hM
      rw [hval.inv, hval.inv] at hinv
      have hval_eq := congrArg Fin.val hinv
      ext; dsimp at hval_eq; omega
    have hg_surj : ∀ t : Fin k, t ∉ Y → ∃ j : Fin q, g j = t := by
      intro t ht
      have hvge : k + n ≤ (M ⟨t.val, by omega⟩).val := by
        by_contra hlt
        apply ht; simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        omega
      let j : Fin q := ⟨(M ⟨t.val, by omega⟩).val - (k + n), by have := (M ⟨t.val, by omega⟩).isLt; omega⟩
      refine ⟨j, ?_⟩
      have hjeq : (⟨k + n + j.val, by omega⟩ : Fin (k + n + q)) = M ⟨t.val, by omega⟩ := by
        ext; simp [j]; omega
      ext; simp only [g, hjeq, hval.inv]
    have hbij : Finset.univ.image g = Finset.univ \ Y := by
      ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨j, rfl⟩; exact hg_not_mem j
      · exact hg_surj t
    have hq_eq : q = (Finset.univ \ Y).card := by
      rw [← hbij, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hsdiff : (Finset.univ \ Y).card = k - Y.card := by
      rw [Finset.card_sdiff]; simp
    have hle : Y.card ≤ k := by simpa using Finset.card_le_univ Y
    omega
  exact ⟨hfeas, hcard⟩

theorem findMaxStateBits_spec {k n : ℕ} (G : EdgeListGraph k n)
    (hex : ∃ X : Finset (Fin k), Feasible G.toGraph X) :
    ∃ Y : Finset (Fin k),
      findMaxStateBits (encNat k) (encNat n) (encEdgeListAdj G) =
        packPair [true] (encMask k (fun t => decide (t ∈ Y))) ∧
      Feasible G.toGraph Y ∧ ∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ Y.card := by
  let pred : List Bool → List Bool := fun q_u =>
    edmondsHasPerfectMatchingBits ((encNat k ++ encNat n) ++ q_u)
      (paddedAdjBits (encNat k) (encNat n) (encEdgeListAdj G) q_u)
  let p : ℕ → Bool := fun q => edmondsHasPerfectMatching (paddedAdjFn G q)
  have hpred_eq : ∀ q : ℕ, pred (encNat q) = if p q then [true] else [] := by
    intro q; dsimp only [pred, p]
    rw [encNat_add, encNat_add, paddedAdjBits_spec G q]
    exact edmondsHasPerfectMatchingBits_enc (paddedAdjFn_symmIrrefl G q)
  have hp_iff : ∀ q : ℕ, p q = true ↔
      ∃ M : Fin (k + n + q) → Fin (k + n + q),
        ValidMatching (paddedAdjFn G q) M ∧ ∀ v, M v ≠ v := by
    intro q; exact edmondsHasPerfectMatching_iff (paddedAdjFn_symmIrrefl G q)
  have hfirst : firstIdxAux pred (encNat (k + 1)) =
      match (List.range (k + 1)).find? p with
      | some i => packPair [true] (encNat i)
      | none => packPair [] [] :=
    firstIdxAux_encNat pred p (k + 1) (fun i _ => by rw [hpred_eq i]; cases p i <;> simp)
  obtain ⟨X0, hX0⟩ := hex
  have hX0_le : X0.card ≤ k := by simpa using Finset.card_le_univ X0
  have hfind_ne : (List.range (k + 1)).find? p ≠ none := by
    intro hnone
    have hall := (range_find?_eq_none_iff (k + 1) p).mp hnone
    have hfalse := hall (k - X0.card) (by omega)
    have hhit := (hp_iff (k - X0.card)).mpr (padded_matching_of_feasible G X0 hX0)
    rw [hfalse] at hhit; cases hhit
  cases hfind : (List.range (k + 1)).find? p with
  | none => exact absurd hfind hfind_ne
  | some q =>
    obtain ⟨hq_lt, hq_hit, hq_min⟩ := (range_find?_eq_some_iff (k + 1) p q).mp hfind
    rw [hfind] at hfirst
    set m := k + n + q
    let mateFn := edmondsMaxMatching (paddedAdjFn G q)
    have hspec := edmondsMaxMatching_spec (paddedAdjFn_symmIrrefl G q)
    have hmate_val : ValidMatching (paddedAdjFn G q) mateFn := hspec.1
    have hmate_perf : ∀ v, mateFn v ≠ v := by
      obtain ⟨M0, hM0_val, hM0_perf⟩ := (hp_iff q).mp hq_hit
      have hmax := hspec.2 M0 hM0_val
      have hcard0 : matchedCard M0 = m := by
        unfold matchedCard
        have : (Finset.univ.filter (fun v : Fin m => decide (M0 v ≠ v))) = Finset.univ := by
          ext v; simp [hM0_perf v]
        simpa [Fintype.card_fin] using congrArg Finset.card this
      have hcard_le : matchedCard mateFn ≤ m := by
        unfold matchedCard
        exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
      have hmax' : matchedCard M0 ≤ matchedCard mateFn := hmax
      have hcard_eq : matchedCard mateFn = m := by omega
      intro v hv
      have hlt : matchedCard mateFn < m := by
        unfold matchedCard
        have hsub : Finset.univ.filter (fun x : Fin m => decide (mateFn x ≠ x)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => ?_⟩
          have : v ∈ Finset.univ.filter (fun x : Fin m => decide (mateFn x ≠ x)) := by rw [heq]; exact Finset.mem_univ v
          simp [hv] at this
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      omega
    obtain ⟨hY_feas, hY_card⟩ := feasible_of_padded_matching G mateFn hmate_val hmate_perf
    let Y : Finset (Fin k) := Finset.univ.filter (fun t => decide ((mateFn ⟨t.val, by omega⟩).val < k + n))
    refine ⟨Y, ?_, hY_feas, fun X hX => ?_⟩
    · unfold findMaxStateBits
      rw [show (true :: encNat k) = encNat (k + 1) from (encNat_succ k).symm]
      change iteBits (unpackFst (firstIdxAux pred (encNat (k + 1)))) _ _ = _
      rw [hfirst, unpackFst_packPair, unpackSnd_packPair]
      dsimp only [iteBits]
      rw [encNat_add, encNat_add, paddedAdjBits_spec G q,
        edmondsMaxMatchingBits_enc (paddedAdjFn_symmIrrefl G q)]
      congr 1
      unfold encMask
      apply buildRow_congr
      intro t ht
      change (match unaryLt (readPaddedIdx (encNat m) (encTable m mateFn) (encNat t)) (encNat (k + n)) with
              | true :: _ => true | _ => false) = _
      rw [readPaddedIdx_encTable mateFn ⟨t, by omega⟩, unaryLt_encNat]
      simp only [encNat_length, ht, ↓reduceDIte, Y, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      by_cases hw : (mateFn ⟨t, by omega⟩).val < k + n <;> simp [hw]
    · by_contra hlt
      have hY_c : Y.card + q = k := hY_card
      have hX_le : X.card ≤ k := by simpa using Finset.card_le_univ X
      have hq' : k - X.card < q := by omega
      have hhit' := (hp_iff (k - X.card)).mpr (padded_matching_of_feasible G X hX)
      have hfalse := hq_min (k - X.card) hq'
      rw [hfalse] at hhit'; cases hhit'

theorem findMaxStateBits_none {k n : ℕ} (G : EdgeListGraph k n)
    (hnone : ∀ X : Finset (Fin k), ¬ Feasible G.toGraph X) :
    findMaxStateBits (encNat k) (encNat n) (encEdgeListAdj G) = packPair [] [] := by
  let pred : List Bool → List Bool := fun q_u =>
    edmondsHasPerfectMatchingBits ((encNat k ++ encNat n) ++ q_u)
      (paddedAdjBits (encNat k) (encNat n) (encEdgeListAdj G) q_u)
  let p : ℕ → Bool := fun q => edmondsHasPerfectMatching (paddedAdjFn G q)
  have hfirst : firstIdxAux pred (encNat (k + 1)) =
      match (List.range (k + 1)).find? p with
      | some i => packPair [true] (encNat i)
      | none => packPair [] [] :=
    firstIdxAux_encNat pred p (k + 1) (fun i _ => by
      dsimp only [pred, p]
      rw [encNat_add, encNat_add, paddedAdjBits_spec G i,
        edmondsHasPerfectMatchingBits_enc (paddedAdjFn_symmIrrefl G i)]
      cases edmondsHasPerfectMatching (paddedAdjFn G i) <;> simp)
  have hfind : (List.range (k + 1)).find? p = none := by
    rw [range_find?_eq_none_iff]
    intro q _
    cases hp : p q
    · rfl
    · exfalso
      obtain ⟨M, hval, hperf⟩ := (edmondsHasPerfectMatching_iff (paddedAdjFn_symmIrrefl G q)).mp hp
      exact hnone _ (feasible_of_padded_matching G M hval hperf).1
  rw [hfind] at hfirst
  unfold findMaxStateBits
  rw [show (true :: encNat k) = encNat (k + 1) from (encNat_succ k).symm]
  change iteBits (unpackFst (firstIdxAux pred (encNat (k + 1)))) _ _ = _
  rw [hfirst, unpackFst_packPair]; rfl

end DeterministicPhaseCorrectness
end MMN.RandomizedQuartic
