/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedMachineSpec
import MMN.BitPolyAlgebra
import MMN.BitStackToFinTM2
import MMN.BitPolyCombinators

/-! # Bitstring program for the randomized construction

The binary input decoders invert the encodings specified in `RandomizedMachineSpec.lean`.
Initialization, the adaptive reduction loop and graph restoration together
return the encoded output of `constructFromBitTape` on each input tape.
-/
namespace MMN.RandomizedQuartic

namespace BitProgram

open BitPolyAlgebra

/-! ## Exact inverse binary I/O decoders -/

private def readUnaryLen : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (readUnaryLen xs).map fun p => (p.1 + 1, p.2)

@[simp] private theorem readUnaryLen_append (n : ℕ) (xs : List Bool) :
    readUnaryLen (List.replicate n true ++ false :: xs) = some (n, xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnaryLen (true :: (List.replicate n true ++ false :: xs)) = some (n + 1, xs)
    rw [readUnaryLen, ih]
    rfl

private theorem readUnaryLen_eq_readUnary (xs : List Bool) :
    readUnaryLen xs = AdaptiveBits.readUnary xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true => simp [readUnaryLen, AdaptiveBits.readUnary, ih]

/-- Inverse of `encodeBinaryNat`. -/
def decodeBinaryNat (xs : List Bool) : Option (ℕ × List Bool) := do
  let (len, ys) ← readUnaryLen xs
  if len ≤ ys.length then
    some (Computability.decodeNat (ys.take len), ys.drop len)
  else none

theorem decodeBinaryNat_eq_readUnary (xs : List Bool) :
    decodeBinaryNat xs =
      (AdaptiveBits.readUnary xs).bind (fun p =>
        if p.1 ≤ p.2.length then
          some (Computability.decodeNat (p.2.take p.1), p.2.drop p.1)
        else none) := by
  unfold decodeBinaryNat
  rw [readUnaryLen_eq_readUnary]
  cases AdaptiveBits.readUnary xs <;> rfl

private theorem take_append_self_len (a b : List Bool) : (a ++ b).take a.length = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs ++ b).take xs.length = x :: xs
    exact congrArg (x :: ·) ih

private theorem drop_append_self_len (a b : List Bool) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons x xs ih => exact ih

@[simp] theorem decodeBinaryNat_append (n : ℕ) (xs : List Bool) :
    decodeBinaryNat (encodeBinaryNat n ++ xs) = some (n, xs) := by
  unfold decodeBinaryNat encodeBinaryNat
  set ds := Computability.encodeNat n
  have hcat : (List.replicate ds.length true ++ [false] ++ ds) ++ xs =
      List.replicate ds.length true ++ false :: (ds ++ xs) := by
    simp [List.append_assoc]
  rw [hcat, readUnaryLen_append]
  have hle : ds.length ≤ (ds ++ xs).length := by simp
  have hdec : Computability.decodeNat (Computability.encodeNat n) = n := by
    simpa [Computability.decodeNat, Computability.encodeNat] using Computability.decode_encodeNum n
  simp [hle, take_append_self_len, drop_append_self_len, ds, hdec]

/-- Inverse of `encodeBinaryVertex`. -/
def decodeBinaryVertex (k n : ℕ) (xs : List Bool) : Option (Vertex k n × List Bool) := do
  let (i, ys) ← decodeBinaryNat xs
  if h : i < k + n then
    some ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨i, h⟩, ys)
  else none

@[simp] theorem decodeBinaryVertex_append {k n : ℕ} (v : Vertex k n) (xs : List Bool) :
    decodeBinaryVertex k n (encodeBinaryVertex v ++ xs) = some (v, xs) := by
  have hi := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).isLt
  simp [decodeBinaryVertex, encodeBinaryVertex, hi]

/-- Inverse of the edge-list flatMap in `encodeBinaryGraph`. -/
def decodeBinaryEdges (k n : ℕ) :
    ℕ → List Bool → Option (List (EdgeListGraph.Edge k n) × List Bool)
  | 0, xs => some ([], xs)
  | m + 1, xs => do
    let (a, ys) ← decodeBinaryVertex k n xs
    let (b, zs) ← decodeBinaryVertex k n ys
    let (es, ws) ← decodeBinaryEdges k n m zs
    some ((a, b) :: es, ws)

@[simp] theorem decodeBinaryEdges_append {k n : ℕ}
    (es : List (EdgeListGraph.Edge k n)) (xs : List Bool) :
    decodeBinaryEdges k n es.length
      (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) ++ xs) =
        some (es, xs) := by
  induction es generalizing xs with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    simp [decodeBinaryEdges, List.append_assoc, ih]

/-- Inverse of `encodeBinaryGraph`. -/
def decodeBinaryGraph (xs : List Bool) :
    Option ((Σ k n, EdgeListGraph k n) × List Bool) := do
  let (k, s1) ← decodeBinaryNat xs
  let (n, s2) ← decodeBinaryNat s1
  let (m, s3) ← decodeBinaryNat s2
  let (es, rest) ← decodeBinaryEdges k n m s3
  some (⟨k, n, ⟨es⟩⟩, rest)

@[simp] theorem decodeBinaryGraph_append {k n : ℕ} (G : EdgeListGraph k n) (xs : List Bool) :
    decodeBinaryGraph (encodeBinaryGraph G ++ xs) = some (⟨k, n, G⟩, xs) := by
  cases G with
  | mk es =>
    simp [decodeBinaryGraph, encodeBinaryGraph, List.append_assoc]

/-- Inverse of `encodeRandomizedInput`. -/
def decodeRandomizedInput (xs : List Bool) :
    Option (Σ k n, EdgeListGraph k n × ℕ × List Bool) := do
  let (b, s1) ← decodeBinaryNat xs
  let (⟨k, n, G⟩, rest) ← decodeBinaryGraph s1
  some ⟨k, n, G, b, rest⟩

@[simp] theorem decodeRandomizedInput_encodeRandomizedInput {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k + n) b)) :
    decodeRandomizedInput (encodeRandomizedInput G b tape) = some ⟨k, n, G, b, tape.toList⟩ := by
  simp [decodeRandomizedInput, encodeRandomizedInput, List.append_assoc]

/-! ## Polynomial input-length bound -/

private theorem encodeNat_length_le (n : ℕ) : (Computability.encodeNat n).length ≤ n := by
  have h1 := BitPolyAlgebra.encodeNatUnary_eq (List.replicate n true)
  have h2 := BitPolyAlgebra.encodeNatUnary_length_le (List.replicate n true)
  simp only [List.length_replicate] at h1 h2
  rw [← h1]
  exact h2

theorem encodeBinaryNat_length_le (n : ℕ) : (encodeBinaryNat n).length ≤ 2 * n + 1 := by
  unfold encodeBinaryNat
  have h := encodeNat_length_le n
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem encodeBinaryVertex_length_le {k n : ℕ} (v : Vertex k n) :
    (encodeBinaryVertex v).length ≤ 2 * (k + n) + 1 := by
  unfold encodeBinaryVertex
  have hi := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).isLt
  have h := encodeBinaryNat_length_le ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val
  omega

private theorem encodeBinaryEdges_length_le {k n : ℕ} (es : List (EdgeListGraph.Edge k n)) :
    (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length ≤
      es.length * (4 * (k + n) + 2) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨a, b⟩
    have ha := encodeBinaryVertex_length_le a
    have hb := encodeBinaryVertex_length_le b
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    linarith

theorem encodeBinaryGraph_length_le {k n : ℕ} (G : EdgeListGraph k n) :
    (encodeBinaryGraph G).length ≤
      2 * k + 2 * n + 2 * G.edges.length + 3 + G.edges.length * (4 * (k + n) + 2) := by
  unfold encodeBinaryGraph
  have hk := encodeBinaryNat_length_le k
  have hn := encodeBinaryNat_length_le n
  have hm := encodeBinaryNat_length_le G.edges.length
  have he := encodeBinaryEdges_length_le G.edges
  simp only [List.length_append]
  linarith

/-- The binary machine input has length polynomially bounded in
`k + n + b + G.edges.length + 1`. -/
theorem encodeRandomizedInput_length_poly :
    ∃ C D : ℕ, ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
      ∀ tape : BitTape (constructionBits (k + n) b),
        (encodeRandomizedInput G b tape).length ≤ C * (k + n + b + G.edges.length + 1) ^ D := by
  obtain ⟨Cb, Db, hCb⟩ := constructionBits_polynomial
  let D := max 2 Db
  refine ⟨Cb + 10, D, fun k n G b _ tape => ?_⟩
  let U := k + n + b + G.edges.length + 1
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hb := encodeBinaryNat_length_le b
  have hg := encodeBinaryGraph_length_le G
  have ht : tape.toList.length = constructionBits (k + n) b := tape.2
  have hbits : constructionBits (k + n) b ≤ Cb * U ^ Db :=
    (hCb (k + n) b).trans (Nat.mul_le_mul_left Cb (Nat.pow_le_pow_left (by dsimp [U]; omega) Db))
  have hbitsD : constructionBits (k + n) b ≤ Cb * U ^ D :=
    hbits.trans (Nat.mul_le_mul_left Cb (Nat.pow_le_pow_right hU (le_max_right 2 Db)))
  have hU2 : U ^ 2 ≤ U ^ D := Nat.pow_le_pow_right hU (le_max_left 2 Db)
  have hprod : G.edges.length * (4 * (k + n) + 2) ≤ 6 * U ^ 2 := by
    have h1 : G.edges.length ≤ U := by dsimp [U]; omega
    have h2 : 4 * (k + n) + 2 ≤ 6 * U := by dsimp [U]; omega
    calc
      G.edges.length * (4 * (k + n) + 2) ≤ U * (6 * U) := Nat.mul_le_mul h1 h2
      _ = 6 * U ^ 2 := by ring
  have hlin : 2 * b + 1 + (2 * k + 2 * n + 2 * G.edges.length + 3) ≤ 4 * U ^ 2 := by
    have h1 : 2 * b + 1 + (2 * k + 2 * n + 2 * G.edges.length + 3) ≤ 4 * U := by
      dsimp [U]; omega
    have hsq : U ≤ U ^ 2 := by
      calc
        U = U * 1 := (Nat.mul_one U).symm
        _ ≤ U * U := Nat.mul_le_mul_left U hU
        _ = U ^ 2 := by ring
    omega
  unfold encodeRandomizedInput
  simp only [List.length_append, ht]
  calc
    (encodeBinaryNat b).length + (encodeBinaryGraph G).length + constructionBits (k + n) b
        ≤ (2 * b + 1) + (2 * k + 2 * n + 2 * G.edges.length + 3 +
            G.edges.length * (4 * (k + n) + 2)) + Cb * U ^ D := by omega
    _ ≤ 10 * U ^ 2 + Cb * U ^ D := by omega
    _ ≤ 10 * U ^ D + Cb * U ^ D := Nat.add_le_add_right (Nat.mul_le_mul_left 10 hU2) _
    _ = (Cb + 10) * U ^ D := by ring

/-! ## Complete 3-stage bitstring program for `constructFromBitTape` -/

/-- Encode a terminal flip subset `Y : Finset (Fin k)` as a length-`k` bitmask. -/
def encodeFlipSet {k : ℕ} (Y : Finset (Fin k)) : List Bool :=
  List.ofFn (fun i : Fin k => decide (i ∈ Y))

/-- Decode a terminal flip subset from a bitmask. -/
def decodeFlipSet (k : ℕ) (bits : List Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => bits[i.val]?.getD false)

@[simp] theorem decodeFlipSet_encodeFlipSet {k : ℕ} (Y : Finset (Fin k)) :
    decodeFlipSet k (encodeFlipSet Y) = Y := by
  ext i
  simp only [decodeFlipSet, Finset.mem_filter, Finset.mem_univ, true_and, encodeFlipSet]
  simp [i.isLt]

/-- Read a fixed-length `Seed` from a raw bit list (short malformed lists read `false`). -/
def rawSliceSeed (len : ℕ) (xs : List Bool) : Seed len :=
  fun i => xs[i.val]?.getD false

/-- Stage 1: Parse the binary input, apply the `k = 0 ∧ n = 0` fast path and
polynomial header length guard, canonicalize `G`, run `initializeFromTape`,
and pack the reduction-loop arguments using linear-overhead `packPair`. -/
def initBitStage (x : List Bool) : List Bool :=
  match decodeRandomizedInput x with
  | none => [false]
  | some ⟨k, n, G, b, rawTape⟩ =>
    if k = 0 ∧ n = 0 then
      true :: true ::
        packPair []
          (packPair []
            (packPair []
              (packPair []
                (packPair []
                  (packPair (AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0)))
                    [])))))
    else if b ≤ x.length ∧ k ≤ x.length ∧ n ≤ x.length ∧ G.edges.length ≤ x.length then
      let N := 2 * (k + n)
      let width := principalWidth N (roundPrecision N b)
      let initLen := initializationBits k n width
      let initSeed := rawSliceSeed initLen (rawTape.take initLen)
      let roundTape := rawTape.drop initLen
      match initializeFromTape (canonicalInput G) width initSeed with
      | none => [false]
      | some none => true :: false :: List.replicate k true
      | some (some (Y, H)) =>
        true :: true ::
          packPair (List.replicate (reductionRounds N) true)
            (packPair (List.replicate N true)
              (packPair (List.replicate b true)
                (packPair (List.replicate k true)
                  (packPair roundTape
                    (packPair (AdaptiveBits.encodeState (some H))
                      (encodeFlipSet Y))))))
    else [false]

/-- Stage 2: Execute the bounded bitstring adaptive loop `AdaptiveBits.wordLoop`
on the packed Stage-1 payload. This stage is purely a `BitPoly` combinator
wrapper around `AdaptiveBits.wordLoop`. -/
def loopBitStage (s : List Bool) : List Bool :=
  match s with
  | [] => [false]
  | false :: _ => [false]
  | true :: rest =>
    match rest with
    | [] => [false]
    | false :: k_u => true :: false :: k_u
    | true :: payload =>
      let clock := unpackFst payload
      let r1 := unpackSnd payload
      let N_u := unpackFst r1
      let r2 := unpackSnd r1
      let b_u := unpackFst r2
      let r3 := unpackSnd r2
      let k_u := unpackFst r3
      let r4 := unpackSnd r3
      let roundTape := unpackFst r4
      let r5 := unpackSnd r4
      let initState := unpackFst r5
      let flipBits := unpackSnd r5
      let finalState := AdaptiveBits.wordLoop clock ![N_u, b_u, k_u, roundTape, initState]
      true :: true :: packPair k_u (packPair flipBits finalState)

/-- Stage 3: Decode the final graph state and flip set, restore terminal flips,
apply `checkedOutput`, and serialize with `encodeGraphOutput`. -/
def restoreBitStage (s : List Bool) : List Bool :=
  match s with
  | [] => [false]
  | false :: _ => [false]
  | true :: rest =>
    match rest with
    | [] => [false]
    | false :: k_u =>
      encodeGraphOutput (checkedOutput (some (emptyFamilyGraph k_u.length)))
    | true :: payload =>
      let k_u := unpackFst payload
      let r1 := unpackSnd payload
      let flipBits := unpackFst r1
      let finalState := unpackSnd r1
      let k := k_u.length
      let Y := decodeFlipSet k flipBits
      match AdaptiveBits.decodeState k finalState with
      | some R => encodeGraphOutput (checkedOutput (R.map (restoreEdges Y)))
      | none => [false]

/-- Complete total bitstring program realizing `constructFromBitTape`. -/
def randomizedBitProgram (x : List Bool) : List Bool :=
  restoreBitStage (loopBitStage (initBitStage x))

private theorem rawSliceSeed_take_eq {a c : ℕ} (tape : BitTape (a + c)) :
    rawSliceSeed a (tape.toList.take a) = (splitSeed a c (bitTapeEquiv (a + c) tape)).1 := by
  funext i
  unfold rawSliceSeed splitSeed bitTapeEquiv
  have hi : i.val < a := i.isLt
  have hlen : i.val < (tape.toList.take a).length := by
    rw [List.length_take]
    have ht : tape.toList.length = a + c := tape.2
    omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_take]
  change tape.1[i.val] = tape.1[(finSumFinEquiv (.inl i)).val]
  congr 1

private theorem drop_tape_toList_eq {a c : ℕ} (tape : BitTape (a + c)) :
    ∃ t2 : BitTape c,
      t2.toList = tape.toList.drop a ∧
      bitTapeEquiv c t2 = (splitSeed a c (bitTapeEquiv (a + c) tape)).2 := by
  let t2 : BitTape c := List.Vector.ofFn (fun j : Fin c => tape.get (finSumFinEquiv (.inr j)))
  refine ⟨t2, ?_, ?_⟩
  · apply List.ext_getElem
    · have ht1 : t2.toList.length = c := t2.2
      have ht : tape.toList.length = a + c := tape.2
      rw [ht1, List.length_drop, ht]
      omega
    · intro j hj1 hj2
      have hj : j < c := by
        have ht1 : t2.toList.length = c := t2.2
        omega
      have hget : t2.toList[j]'hj1 = tape.get (finSumFinEquiv (.inr ⟨j, hj⟩)) := by
        have := List.Vector.get_ofFn (fun k : Fin c => tape.get (finSumFinEquiv (.inr k))) ⟨j, hj⟩
        exact this
      rw [hget, List.getElem_drop]
      have haj : a + j < tape.1.length := by have ht := tape.2; omega
      change tape.1[(finSumFinEquiv (.inr ⟨j, hj⟩)).val] = tape.1[a + j]'haj
      congr 1
  · funext j
    simp [t2, bitTapeEquiv, splitSeed]

/-- Unconditional end-to-end semantic refinement: `randomizedBitProgram` computes
the exact serialized output of `constructFromBitTape G b tape` on every graph,
precision, and random tape (good or bad). -/

private lemma runAdaptive_cast {A Ω : Type*} (step : ℕ → A → Ω → A) {m n : ℕ} (h : m = n)
    (f : Fin m → Ω) (g : Fin n → Ω) (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) (a : A) :
    runAdaptive step m f a = runAdaptive step n g a := by
  subst h
  congr 1
  funext i
  exact hfg i

private theorem encodeBinaryNat_length_pos (a : ℕ) : 1 ≤ (encodeBinaryNat a).length := by
  unfold encodeBinaryNat
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem edges_length_le_flatMap {k n : ℕ} (es : List (EdgeListGraph.Edge k n)) :
    es.length ≤ (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h1 : 1 ≤ (encodeBinaryVertex e.1).length :=
      encodeBinaryNat_length_pos ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.1).val
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem valid_input_header_bounds {k n : ℕ} (hpos : 0 < k + n)
    (G : EdgeListGraph k n) (b : ℕ) (tape : BitTape (constructionBits (k + n) b)) :
    b ≤ (encodeRandomizedInput G b tape).length ∧
    k ≤ (encodeRandomizedInput G b tape).length ∧
    n ≤ (encodeRandomizedInput G b tape).length ∧
    G.edges.length ≤ (encodeRandomizedInput G b tape).length := by
  have ht : tape.toList.length = constructionBits (k + n) b := tape.2
  have hsq : 4 ≤ (0 + 2 * (k + n)) * (0 + 2 * (k + n)) := by nlinarith
  have hw : 2 * (2 * (k + n)) + (b + 1 + 2) ≤
      principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b) := by
    unfold principalWidth roundPrecision
    omega
  have hinit : initializationBits k n (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b)) ≤
      constructionBits (k + n) b := Nat.le_add_right _ _
  have hmul : 4 * (2 * (2 * (k + n)) + (b + 3)) ≤
      initializationBits k n (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b)) := by
    unfold initializationBits
    exact Nat.mul_le_mul hsq (by omega)
  have hlen_tape : constructionBits (k + n) b ≤ (encodeRandomizedInput G b tape).length := by
    unfold encodeRandomizedInput
    simp only [List.length_append, ht]
    omega
  have hlen_edges : G.edges.length ≤ (encodeRandomizedInput G b tape).length := by
    have he := edges_length_le_flatMap G.edges
    calc G.edges.length
        ≤ (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length := he
      _ ≤ (encodeRandomizedInput G b tape).length := by
          unfold encodeRandomizedInput encodeBinaryGraph
          simp only [List.length_append]
          omega
  refine ⟨by omega, by omega, by omega, hlen_edges⟩

private theorem runAdaptive_boundedRound_zero {Ω : Type*}
    (attempt : ℕ → GraphWithSize 0 → Ω → Option (GraphWithSize 0))
    (m : ℕ) (f : Fin m → Ω) (H : GraphWithSize 0) (hH : H.1 = 0) :
    runAdaptive (boundedRound attempt) m f (some H) = some H := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runAdaptive, ih]
    unfold boundedRound
    have hle : H.1 ≤ normalizedInternalBound 0 := by
      rw [hH]; exact Nat.zero_le _
    simp [hle]

private theorem flipEdgeListSet_zero_empty (G : EdgeListGraph 0 0) (Y : Finset (Fin 0))
    (hG : G = ⟨[]⟩) :
    (⟨_, flipEdgeListSet G Y⟩ : GraphWithSize 0) = ⟨0, ⟨[]⟩⟩ := by
  have hY : Y = ∅ := Finset.eq_empty_of_isEmpty Y
  subst hY; subst hG
  unfold flipEdgeListSet
  have hs : (∅ : Finset (Fin 0)).sort (· ≤ ·) = [] := Finset.sort_empty _
  generalize (∅ : Finset (Fin 0)).sort (· ≤ ·) = l at hs ⊢
  subst hs
  rfl

private theorem restoreEdges_zero_empty (Y : Finset (Fin 0)) :
    restoreEdges Y ⟨0, ⟨[]⟩⟩ = ⟨0, ⟨[]⟩⟩ :=
  flipEdgeListSet_zero_empty ⟨[]⟩ Y rfl

private theorem constructFromBitTape_zero (G : EdgeListGraph 0 0) (b : ℕ)
    (tape : BitTape (constructionBits (0 + 0) b)) :
    constructFromBitTape G b tape = some ⟨0, ⟨[]⟩⟩ := by
  have hcan : canonicalInput G = ⟨[]⟩ := by
    unfold canonicalInput fromAdjacency EdgeListGraph.edgeCandidates
    rfl
  have hinit : initializeFromTape (canonicalInput G)
      (principalWidth (2 * (0 + 0)) (roundPrecision (2 * (0 + 0)) b))
      (splitSeed (initializationBits 0 0 (principalWidth (2 * (0 + 0)) (roundPrecision (2 * (0 + 0)) b)))
        (reductionRounds (2 * (0 + 0)) * roundBits (2 * (0 + 0)) b)
        (bitTapeEquiv (constructionBits (0 + 0) b) tape)).1 =
      some (some (∅, ⟨0, ⟨[]⟩⟩)) := by
    unfold initializeFromTape «initialize» findDoubledState
    haveI : IsEmpty (Vertex 0 (2 * (0 + 0))) := ⟨fun x => by rcases x with x | x <;> exact Fin.elim0 x⟩
    have hdec : edgeListPrincipalDecision (doubleEdgeList (canonicalInput G))
        (drawEdges 0 (2 * (0 + 0))
          (principalWidth (2 * (0 + 0)) (roundPrecision (2 * (0 + 0)) b))
          (splitSeed (initializationBits 0 0 (principalWidth (2 * (0 + 0)) (roundPrecision (2 * (0 + 0)) b)))
            (reductionRounds (2 * (0 + 0)) * roundBits (2 * (0 + 0)) b)
            (bitTapeEquiv (constructionBits (0 + 0) b) tape)).1)
        Finset.univ = true := by
      unfold edgeListPrincipalDecision principalDecision evaluateSignedDet
      rw [decide_eq_true_iff]
      have hcard : (Finset.univ : Finset (Vertex 0 (2 * (0 + 0)))).card = 0 := by simp
      have hdet0 : ∀ (n : ℕ) (hn : n = 0) (A : Matrix (Fin n) (Fin n) ℤ), tabulatedDet A = 1 := by
        intro n hn A; subst hn; rw [tabulatedDet_eq_det]; exact Matrix.det_isEmpty
      exact ne_of_eq_of_ne (hdet0 _ hcard _) (by decide)
    have hvs : EdgeListGraph.vertices 0 (2 * (0 + 0)) = [] := rfl
    have huniv : (Finset.univ : Finset (Vertex 0 (2 * (0 + 0)))) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hdec]; simp only [ite_true, hvs, huniv, extractMatching, Option.map_some]
    congr 1; congr 1
    apply Prod.ext
    · exact Finset.eq_empty_of_isEmpty _
    · exact flipEdgeListSet_zero_empty (canonicalInput G) _ hcan
  unfold constructFromBitTape constructRandomizedEdges constructRawEdges runAfterInitializationEdges
  dsimp only
  rw [hinit]
  dsimp only
  rw [runAdaptive_boundedRound_zero _ _ _ ⟨0, ⟨[]⟩⟩ rfl]
  simp only [Option.map_some, restoreEdges_zero_empty]
  simp [checkedOutput, capResult, outputBound, canonicalSized, canonicalInput,
    fromAdjacency, EdgeListGraph.edgeCandidates]

theorem randomizedBitProgram_eq {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k + n) b)) :
    randomizedBitProgram (encodeRandomizedInput G b tape) =
      encodeGraphOutput (constructFromBitTape G b tape) := by
  by_cases hzero : k = 0 ∧ n = 0
  · rcases hzero with ⟨rfl, rfl⟩
    unfold randomizedBitProgram initBitStage
    rw [decodeRandomizedInput_encodeRandomizedInput]
    simp only [and_self, ite_true, loopBitStage, unpackFst_packPair, unpackSnd_packPair,
      AdaptiveBits.wordLoop_nil, AdaptiveBits.baseWords, restoreBitStage, List.length_nil]
    have htake : (AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0))).take
        (AdaptiveBits.stateWidth 0) =
        AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0)) := by decide
    have h0 : (![[], [], [], [], AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0))] : Fin 5 → List Bool) 0 = [] := rfl
    have h4 : (![[], [], [], [], AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0))] : Fin 5 → List Bool) 4 =
        AdaptiveBits.encodeState (some (⟨0, ⟨[]⟩⟩ : GraphWithSize 0)) := rfl
    rw [h0, h4, unpackFst_packPair, List.length_nil, htake, AdaptiveBits.decodeState_encodeState,
      constructFromBitTape_zero G b tape]
    dsimp only
    rw [Option.map_some, restoreEdges_zero_empty]
    simp [checkedOutput, capResult, outputBound, canonicalSized, canonicalInput,
      fromAdjacency, EdgeListGraph.edgeCandidates]
    rfl
  have hpos : 0 < k + n := by omega
  have hguard := valid_input_header_bounds hpos G b tape
  let N := 2 * (k + n)
  let width := principalWidth N (roundPrecision N b)
  let initLen := initializationBits k n width
  let remLen := reductionRounds N * roundBits N b
  have hsplit1 : rawSliceSeed initLen (tape.toList.take initLen) =
      (splitSeed initLen remLen (bitTapeEquiv (initLen + remLen) tape)).1 :=
    rawSliceSeed_take_eq tape
  obtain ⟨t2, ht2_list, ht2_seed⟩ := drop_tape_toList_eq (a := initLen) (c := remLen) tape
  unfold randomizedBitProgram initBitStage
  rw [decodeRandomizedInput_encodeRandomizedInput]
  dsimp only
  rw [if_neg hzero, if_pos hguard]
  change restoreBitStage (loopBitStage (
    match initializeFromTape (canonicalInput G) width
        (rawSliceSeed initLen (tape.toList.take initLen)) with
    | none => [false]
    | some none => true :: false :: List.replicate k true
    | some (some (Y, H)) =>
      true :: true ::
        packPair (List.replicate (reductionRounds N) true)
          (packPair (List.replicate N true)
            (packPair (List.replicate b true)
              (packPair (List.replicate k true)
                (packPair (tape.toList.drop initLen)
                  (packPair (AdaptiveBits.encodeState (some H))
                    (encodeFlipSet Y)))))))) =
    encodeGraphOutput (constructFromBitTape G b tape)
  rw [hsplit1]
  cases hinit : initializeFromTape (canonicalInput G) width
      (splitSeed initLen remLen (bitTapeEquiv (initLen + remLen) tape)).1 with
  | none =>
    have hinit' : initializeFromTape (canonicalInput G) (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b))
        (splitSeed (initializationBits k n (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b)))
          (reductionRounds (2 * (k + n)) * roundBits (2 * (k + n)) b)
          (bitTapeEquiv (constructionBits (k + n) b) tape)).1 = none := hinit
    simp only [loopBitStage, restoreBitStage, constructFromBitTape, constructRandomizedEdges,
      constructRawEdges, runAfterInitializationEdges, checkedOutput, capResult, encodeGraphOutput]
    rw [hinit']
    rfl
  | some init =>
    cases init with
    | none =>
      have hinit' : initializeFromTape (canonicalInput G) (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b))
          (splitSeed (initializationBits k n (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b)))
            (reductionRounds (2 * (k + n)) * roundBits (2 * (k + n)) b)
            (bitTapeEquiv (constructionBits (k + n) b) tape)).1 = some none := hinit
      simp only [loopBitStage, restoreBitStage, constructFromBitTape, constructRandomizedEdges,
        constructRawEdges, runAfterInitializationEdges]
      rw [hinit']
      dsimp only
      rw [List.length_replicate]
    | some p =>
      rcases p with ⟨Y, H⟩
      have hH : AdaptiveBits.StateBound N (some H) := by
        intro J hJ
        have hEq : H = J := Option.some.inj hJ
        rw [← hEq]
        exact initialize_encoding (canonicalInput G) _ Y H (canonicalInput_length G) hinit
      simp only [loopBitStage, unpackFst_packPair, unpackSnd_packPair]
      simp only [restoreBitStage, unpackFst_packPair, unpackSnd_packPair,
        List.length_replicate, decodeFlipSet_encodeFlipSet]
      have hloop :
          AdaptiveBits.wordLoop (List.replicate (reductionRounds N) true)
            ![List.replicate N true, List.replicate b true, List.replicate k true,
              tape.toList.drop initLen, AdaptiveBits.encodeState (some H)] =
          AdaptiveBits.encodeState
            (runAdaptive (boundedRound (globalAttempt N b)) (reductionRounds N)
              (roundSeeds (reductionRounds N) (roundBits N b)
                (splitSeed initLen remLen (bitTapeEquiv (constructionBits (k + n) b) tape)).2)
              (some H)) := by
        have ht2_list' : tape.toList.drop initLen = t2.toList := ht2_list.symm
        have ht2_seed' : (splitSeed initLen remLen (bitTapeEquiv (constructionBits (k + n) b) tape)).2 =
            bitTapeEquiv (reductionRounds N * roundBits N b) t2 := ht2_seed.symm
        rw [ht2_list', ht2_seed']
        have hlen : (List.replicate (reductionRounds N) true).length ≤ reductionRounds N := by
          simp
        have hres := AdaptiveBits.encodedLoop_result N b (reductionRounds N) t2
          (some H) hH (List.replicate (reductionRounds N) true) hlen
        have hwl : AdaptiveBits.wordLoop (List.replicate (reductionRounds N) true)
            ![List.replicate N true, List.replicate b true, List.replicate k true,
              t2.toList, AdaptiveBits.encodeState (some H)] =
            AdaptiveBits.encodedLoop N b k t2.toList (AdaptiveBits.encodeState (some H))
              (List.replicate (reductionRounds N) true) := by
          unfold AdaptiveBits.wordLoop
          simp only [List.length_replicate, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Matrix.head_cons]
        rw [hwl, hres]
        congr 1
        exact runAdaptive_cast _ List.length_replicate _ _ (fun _ => rfl) _
      rw [hloop]
      repeat (first | rw [unpackFst_packPair] | rw [unpackSnd_packPair] | rw [List.length_replicate] | rw [decodeFlipSet_encodeFlipSet] | rw [AdaptiveBits.decodeState_encodeState])
      have hinit' : initializeFromTape (canonicalInput G) (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b))
          (splitSeed (initializationBits k n (principalWidth (2 * (k + n)) (roundPrecision (2 * (k + n)) b)))
            (reductionRounds (2 * (k + n)) * roundBits (2 * (k + n)) b)
            (bitTapeEquiv (constructionBits (k + n) b) tape)).1 = some (some (Y, H)) := hinit
      simp only [constructFromBitTape, constructRandomizedEdges, constructRawEdges,
        runAfterInitializationEdges]
      rw [hinit']

/-! ## Composition in `BitPoly` and reduction of `RandomizedEndpoint` -/

/-- Stage 2 (`loopBitStage`) is in `BitPoly` whenever `AdaptiveBits.stepWords` is. -/
private def lbsPay (x : List Bool) : List Bool := x.tail.tail
private def lbsR1 (x : List Bool) : List Bool := unpackSnd (lbsPay x)
private def lbsR2 (x : List Bool) : List Bool := unpackSnd (lbsR1 x)
private def lbsR3 (x : List Bool) : List Bool := unpackSnd (lbsR2 x)
private def lbsR4 (x : List Bool) : List Bool := unpackSnd (lbsR3 x)
private def lbsR5 (x : List Bool) : List Bool := unpackSnd (lbsR4 x)
private def lbsF0 (x : List Bool) : List Bool := unpackFst (lbsPay x)
private def lbsF1 (x : List Bool) : List Bool := unpackFst (lbsR1 x)
private def lbsF2 (x : List Bool) : List Bool := unpackFst (lbsR2 x)
private def lbsF3 (x : List Bool) : List Bool := unpackFst (lbsR3 x)
private def lbsF4 (x : List Bool) : List Bool := unpackFst (lbsR4 x)
private def lbsF5 (x : List Bool) : List Bool := unpackFst (lbsR5 x)
private def lbsF6 (x : List Bool) : List Bool := unpackSnd (lbsR5 x)

theorem loopBitStage_bitPoly (hstep : BitPoly AdaptiveBits.stepWords) :
    BitPoly (fun v : Fin 1 → List Bool => loopBitStage (v 0)) := by
  have hpay : BitPoly (fun v : Fin 1 → List Bool => lbsPay (v 0)) :=
    BitPoly.tail (BitPoly.tail (BitPoly.proj 0))
  have hr1 : BitPoly (fun v : Fin 1 → List Bool => lbsR1 (v 0)) := BitPoly.unpackSnd hpay
  have hr2 : BitPoly (fun v : Fin 1 → List Bool => lbsR2 (v 0)) := BitPoly.unpackSnd hr1
  have hr3 : BitPoly (fun v : Fin 1 → List Bool => lbsR3 (v 0)) := BitPoly.unpackSnd hr2
  have hr4 : BitPoly (fun v : Fin 1 → List Bool => lbsR4 (v 0)) := BitPoly.unpackSnd hr3
  have hr5 : BitPoly (fun v : Fin 1 → List Bool => lbsR5 (v 0)) := BitPoly.unpackSnd hr4
  have hclock : BitPoly (fun v : Fin 1 → List Bool => lbsF0 (v 0)) := BitPoly.unpackFst hpay
  have hN : BitPoly (fun v : Fin 1 → List Bool => lbsF1 (v 0)) := BitPoly.unpackFst hr1
  have hb : BitPoly (fun v : Fin 1 → List Bool => lbsF2 (v 0)) := BitPoly.unpackFst hr2
  have hk : BitPoly (fun v : Fin 1 → List Bool => lbsF3 (v 0)) := BitPoly.unpackFst hr3
  have htape : BitPoly (fun v : Fin 1 → List Bool => lbsF4 (v 0)) := BitPoly.unpackFst hr4
  have hst : BitPoly (fun v : Fin 1 → List Bool => lbsF5 (v 0)) := BitPoly.unpackFst hr5
  have hfl : BitPoly (fun v : Fin 1 → List Bool => lbsF6 (v 0)) := BitPoly.unpackSnd hr5
  have hwl : BitPoly (fun v : Fin 1 → List Bool =>
      AdaptiveBits.wordLoop (lbsF0 (v 0)) ![lbsF1 (v 0), lbsF2 (v 0), lbsF3 (v 0), lbsF4 (v 0), lbsF5 (v 0)]) := by
    refine (BitPoly.comp (wordLoop_bitPoly hstep) (hs := fun i v =>
      match i with
      | ⟨0, _⟩ => lbsF0 (v 0)
      | ⟨1, _⟩ => lbsF1 (v 0)
      | ⟨2, _⟩ => lbsF2 (v 0)
      | ⟨3, _⟩ => lbsF3 (v 0)
      | ⟨4, _⟩ => lbsF4 (v 0)
      | ⟨5, _⟩ => lbsF5 (v 0)) ?_).of_eq fun v => ?_
    · intro i
      match i with
      | ⟨0, _⟩ => exact hclock
      | ⟨1, _⟩ => exact hN
      | ⟨2, _⟩ => exact hb
      | ⟨3, _⟩ => exact hk
      | ⟨4, _⟩ => exact htape
      | ⟨5, _⟩ => exact hst
    · congr 1
      funext i
      fin_cases i <;> simp [Fin.tail, Fin.succ]
  have hbranchTT := BitPoly.cons true (BitPoly.cons true (BitPoly.packPair hk (BitPoly.packPair hfl hwl)))
  have hbranchTF := BitPoly.cons true (BitPoly.cons false hpay)
  have hinner := BitPoly.cond (BitPoly.tail (BitPoly.proj 0))
    (BitPoly.const [false]) hbranchTF hbranchTT
  have houter := BitPoly.cond (BitPoly.proj 0)
    (BitPoly.const [false]) (BitPoly.const [false]) hinner
  refine houter.of_eq fun v => ?_
  cases h : v 0 with
  | nil => rfl
  | cons b rest =>
    cases b with
    | false => rfl
    | true =>
      cases rest with
      | nil => rfl
      | cons b2 rest2 =>
        cases b2 with
        | false => rfl
        | true =>
          simp only [loopBitStage, List.tail_cons, lbsPay, lbsR1, lbsR2, lbsR3, lbsR4, lbsR5,
            lbsF0, lbsF1, lbsF2, lbsF3, lbsF4, lbsF5, lbsF6]

/-- The complete 3-stage program `randomizedBitProgram` is in `BitPoly` whenever
its three stages (`initBitStage`, `AdaptiveBits.stepWords`, `restoreBitStage`)
are in `BitPoly`. -/
theorem randomizedBitProgram_bitPoly
    (hinit : BitPoly (fun v : Fin 1 → List Bool => initBitStage (v 0)))
    (hstep : BitPoly AdaptiveBits.stepWords)
    (hrest : BitPoly (fun v : Fin 1 → List Bool => restoreBitStage (v 0))) :
    BitPoly (fun v : Fin 1 → List Bool => randomizedBitProgram (v 0)) :=
  (BitPoly.comp1 hrest (BitPoly.comp1 (loopBitStage_bitPoly hstep) hinit)).of_eq fun _ => rfl

/-- A total bitstring function computable in polynomial time by a single
finite-alphabet Mathlib `FiniteAlphabetMachine`. -/
def PolyBitTM2 (f : List Bool → List Bool) : Prop :=
  ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
    ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
      Nonempty (Turing.TM2OutputsInTime M.tm
        (x.map M.inputAlphabet.invFun)
        (some ((f x).map M.outputAlphabet.invFun))
        T)

/-- Polynomial-time realization of unary `BitPoly` functions on finite-alphabet machines. -/
def BitPolySoundness : Prop :=
  ∀ f : (Fin 1 → List Bool) → List Bool, BitPoly f → PolyBitTM2 (fun x => f ![x])

/-- A polynomial-time realization of the bitstring program gives the machine bound. -/
theorem randomizedMachineRealization_of_polyBitTM2
    (hprog : PolyBitTM2 randomizedBitProgram) : RandomizedMachineRealization := by
  rcases hprog with ⟨M, Cm, Dm, hM⟩
  obtain ⟨Ci, Di, hI⟩ := encodeRandomizedInput_length_poly
  refine ⟨M, Cm * (Ci + 1) ^ Dm, Di * Dm, fun k n G b hb tape => ?_⟩
  let U := k + n + b + G.edges.length + 1
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hpow1 : 1 ≤ U ^ Di := Nat.one_le_pow Di U hU
  have hlen : (encodeRandomizedInput G b tape).length + 1 ≤ (Ci + 1) * U ^ Di := by
    have h1 := hI k n G b hb tape
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add h1 hpow1
  have hT : Cm * ((encodeRandomizedInput G b tape).length + 1) ^ Dm ≤
      Cm * (Ci + 1) ^ Dm * U ^ (Di * Dm) := by
    calc
      Cm * ((encodeRandomizedInput G b tape).length + 1) ^ Dm
          ≤ Cm * ((Ci + 1) * U ^ Di) ^ Dm :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen Dm)
      _ = Cm * ((Ci + 1) ^ Dm * (U ^ Di) ^ Dm) := by rw [Nat.mul_pow]
      _ = Cm * (Ci + 1) ^ Dm * U ^ (Di * Dm) := by rw [← Nat.pow_mul, Nat.mul_assoc]
  simpa only [randomizedBitProgram_eq G b tape] using hM (encodeRandomizedInput G b tape) _ hT

/-- The randomized machine specification follows from soundness of the algebra
and membership of the three program stages. -/
theorem randomizedEndpoint_of_four_obligations
    (hsound : BitPolySoundness)
    (hinit : BitPoly (fun v : Fin 1 → List Bool => initBitStage (v 0)))
    (hstep : BitPoly AdaptiveBits.stepWords)
    (hrest : BitPoly (fun v : Fin 1 → List Bool => restoreBitStage (v 0))) :
    RandomizedEndpoint := by
  rw [randomizedEndpoint_iff_machineRealization]
  apply randomizedMachineRealization_of_polyBitTM2
  exact hsound (fun v : Fin 1 → List Bool => randomizedBitProgram (v 0))
    (randomizedBitProgram_bitPoly hinit hstep hrest)

/-- Soundness of the bitstring algebra on `Turing.FinTM2`. -/
theorem bitPolySoundness : BitPolySoundness := fun _ hf =>
  BitStackTM.bitPoly_soundness_unconditional hf

/-- The three polynomial-time stages give the randomized machine specification. -/
theorem randomizedEndpoint_of_three_stages
    (hinit : BitPoly (fun v : Fin 1 → List Bool => initBitStage (v 0)))
    (hstep : BitPoly AdaptiveBits.stepWords)
    (hrest : BitPoly (fun v : Fin 1 → List Bool => restoreBitStage (v 0))) :
    RandomizedEndpoint :=
  randomizedEndpoint_of_four_obligations bitPolySoundness hinit hstep hrest

end BitProgram
end MMN.RandomizedQuartic
