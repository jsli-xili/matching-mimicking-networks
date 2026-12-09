/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.MatchingExecutionCounts

/-! # Bounded recursion on the serialized adaptive state

Expresses the randomized reduction loop by bounded recursion on a bit-string
clock, maintaining a uniform polynomial width bound on every intermediate
serialized graph state.
-/
namespace MMN.RandomizedQuartic

namespace AdaptiveBits

private def unaryNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (readUnary xs).map fun p => (p.1+1,p.2)

@[simp] private theorem readUnary_append (n : ℕ) (xs : List Bool) :
    readUnary (unaryNat n ++ xs) = some (n,xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : unaryNat (n+1) ++ xs = true :: (unaryNat n ++ xs) := by
      simp [unaryNat,List.replicate_succ]
    rw [he,readUnary,ih]; rfl

@[simp] private theorem unaryNat_length (n : ℕ) : (unaryNat n).length = n+1 := by
  simp [unaryNat]

private def unaryVertex {k n : ℕ} (v : Vertex k n) : List Bool :=
  unaryNat ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)) v).val

def readVertex (k n : ℕ) (xs : List Bool) : Option (Vertex k n × List Bool) := do
  let (i,ys) ← readUnary xs
  if h : i < k+n then
    some ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)).symm ⟨i,h⟩,ys)
  else none

@[simp] private theorem readVertex_append {k n : ℕ} (v : Vertex k n) (xs : List Bool) :
    readVertex k n (unaryVertex v ++ xs) = some (v,xs) := by
  have hi := ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)) v).isLt
  simp [readVertex,unaryVertex,hi]

private theorem unaryVertex_length_le {k n N : ℕ} (v : Vertex k n) (h : k+n ≤ N) :
    (unaryVertex v).length ≤ N+1 := by
  have hi := ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)) v).isLt
  simp only [unaryVertex,unaryNat_length]
  omega

private def unaryEdges {k n : ℕ} : List (EdgeListGraph.Edge k n) → List Bool
  | [] => []
  | (a,b) :: es => unaryVertex a ++ unaryVertex b ++ unaryEdges es

def readEdges (k n : ℕ) : ℕ → List Bool → Option (List (EdgeListGraph.Edge k n) × List Bool)
  | 0,xs => some ([],xs)
  | m+1,xs => do
    let (a,ys) ← readVertex k n xs
    let (b,zs) ← readVertex k n ys
    let (es,ws) ← readEdges k n m zs
    some ((a,b)::es,ws)

@[simp] private theorem readEdges_append {k n : ℕ} (es : List (EdgeListGraph.Edge k n))
    (xs : List Bool) : readEdges k n es.length (unaryEdges es ++ xs) = some (es,xs) := by
  induction es generalizing xs with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp [unaryEdges,readEdges,List.append_assoc,ih]

private theorem unaryEdges_length_le {k n N : ℕ} (es : List (EdgeListGraph.Edge k n))
    (h : k+n ≤ N) : (unaryEdges es).length ≤ es.length*(2*(N+1)) := by
  induction es with
  | nil => simp [unaryEdges]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have ha := unaryVertex_length_le a h
    have hb := unaryVertex_length_le b h
    simp only [unaryEdges,List.length_append,List.length_cons,Nat.succ_mul]
    linarith

/-- Serialized intermediate graph state using unary labels. -/
def encodeState {k : ℕ} : Option (GraphWithSize k) → List Bool
  | none => [false]
  | some H => true :: (unaryNat H.1 ++ unaryNat H.2.edges.length ++ unaryEdges H.2.edges)

/-- Decodes a serialized intermediate state, ignoring trailing padding bits. -/
def decodeState (k : ℕ) : List Bool → Option (Option (GraphWithSize k))
  | [] => none
  | false :: _ => some none
  | true :: xs => do
    let (n,ys) ← readUnary xs
    let (m,zs) ← readUnary ys
    let (es,_) ← readEdges k n m zs
    some (some ⟨n,⟨es⟩⟩)

@[simp] theorem decodeState_encodeState {k : ℕ} (H : Option (GraphWithSize k)) :
    decodeState k (encodeState H) = some H := by
  cases H with
  | none => rfl
  | some H =>
    rcases H with ⟨n,G⟩
    cases G with
    | mk es =>
      have he : readEdges k n es.length (unaryEdges es) = some (es,[]) := by
        simpa using readEdges_append es []
      simp [decodeState,encodeState,List.append_assoc,he]

/-- Representation-size invariant for intermediate serialized states. -/
def StateBound {k : ℕ} (N : ℕ) (H : Option (GraphWithSize k)) : Prop :=
  ∀ J, H = some J → BoundedEncoding N J

/-- Uniform polynomial bit-width bound on serialized states. -/
def stateWidth (N : ℕ) : ℕ := 5*(N+1)^3

private theorem rawStateWidth_le (N : ℕ) :
    1+(N+1)+(N*N+1)+N*N*(2*(N+1)) ≤ stateWidth N := by
  unfold stateWidth
  nlinarith [Nat.zero_le (N^2),Nat.zero_le (N^3)]

theorem encodeState_length_le {k N : ℕ} (H : Option (GraphWithSize k))
    (h : StateBound N H) : (encodeState H).length ≤ stateWidth N := by
  cases H with
  | none =>
    change 1 ≤ stateWidth N
    have hb := rawStateWidth_le N
    omega
  | some H =>
    have hH := h H rfl
    have hN : k+H.1 ≤ N := hH.1
    have hm : H.2.edges.length ≤ N*N := hH.2.trans (Nat.mul_le_mul hN hN)
    have he := (unaryEdges_length_le H.2.edges hN).trans
      (Nat.mul_le_mul_right (2*(N+1)) hm)
    apply le_trans _ (rawStateWidth_le N)
    simp only [encodeState,List.length_cons,List.length_append,unaryNat_length]
    omega

/-- Decodes and clamps a state bit-string, rejecting malformed or oversized states. -/
def clampState (N k : ℕ) (s : List Bool) : Option (GraphWithSize k) :=
  match decodeState k s with
  | some (some H) =>
    if k+H.1 ≤ N ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1) then some H else none
  | _ => none

theorem clampState_bound (N k : ℕ) (s : List Bool) : StateBound N (clampState N k s) := by
  intro J hJ
  cases h : decodeState k s with
  | none => simp [clampState,h] at hJ
  | some o =>
    cases o with
    | none => simp [clampState,h] at hJ
    | some H =>
      by_cases hb : k+H.1 ≤ N ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)
      · have he : H = J := by simpa [clampState,h,hb] using hJ
        rw [← he]
        exact hb
      · simp [clampState,h,hb] at hJ

theorem clampState_result {k : ℕ} (N : ℕ) (H : Option (GraphWithSize k))
    (h : StateBound N H) : clampState N k (encodeState H) = H := by
  cases H with
  | none => rfl
  | some H =>
    have hb : k+H.1 ≤ N ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1) := h H rfl
    simp [clampState,hb]

/-- Extracts the `j`-th round seed block from a flat tape bit-string. -/
def rawRoundSeed (N b : ℕ) (tape : List Bool) (j : ℕ) : Seed (roundBits N b) :=
  fun i => (tape[i.val + roundBits N b * j]?).getD false

theorem rawRoundSeed_value (N b rounds : ℕ) (t : BitTape (rounds*roundBits N b))
    (j : Fin rounds) : rawRoundSeed N b t.toList j.val =
      roundSeeds rounds (roundBits N b) (bitTapeEquiv _ t) j := by
  funext i
  have hidx : (finProdFinEquiv (j, i)).val = i.val + roundBits N b * j.val := by
    simp [finProdFinEquiv, Nat.mul_comm]
  have hlt : i.val + roundBits N b * j.val < t.toList.length := by
    have ht : t.toList.length = rounds * roundBits N b := t.2
    rw [ht, ← hidx]; exact (finProdFinEquiv (j, i)).isLt
  simp only [rawRoundSeed, List.getElem?_eq_getElem hlt, Option.getD_some,
    roundSeeds, bitTapeEquiv, Equiv.coe_fn_mk]
  change t.1[i.val + roundBits N b * j.val] = t.1[(finProdFinEquiv (j, i)).val]
  congr 1

/-- One serialized reduction round, total on arbitrary bit-strings. -/
def encodedStep (N b k : ℕ) (tape : List Bool) (j : ℕ) (s : List Bool) : List Bool :=
  encodeState (boundedRound (globalAttempt N b) j (clampState N k s) (rawRoundSeed N b tape j))

theorem encodedStep_result {k : ℕ} (N b j : ℕ) (tape : List Bool)
    (H : Option (GraphWithSize k)) (h : StateBound N H) :
    encodedStep N b k tape j (encodeState H) =
      encodeState (boundedRound (globalAttempt N b) j H (rawRoundSeed N b tape j)) := by
  unfold encodedStep
  rw [clampState_result N H h]

theorem encodedStep_length_le (N b k : ℕ) (tape : List Bool) (j : ℕ) (s : List Bool) :
    (encodedStep N b k tape j s).length ≤ stateWidth N := by
  unfold encodedStep
  apply encodeState_length_le
  intro J hJ
  have hcl := clampState_bound N k s
  cases hc : clampState N k s with
  | none => simp [boundedRound, hc] at hJ
  | some H =>
    by_cases hs : H.1 ≤ normalizedInternalBound k
    · have he : H = J := by simpa [boundedRound, hc, hs] using hJ
      rw [← he]; exact hcl H hc
    · have hstep : globalAttempt N b j H (rawRoundSeed N b tape j) = some J := by
        simpa [boundedRound, hc, hs] using hJ
      exact globalAttempt_encoding N b j H J _ hstep

/-- Bounded clock-driven recursion over serialized states. -/
def encodedLoop (N b k : ℕ) (tape start : List Bool) : List Bool → List Bool
  | [] => start.take (stateWidth N)
  | _ :: clock => encodedStep N b k tape clock.length (encodedLoop N b k tape start clock)

theorem encodedLoop_length_le (N b k : ℕ) (tape start clock : List Bool) :
    (encodedLoop N b k tape start clock).length ≤ stateWidth N := by
  cases clock with
  | nil =>
    change (start.take (stateWidth N)).length ≤ stateWidth N
    rw [List.length_take]
    omega
  | cons bit clock => exact encodedStep_length_le N b k tape clock.length _

theorem encodedLoop_result {k : ℕ} (N b rounds : ℕ) (t : BitTape (rounds*roundBits N b))
    (H : Option (GraphWithSize k)) (hH : StateBound N H) (clock : List Bool)
    (hc : clock.length ≤ rounds) :
    encodedLoop N b k t.toList (encodeState H) clock =
      encodeState (runAdaptive (boundedRound (globalAttempt N b)) clock.length
        (fun i => roundSeeds rounds (roundBits N b) (bitTapeEquiv _ t) (Fin.castLE hc i)) H) := by
  induction clock with
  | nil =>
    change (encodeState H).take (stateWidth N) = encodeState H
    exact List.take_of_length_le (encodeState_length_le H hH)
  | cons bit clock ih =>
    have hc' : clock.length ≤ rounds := by
      simp only [List.length_cons] at hc
      omega
    let draws : Fin (clock.length+1) → Seed (roundBits N b) :=
      fun i => roundSeeds rounds (roundBits N b) (bitTapeEquiv _ t) (Fin.castLE hc i)
    let Y := runAdaptive (boundedRound (globalAttempt N b)) clock.length (Fin.init draws) H
    have hY : StateBound N Y := adaptive_encoding N b clock.length (Fin.init draws) H hH
    have hprev := ih hc'
    have hd' : (fun i : Fin clock.length => roundSeeds rounds (roundBits N b)
        (bitTapeEquiv _ t) (Fin.castLE hc' i)) = Fin.init draws := by
      funext i
      rfl
    rw [hd'] at hprev
    change encodedLoop N b k t.toList (encodeState H) clock = encodeState Y at hprev
    have hd := rawRoundSeed_value N b rounds t (Fin.castLE hc (Fin.last clock.length))
    change rawRoundSeed N b t.toList clock.length = draws (Fin.last clock.length) at hd
    change encodedStep N b k t.toList clock.length
      (encodedLoop N b k t.toList (encodeState H) clock) =
        encodeState (boundedRound (globalAttempt N b) clock.length Y (draws (Fin.last clock.length)))
    rw [hprev,encodedStep_result N b clock.length t.toList Y hY,hd]

def baseWords (v : Fin 5 → List Bool) : List Bool :=
  (v 4).take (stateWidth (v 0).length)

def stepWords (v : Fin 7 → List Bool) : List Bool :=
  encodedStep (v 2).length (v 3).length (v 4).length (v 5) (v 0).length (v 1)

def wordLoop (clock : List Bool) (v : Fin 5 → List Bool) : List Bool :=
  encodedLoop (v 0).length (v 1).length (v 2).length (v 3) (v 4) clock

@[simp] theorem wordLoop_nil (v : Fin 5 → List Bool) : wordLoop [] v = baseWords v := rfl

theorem wordLoop_cons (bit : Bool) (clock : List Bool) (v : Fin 5 → List Bool) :
    wordLoop (bit::clock) v = stepWords (Fin.cons clock (Fin.cons (wordLoop clock v) v)) := by
  rfl

theorem wordLoop_length_le (clock : List Bool) (v : Fin 5 → List Bool) :
    (wordLoop clock v).length ≤ 5*((v 0).length+1)^3 :=
  encodedLoop_length_le _ _ _ _ _ _

end AdaptiveBits
end MMN.RandomizedQuartic
