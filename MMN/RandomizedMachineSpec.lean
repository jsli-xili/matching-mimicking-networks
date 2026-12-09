/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.MatchingExecutionCounts
import Mathlib.Computability.TuringMachine.Computable

/-!
# Machine specification of randomized construction

Binary graph encodings, polynomial worst-case time and finite-tape error bounds.
-/
namespace MMN.RandomizedQuartic

/-- Self-delimiting binary natural: unary length, separator, binary digits
(using Mathlib's binary encoding). -/
def encodeBinaryNat (n : ℕ) : List Bool :=
  let ds := Computability.encodeNat n
  List.replicate ds.length true ++ [false] ++ ds

/-- Vertex index in the canonical terminal-then-internal order. -/
def encodeBinaryVertex {k n : ℕ} (v : Vertex k n) : List Bool :=
  encodeBinaryNat ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)) v).val

/-- Self-delimiting binary vertex counts followed by the raw edge list. -/
def encodeBinaryGraph {k n : ℕ} (G : EdgeListGraph k n) : List Bool :=
  encodeBinaryNat k ++ encodeBinaryNat n ++ encodeBinaryNat G.edges.length ++
    G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)

def encodeRandomizedInput {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) : List Bool :=
  encodeBinaryNat b ++ encodeBinaryGraph G ++ tape.toList

/-- Output encoding with explicit failure tag (`[false]`) vs. success (`true :: ...`). -/
def encodeGraphOutput {k : ℕ} : Option (GraphWithSize k) → List Bool
  | none => [false]
  | some H => true :: encodeBinaryGraph H.2

/-- A fixed `Turing.FinTM2` machine whose every stack has a finite alphabet,
with `Bool` input and output alphabets. -/
structure FiniteAlphabetMachine where
  tm : Turing.FinTM2
  finiteStackAlphabet : ∀ i : tm.K, Fintype (tm.Γ i)
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

/-- Worst-case polynomial bit-time realization of `constructFromBitTape` on a
fixed finite-alphabet `Turing.FinTM2` across all inputs and random tapes.
The bound is polynomial in the graph order, raw edge-list length and error
precision `b`. -/
def RandomizedMachineRealization : Prop :=
  ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
      ∀ tape : BitTape (constructionBits (k+n) b),
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeRandomizedInput G b tape).map M.inputAlphabet.invFun)
          (some ((encodeGraphOutput (constructFromBitTape G b tape)).map
            M.outputAlphabet.invFun))
          (C*(k+n+b+G.edges.length+1)^D))

/-- Monte Carlo error bound, quartic size bound, and simultaneous preservation
of all `2^k` terminal states on every good random tape. -/
def RandomizedSemantics {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ) : Prop :=
  (badBitTapes G b).card * 2^b ≤ 2^(constructionBits (k+n) b) ∧
  (∀ tape : BitTape (constructionBits (k+n) b),
    tape ∈ badBitTapes G b ↔ ¬ Good G.toGraph (decodeOutput (constructFromBitTape G b tape))) ∧
  (∀ (tape : BitTape (constructionBits (k+n) b)) (H : GraphWithSize k),
    constructFromBitTape G b tape = some H →
    k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)) ∧
  (∀ tape : BitTape (constructionBits (k+n) b), tape ∉ badBitTapes G b →
    ∃ H : GraphWithSize k, constructFromBitTape G b tape = some H ∧
      Equivalent G.toGraph H.2.toGraph)

theorem randomized_semantics {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ) :
    RandomizedSemantics G b := by
  classical
  unfold RandomizedSemantics
  refine ⟨badBitTapes_bound G b, mem_badBitTapes G b,
    constructFromBitTape_size G b, ?_⟩
  intro tape ht
  have hg : Good G.toGraph (decodeOutput (constructFromBitTape G b tape)) := by
    by_contra hn
    exact ht ((mem_badBitTapes G b tape).mpr hn)
  cases hH : constructFromBitTape G b tape with
  | none => simp [hH,decodeOutput,Good] at hg
  | some H =>
    refine ⟨H, rfl, ?_⟩
    have hh : Good G.toGraph (decodeOutput (some H)) := by
      simpa only [hH] using hg
    exact hh.1

/-- The randomized construction: machine realization, polynomial random-bit
budget, and simultaneous Monte Carlo semantics. -/
def RandomizedEndpoint : Prop :=
  RandomizedMachineRealization ∧ PolynomialBudget constructionBits ∧
    ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b → RandomizedSemantics G b

theorem randomizedEndpoint_iff_machineRealization :
    RandomizedEndpoint ↔ RandomizedMachineRealization :=
  ⟨fun h => h.1, fun h => ⟨h, constructionBits_polynomial, fun _ _ G b _ => randomized_semantics G b⟩⟩

end MMN.RandomizedQuartic
