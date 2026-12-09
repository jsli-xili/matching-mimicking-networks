/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Complete
import MMN.QuadraticLowerBound
import MMN.ConstructionCost
import MMN.DeterministicMachineBounds
import MMN.RandomizedMachine
import MMN.ExplicitInput
import MMN.AsymptoticBounds

/-!
# Main theorems

The four main results of *Polynomial-Size Matching-Mimicking Networks* are
stated directly below, followed by their supporting bounds. In `Vertex k n`,
`k` counts terminals and `n` counts internal vertices; the total order is `k + n`.

See `Definitions` for terminal states and matching equivalence, and
`Verification/Specifications.lean` for checks of the input encoding,
machine model and success event.
-/

namespace MMN

open scoped symmDiff

/-! ## Main results of the paper -/

/-- Theorem 1.1 (Polynomial-size existence).
`vertexBound k` is `B(k)` in the paper. The order of the mimicker is `k + m`. -/
theorem polynomial_size_existence (k n : ℕ) (G : SimpleGraph (Vertex k n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
      Equivalent G H ∧ k + m ≤ vertexBound k ∧ vertexBound k ≤ 58*(k+1)^4 := by
  obtain ⟨m, H, he, hs⟩ := mmn k n G
  exact ⟨m, H, he, hs, vertexBound_quartic k⟩

/-- Theorem 1.2 (Quadratic lower bound).
With `m = k / 4`, the same bipartite input forces total order at least
`m*m + (k - 4*m)` and internal order at least `m*m - 4*m` in every
mimicker. For `k ≥ 32` it also forces `k*k ≤ 128*q`, where `q` is the
internal order. No bipartiteness assumption is imposed on the mimicker. -/
theorem quadratic_size_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4)*(k/4) + (k - 4*(k/4)) ≤ k+q ∧
        (k/4)*(k/4) - 4*(k/4) ≤ q ∧
        (32 ≤ k → k*k ≤ 128*q) := by
  obtain ⟨n, G, hb, hG⟩ := quadraticLowerBound_bipartite_padded k hk
  refine ⟨n, G, hb, ?_⟩
  intro q H heq
  have h := hG q H heq
  have hq : (k/4)*(k/4) - 4*(k/4) ≤ q := by omega
  refine ⟨h, hq, ?_⟩
  intro hk32
  let m := k/4
  have hm : 8 ≤ m := by dsimp [m]; omega
  have hkm : k ≤ 8*m := by dsimp [m]; omega
  have hquad : m*m - 4*m ≤ q := hq
  have h8 := Nat.mul_le_mul_right m hm
  have hmq : m*m ≤ 2*q := by omega
  calc
    _ ≤ (8*m)*(8*m) := Nat.mul_le_mul hkm hkm
    _ = 64*(m*m) := by ring
    _ ≤ 64*(2*q) := Nat.mul_le_mul_left _ hmq
    _ = _ := by ring

section ConstructionTheorems

open RandomizedQuartic RandomizedQuartic.BitStackTM

/-!
The algorithms take a self-delimiting binary encoding of an edge list with
one additional record for every vertex, including isolated vertices.
`explicitInputSize G` is one plus the length of `encodeExplicitGraph G`.
`FiniteAlphabetMachine` fixes a finite alphabet on each stack and binary
input and output alphabets. `TM2OutputsInTimeSpace` bounds the running time
and the sum of all stack lengths at every step of the computation.

`stateBudget k r` is the sum of `k.choose j` over `0 ≤ j ≤ min k (r+2)`;
see `stateBudget_eq_sum`. The randomized output bound `outputBound k` is
`1` for `k = 0`, and `2*k + 2*d*(2*k*(k-2)+d)` otherwise, with
`d = k.choose 2` (in particular, it is `2` for `k = 1`).
See `MMN/RandomizedQuarticSpec.lean` for its definition.

The input encoding, size estimates and representation of every finite
simple graph (`exists_explicit_representation`) are in `MMN/ExplicitInput.lean`.
The machine and stack-space definitions are in `MMN/RandomizedMachineSpec.lean`
and `MMN/BitStackSpace.lean`.
-/

/-- Theorem 1.3 (Deterministic construction).
The first two conjuncts give the parameter-sensitive bounds in the original
and translated coordinates. Each machine and its cost constants are fixed
before the graph and cutoff are quantified; `r` is not encoded in the input.
The third conjunct gives the general single-exponential case. -/
theorem deterministic_construction :
    (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
       ∀ (k n r : ℕ) (G : EdgeListGraph k n),
         (∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) →
         ∃ H : GraphWithSize k,
           Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
           Nonempty (TM2OutputsInTimeSpace M.tm
             ((encodeExplicitGraph G).map M.inputAlphabet.invFun)
             (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
             (Ct*stateBudget k r*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))) ∧
    (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
       ∀ (k n r : ℕ) (G : EdgeListGraph k n) (Y : Finset (Fin k)),
         Feasible G.toGraph Y →
         (∀ X : Finset (Fin k), Feasible G.toGraph X → (X ∆ Y).card ≤ r) →
         ∃ H : GraphWithSize k,
           Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
           Nonempty (TM2OutputsInTimeSpace M.tm
             ((encodeExplicitGraph G ++ BitPolyEdmondsCorrect.encMask k
               (fun t => decide (t ∈ Y))).map M.inputAlphabet.invFun)
             (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
             (Ct*stateBudget k r*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))) ∧
    (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
       ∀ (k n : ℕ) (G : EdgeListGraph k n),
         ∃ H : GraphWithSize k,
           Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
           Nonempty (TM2OutputsInTimeSpace M.tm
             ((encodeExplicitGraph G).map M.inputAlphabet.invFun)
             (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
             (Ct*2^k*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))) :=
  ⟨explicitParameterSensitive, explicitParameterSensitiveTranslated,
    explicitSingleExponential⟩

/-- Theorem 1.4 (Randomized construction).
`b ≥ 1` is the error precision. All `2^B` tapes of length
`B = constructionBits (k+n) b` have equal probability; the bad tapes number
at most `2^B / 2^b`. A bad tape is exactly one that fails to return an
appropriately sized graph equivalent on every terminal state. The machine
halts within the polynomial time bound on every tape, and every returned
graph satisfies the size bound. The tape length is polynomial in total
order and precision, and the explicit output bound is quartic. -/
theorem randomized_construction :
    (∀ k : ℕ, outputBound k ≤ 8*(k+1)^4) ∧
    (∃ C D : ℕ, ∀ N b, constructionBits N b ≤ C*(N+b+1)^D) ∧
    (∀ bits : ℕ, Fintype.card (BitTape bits) = 2^bits) ∧
    (∃ (M : FiniteAlphabetMachine) (Ct Dt Cr Dr : ℕ),
       ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
         constructionBits (k+n) b ≤ Cr*(explicitInputSize G+b)^Dr ∧
         (explicitBadTapes G b).card*2^b ≤ 2^(constructionBits (k+n) b) ∧
         (∀ tape : BitTape (constructionBits (k+n) b), tape ∈ explicitBadTapes G b ↔
           ¬ ∃ H : GraphWithSize k, explicitRandomRun G b tape = some H ∧
             Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ outputBound k) ∧
         ∀ tape : BitTape (constructionBits (k+n) b),
           Nonempty (Turing.TM2OutputsInTime M.tm
             ((encodeRandomizedInput (explicitEdgeList G) b tape).map M.inputAlphabet.invFun)
             (some ((encodeGraphOutput (explicitRandomRun G b tape)).map M.outputAlphabet.invFun))
             (Ct*(explicitInputSize G+b)^Dt)) ∧
           ∀ H : GraphWithSize k, explicitRandomRun G b tape = some H →
             k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)) :=
  ⟨outputBound_quartic, constructionBits_polynomial, bitTape_cardinality,
    explicitRandomized⟩

end ConstructionTheorems

/-! ## Supporting size bounds -/

/-- Existence with the explicit bound `vertexBound`. -/
theorem quartic_exists (k n : ℕ) (G : SimpleGraph (Vertex k n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
      Equivalent G H ∧ k + m ≤ vertexBound k :=
  mmn k n G

/-- Uniform quartic existence bound. -/
theorem quartic_exists_uniform (k n : ℕ) (G : SimpleGraph (Vertex k n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)),
      Equivalent G H ∧ k+m ≤ 58*(k+1)^4 := by
  obtain ⟨m, H, he, hs⟩ := quartic_exists k n G
  exact ⟨m, H, he, hs.trans (vertexBound_quartic k)⟩

/-- Asymptotic internal-vertex lower bound for `k ≥ 32`. -/
theorem quadratic_lower_bound_internal (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H → k*k ≤ 128*q :=
  quadraticLowerBound_internal_asymptotic k hk

/-! ## Supporting explicit-input specifications -/

/-- Parameter-sensitive deterministic bit-time in both coordinate
systems, followed by the general single-exponential case. The definitions
in `ExplicitInput` include polynomial peak total stack space. -/
theorem construct_deterministic_explicit :
    RandomizedQuartic.ExplicitParameterSensitive ∧
    RandomizedQuartic.ExplicitParameterSensitiveTranslated ∧
    RandomizedQuartic.ExplicitSingleExponential :=
  ⟨RandomizedQuartic.explicitParameterSensitive,
    RandomizedQuartic.explicitParameterSensitiveTranslated,
    RandomizedQuartic.explicitSingleExponential⟩

/-- Polynomial bit-time and random-bit budget, bounded output size
on every tape, and simultaneous state preservation with error at most `2⁻ᵇ`. -/
theorem construct_randomized_explicit : RandomizedQuartic.ExplicitRandomized :=
  RandomizedQuartic.explicitRandomized

/-! ## Supporting bounds -/

/-- A weaker total-order consequence of `quadraticLowerBound_bipartite_padded`. -/
theorem quadratic_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H →
        (k/4 * (k/4) - 2*(k/4)) + (k - 4*(k/4)) ≤ k+q :=
  quadraticLowerBound_paper k hk

/-- Matching-oracle query bound in the original coordinates.
`stateBudget` is the binomial sum `L(k,r)`. -/
theorem construct_parameter_sensitive {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (r : ℕ)
    (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ constructionBudget k n r :=
  constructOriginal_spec oracle hok G r hr

/-- Matching-oracle query bound relative to a supplied feasible state. -/
theorem construct_parameter_sensitive_translated {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y)
    (r : ℕ) (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) :
    let R := constructTranslated oracle G Y
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (stateBudget k r) :=
  constructTranslated_spec oracle hok G Y hY r hr

/-- General deterministic matching-oracle query bound. -/
theorem construct_single_exponential {k n : ℕ}
    (oracle : MatchingOracleFamily k) (hok : MatchingOracleFamilyCorrect oracle)
    (G : EdgeListGraph k n) :
    let R := constructOriginal oracle G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (2^k) :=
  constructOriginal_exponential_queries oracle hok G

/-- Machine bounds for the underlying edge-list code, in the original and
translated coordinates and in the general case. -/
theorem construct_deterministic :
    RandomizedQuartic.DeterministicMachineBounds.ParameterSensitiveMachineRealization ∧
    RandomizedQuartic.DeterministicMachineBounds.TranslatedParameterSensitiveMachineRealization ∧
    RandomizedQuartic.DeterministicMachineBounds.SingleExponentialMachineRealization :=
  ⟨RandomizedQuartic.DeterministicMachineBounds.parameterSensitiveMachineRealization,
   RandomizedQuartic.DeterministicMachineBounds.translatedParameterSensitiveMachineRealization,
   RandomizedQuartic.DeterministicMachineBounds.singleExponentialMachineRealization⟩

/-- Machine realization and Monte Carlo semantics for the underlying edge-list code. -/
theorem construct_randomized : RandomizedQuartic.RandomizedEndpoint :=
  RandomizedQuartic.RandomizedMachine.randomizedEndpoint

end MMN
