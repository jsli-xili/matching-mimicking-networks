import MMN

/-!
# Specifications of the main results

These checks expose the mathematical statements and the computational model
by expanding definitions and applying the public theorems.
-/
namespace MMN.Verification
open MMN MMN.RandomizedQuartic MMN.RandomizedQuartic.DeterministicMachineBounds
open MMN.RandomizedQuartic.BitStackTM
open scoped symmDiff BigOperators

/-!
## Matching semantics

`Vertex k n` consists of `k` labeled terminals and `n` internal vertices.
A state retains all internal vertices and exactly its selected terminals.
`Equivalent` quantifies over every terminal state.
-/

example {k n : ℕ} (X : Finset (Fin k)) :
    retained (n := n) X = {v : Fin k ⊕ Fin n | match v with
      | Sum.inl t => t ∈ X
      | Sum.inr _ => True} := rfl

example {k n m : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (H : SimpleGraph (Fin k ⊕ Fin m)) : Equivalent G H =
    (∀ X : Finset (Fin k),
      (∃ M : (G.induce {v | match v with
        | Sum.inl t => t ∈ X
        | Sum.inr _ => True}).Subgraph, M.IsPerfectMatching) ↔
      (∃ M : (H.induce {v | match v with
        | Sum.inl t => t ∈ X
        | Sum.inr _ => True}).Subgraph, M.IsPerfectMatching)) := rfl

example {V : Type*} (G : SimpleGraph V) (S : Set V) : MatchingOn G S =
    (∃ f : V → V, (∀ v, f (f v) = v) ∧ ∀ v ∈ S, G.Adj v (f v) ∧ f v ∈ S) := rfl

example {k n : ℕ} (G : EdgeListGraph k n) (x y : Vertex k n) :
    G.toGraph.Adj x y = (x ≠ y ∧ ((x,y) ∈ G.edges ∨ (y,x) ∈ G.edges)) := rfl

/-!
## Size bounds (Theorems 1.1 and 1.2)

The explicit existence bound and both forms of the quadratic lower bound.
The exact statements are also checked by the statement locks and axiom audit.
-/

example (k : ℕ) : vertexBound k =
    if k = 0 then 1 else 2*k + 2*k.choose 2*((5*k).choose 2 + 3*k) := rfl

example (k n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin k ⊕ Fin m)),
      (∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X) ∧ k+m ≤ 58*(k+1)^4 :=
  quartic_exists_uniform k n G

example (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Fin k ⊕ Fin q)),
        (∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X) → k*k ≤ 128*q :=
  quadratic_lower_bound_internal k hk

example (k n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin k ⊕ Fin m)),
      (∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X) ∧
      k+m ≤ (if k = 0 then 1 else 2*k+2*k.choose 2*((5*k).choose 2+3*k)) ∧
      (if k = 0 then 1 else 2*k+2*k.choose 2*((5*k).choose 2+3*k)) ≤ 58*(k+1)^4 :=
  polynomial_size_existence k n G

example (k : ℕ) (hk : 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Fin k ⊕ Fin q)),
        (∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X) →
        (k/4)*(k/4) + (k - 4*(k/4)) ≤ k+q ∧
        (k/4)*(k/4) - 4*(k/4) ≤ q ∧
        (32 ≤ k → k*k ≤ 128*q) :=
  quadratic_size_lower_bound k hk

/-!
## Input and machine model

The explicit input appends a vertex record `(v,v)` for each vertex, including
isolated vertices. These records do not add loops to the simple graph.
The input length parameter is one plus the length of `encodeExplicitGraph G`.
A time-space witness bounds the sum of all stack lengths at every step.
-/

example {k n : ℕ} (G : EdgeListGraph k n) : encodeBinaryGraph G =
    encodeBinaryNat k ++ encodeBinaryNat n ++ encodeBinaryNat G.edges.length ++
      G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2) := rfl

example {k n : ℕ} (G : EdgeListGraph k n) :
    (explicitEdgeList G).toGraph = G.toGraph ∧
      k+n+G.edges.length+1 ≤ (encodeExplicitGraph G).length+1 :=
  ⟨explicitEdgeList_toGraph G, explicitInputSize_lower G⟩

example (tm : Turing.FinTM2) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) :
    tm2CfgSpace tm c = (letI := tm.kFin; ∑ k : tm.K, (c.stk k).length) := rfl

example (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀))
    (o : Option (List (tm.Γ tm.k₁))) (T S : ℕ) :
    Nonempty (TM2OutputsInTimeSpace tm l o T S) ↔
    ∃ h : Turing.TM2OutputsInTime tm l o T,
      ∀ s ≤ h.steps, ∀ c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ,
        (flip bind tm.step)^[s] (some (Turing.initList tm l)) = some c →
        (letI := tm.kFin; ∑ j : tm.K, (c.stk j).length) ≤ S := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.toTime, h.space_le⟩
  · rintro ⟨h, hs⟩
    exact ⟨⟨h, hs⟩⟩

/-!
## Deterministic construction (Theorem 1.3)

The finite machine and cost constants are quantified before all graph inputs.
The cutoff `r` is a hypothesis on states, rather than a machine input.
The translated input also includes the supplied feasible-state mask.
-/

example (k r : ℕ) : stateBudget k r =
    ∑ j ∈ Finset.range (min k (r+2)+1), k.choose j := stateBudget_eq_sum k r

example {k n : ℕ} (G : EdgeListGraph k n) (Y : Finset (Fin k)) (r : ℕ) :
    StateCap G Y r = (∀ Z : Finset (Fin k), Feasible G.toGraph (Z ∆ Y) → Z.card ≤ r) := rfl

example : ExplicitParameterSensitive =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n),
      (∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeExplicitGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct*stateBudget k r*((encodeExplicitGraph G).length+1)^Dt)
          (Cs*((encodeExplicitGraph G).length+1)^Ds))) := rfl

example : ExplicitParameterSensitiveTranslated =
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
          (Ct*stateBudget k r*((encodeExplicitGraph G).length+1)^Dt)
          (Cs*((encodeExplicitGraph G).length+1)^Ds))) := rfl

example : ExplicitSingleExponential =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n),
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph (⟨G.edges ++ (EdgeListGraph.vertices k n).map (fun v => (v,v))⟩ : EdgeListGraph k n)).map
            M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct*2^k*((encodeExplicitGraph G).length+1)^Dt)
          (Cs*((encodeExplicitGraph G).length+1)^Ds))) := rfl

example : ExplicitParameterSensitive ∧ ExplicitParameterSensitiveTranslated ∧
    ExplicitSingleExponential := deterministic_construction

/-!
## Randomized construction (Theorem 1.4)

For a fixed precision `b`, the uniform sample space is all binary tapes of
the specified length. Failure includes absent, inequivalent or oversized
outputs. The cardinality inequality bounds the probability of failure by
`2⁻ᵇ`; the time and returned-graph size bounds apply to every tape.
-/

example (k : ℕ) : outputBound k =
    if k = 0 then 1 else 2*k + 2*k.choose 2*(2*k*(k-2)+k.choose 2) := rfl

example {k n : ℕ} (G : SimpleGraph (Vertex k n)) (H : Output k) :
    Good G H = (match H with
    | none => False
    | some ⟨m, J⟩ => (∀ X : Finset (Fin k), Feasible G X ↔ Feasible J X) ∧
        k+m ≤ outputBound k) := by cases H <;> rfl

example (bits : ℕ) : BitTape bits = List.Vector Bool bits := rfl

example (bits : ℕ) : Fintype.card (BitTape bits) = 2^bits := bitTape_cardinality bits

example {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) :
    encodeRandomizedInput G b tape = encodeBinaryNat b ++ encodeBinaryGraph G ++ tape.toList := rfl

example : ExplicitRandomized =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cr Dr : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
      constructionBits (k+n) b ≤ Cr*((encodeExplicitGraph G).length+1+b)^Dr ∧
      (explicitBadTapes G b).card*2^b ≤ 2^(constructionBits (k+n) b) ∧
      (∀ tape : List.Vector Bool (constructionBits (k+n) b), tape ∈ explicitBadTapes G b ↔
        ¬ ∃ H : GraphWithSize k, constructFromBitTape (explicitEdgeList G) b tape = some H ∧
          Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ outputBound k) ∧
      ∀ tape : List.Vector Bool (constructionBits (k+n) b),
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeRandomizedInput (explicitEdgeList G) b tape).map M.inputAlphabet.invFun)
          (some ((encodeGraphOutput (constructFromBitTape (explicitEdgeList G) b tape)).map
            M.outputAlphabet.invFun))
          (Ct*((encodeExplicitGraph G).length+1+b)^Dt)) ∧
        ∀ H : GraphWithSize k, constructFromBitTape (explicitEdgeList G) b tape = some H →
          k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)) := rfl

example : ExplicitRandomized := randomized_construction.2.2.2

/-!
## Supporting specifications

Underlying existence statements, edge-list machine bounds, tape allocation
and matching-oracle bounds used in the explicit-input constructions.
-/

example : MMNStatement =
  (∀ (k n : ℕ) (G : SimpleGraph (Fin k ⊕ Fin n)),
    ∃ (m : ℕ) (H : SimpleGraph (Fin k ⊕ Fin m)),
      (∀ X : Finset (Fin k), Feasible G X ↔ Feasible H X) ∧
      k+m ≤ (if k = 0 then 1 else 2*k+2*k.choose 2*((5*k).choose 2+3*k))) := rfl

example : QuadraticLowerBound =
  (∀ m : ℕ, 0 < m → ∃ (n : ℕ) (G : SimpleGraph (Fin (4*m) ⊕ Fin n)),
    ∀ (q : ℕ) (H : SimpleGraph (Fin (4*m) ⊕ Fin q)),
      (∀ X : Finset (Fin (4*m)), Feasible G X ↔ Feasible H X) →
      m*m ≤ 4*m+q+2*m) := rfl

example {k n : ℕ} (G : SimpleGraph (Vertex k n)) : IsExtremal G =
    ((∀ {m : ℕ} (H : SimpleGraph (Vertex k m)), Equivalent G H → n ≤ m) ∧
      (∀ H : SimpleGraph (Vertex k n), G < H → ¬ Equivalent G H)) := rfl

example : ParameterSensitiveMachineRealization =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n),
      (∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * stateBudget k r * (k+n+G.edges.length+1)^Dt)
          (Cs * (k+n+G.edges.length+1)^Ds))) := rfl

example : TranslatedParameterSensitiveMachineRealization =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n) (Y : Finset (Fin k)),
      Feasible G.toGraph Y →
      (∀ Z : Finset (Fin k), Feasible G.toGraph (Z ∆ Y) → Z.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph G ++ BitPolyEdmondsCorrect.encMask k
            (fun t => decide (t ∈ Y))).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * stateBudget k r * (k+n+G.edges.length+1)^Dt)
          (Cs * (k+n+G.edges.length+1)^Ds))) := rfl

example : SingleExponentialMachineRealization =
  (∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n),
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * 2^k * (k+n+G.edges.length+1)^Dt)
          (Cs * (k+n+G.edges.length+1)^Ds))) := rfl

example : RandomizedMachineRealization =
  (∃ (M : FiniteAlphabetMachine) (C D : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
      ∀ tape : BitTape (constructionBits (k+n) b),
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeRandomizedInput G b tape).map M.inputAlphabet.invFun)
          (some ((encodeGraphOutput (constructFromBitTape G b tape)).map
            M.outputAlphabet.invFun))
          (C*(k+n+b+G.edges.length+1)^D))) := rfl

example : RandomizedEndpoint =
  (RandomizedMachineRealization ∧
    (∃ C D : ℕ, ∀ N b, constructionBits N b ≤ C*(N+b+1)^D) ∧
    ∀ (k n : ℕ) (G : EdgeListGraph k n) (b : ℕ), 1 ≤ b →
    ((badBitTapes G b).card * 2^b ≤ 2^(constructionBits (k+n) b) ∧
      (∀ tape : BitTape (constructionBits (k+n) b),
        tape ∈ badBitTapes G b ↔ ¬ Good G.toGraph (decodeOutput (constructFromBitTape G b tape))) ∧
      (∀ (tape : BitTape (constructionBits (k+n) b)) (H : GraphWithSize k),
        constructFromBitTape G b tape = some H →
        k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)) ∧
      (∀ tape : BitTape (constructionBits (k+n) b), tape ∉ badBitTapes G b →
        ∃ H : GraphWithSize k, constructFromBitTape G b tape = some H ∧
        Equivalent G.toGraph H.2.toGraph))) := rfl

example (N b : ℕ) : constructionBits N b =
    (let M := 2*N
     let R := (M+1)*(M*M+1)
     let e := b+1+(Nat.log2 (R+1)+1)
     let U := M*M*(2*M+1)
     let W := M*M*(2*M+2*M*M)*2
     let J := (1+2*M*M)*(M+U)
     let t := 2*M+(Nat.log2 (2*M+U+1)+1)+(e+2)
     let a := Nat.log2 (W+1)+1
     let L := e+3
     let c := (Nat.log2 (L*J+1)+1)+(e+3)
     (0+2*N)*(0+2*N)*t + R*((0+M)*(0+M)*t + (L*((0+M)*(0+M)*a+(0+M)*(0+M)*c)+((0+2*M)*(0+2*M))*t))) := rfl

example {k n : ℕ} (G : EdgeListGraph k n) (r : ℕ)
    (hr : ∀ X, Feasible G.toGraph X → X.card ≤ r) :
    let R := constructOriginal (Edmonds.edmondsOracleFamily k) G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ constructionBudget k n r :=
  construct_parameter_sensitive _ (Edmonds.edmondsOracleFamily_correct k) G r hr

example {k n : ℕ} (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (hY : Feasible G.toGraph Y) (r : ℕ)
    (hr : ∀ X, Feasible G.toGraph X → (X ∆ Y).card ≤ r) :
    let R := constructTranslated (Edmonds.edmondsOracleFamily k) G Y
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k (n+k) + (n+k+1)*roundBudget (k+n+k) (stateBudget k r) :=
  construct_parameter_sensitive_translated _ (Edmonds.edmondsOracleFamily_correct k) G Y hY r hr

example {k n : ℕ} (G : EdgeListGraph k n) :
    let R := constructOriginal (Edmonds.edmondsOracleFamily k) G
    Equivalent G.toGraph R.output.2.toGraph ∧ k+R.output.1 ≤ vertexBound k ∧
      R.calls ≤ initializationBudget k n + (n+k+1)*roundBudget (k+n+k) (2^k) :=
  construct_single_exponential _ (Edmonds.edmondsOracleFamily_correct k) G

end MMN.Verification
