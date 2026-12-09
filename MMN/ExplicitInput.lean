/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterministicMachineBounds
import MMN.RandomizedMachine
import Mathlib.Data.Fintype.Vector

/-! # Explicit graph input

A diagonal record registers a vertex without adding an edge. Recording every
vertex makes the input length reflect the order of the graph, including its
isolated vertices. The same binary parser and machines work on these records.
-/

namespace MMN.RandomizedQuartic
open BitStackTM DeterministicMachineBounds
open scoped symmDiff

/-- The vertex records follow the edge records in the binary graph code. -/
def explicitEdgeList {k n : ℕ} (G : EdgeListGraph k n) : EdgeListGraph k n :=
  ⟨G.edges ++ (EdgeListGraph.vertices k n).map (fun v => (v, v))⟩

@[simp] theorem explicitEdgeList_toGraph {k n : ℕ} (G : EdgeListGraph k n) :
    (explicitEdgeList G).toGraph = G.toGraph := by
  ext x y
  change (x ≠ y ∧ ((x, y) ∈ G.edges ++ (EdgeListGraph.vertices k n).map (fun v => (v, v)) ∨
    (y, x) ∈ G.edges ++ (EdgeListGraph.vertices k n).map (fun v => (v, v)))) ↔
    (x ≠ y ∧ ((x, y) ∈ G.edges ∨ (y, x) ∈ G.edges))
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases List.mem_append.mp h with he | hd
      · exact ⟨hne, Or.inl he⟩
      · obtain ⟨v, _, hv⟩ := List.mem_map.mp hd
        exact (hne ((congrArg Prod.fst hv).symm.trans (congrArg Prod.snd hv))).elim
    · rcases List.mem_append.mp h with he | hd
      · exact ⟨hne, Or.inr he⟩
      · obtain ⟨v, _, hv⟩ := List.mem_map.mp hd
        exact (hne ((congrArg Prod.snd hv).symm.trans (congrArg Prod.fst hv))).elim
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (List.mem_append.mpr (Or.inl h))⟩
    · exact ⟨hne, Or.inr (List.mem_append.mpr (Or.inl h))⟩

@[simp] theorem explicitEdgeList_length {k n : ℕ} (G : EdgeListGraph k n) :
    (explicitEdgeList G).edges.length = G.edges.length + (k + n) := by
  simp [explicitEdgeList]

/-- A self-delimiting binary code for an explicitly presented graph. -/
def encodeExplicitGraph {k n : ℕ} (G : EdgeListGraph k n) : List Bool :=
  encodeBinaryGraph (explicitEdgeList G)

/-- Every finite simple graph on the labelled vertex set has an explicit input. -/
theorem exists_explicit_representation {k n : ℕ} (H : SimpleGraph (Vertex k n)) :
    ∃ G : EdgeListGraph k n, (explicitEdgeList G).toGraph = H := by
  classical
  refine ⟨fromAdjacency (fun x y => decide (H.Adj x y)), ?_⟩
  rw [explicitEdgeList_toGraph]
  ext x y
  rw [fromAdjacency_adj]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨h.ne, Or.inl h⟩

/-- The size parameter is the number of input bits plus one. -/
def explicitInputSize {k n : ℕ} (G : EdgeListGraph k n) : ℕ :=
  (encodeExplicitGraph G).length + 1

private theorem vertexCode_pos {k n : ℕ} (v : Vertex k n) :
    1 ≤ (encodeBinaryVertex v).length := by
  unfold encodeBinaryVertex encodeBinaryNat
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem pairCodes_length {k n : ℕ} (es : List (EdgeListGraph.Edge k n)) :
    es.length ≤ (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have h := vertexCode_pos e.1
    omega

theorem graphCode_length_ge {k n : ℕ} (G : EdgeListGraph k n) :
    G.edges.length ≤ (encodeBinaryGraph G).length := by
  unfold encodeBinaryGraph
  simp only [List.length_append]
  exact (pairCodes_length G.edges).trans (Nat.le_add_left _ _)

theorem explicitInputSize_lower {k n : ℕ} (G : EdgeListGraph k n) :
    k + n + G.edges.length + 1 ≤ explicitInputSize G := by
  have h := graphCode_length_ge (explicitEdgeList G)
  rw [explicitEdgeList_length] at h
  unfold explicitInputSize encodeExplicitGraph
  omega

theorem explicitInputSize_upper {k n : ℕ} (G : EdgeListGraph k n) :
    explicitInputSize G ≤ 65 * (k + n + G.edges.length + 1)^2 := by
  let N := k + n + G.edges.length + 1
  have h := DetConstructCorrect.encodeBinaryGraph_length_le (explicitEdgeList G)
  rw [explicitEdgeList_length] at h
  have hN : k + n + (G.edges.length + (k + n)) + 1 ≤ 2*N := by dsimp [N]; omega
  have h2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hN 2)
  have h3 : 16*(2*N)^2 = 64*N^2 := by ring
  rw [h3] at h2
  have hp : 1 ≤ N^2 := Nat.one_le_pow 2 N (by dsimp [N]; omega)
  change (encodeBinaryGraph (explicitEdgeList G)).length + 1 ≤ 65*N^2
  omega

theorem explicitGraph_parse {k n : ℕ} (G : EdgeListGraph k n) (xs : List Bool) :
    BitProgram.decodeBinaryGraph (encodeExplicitGraph G ++ xs) =
      some (⟨k, n, explicitEdgeList G⟩, xs) :=
  BitProgram.decodeBinaryGraph_append (explicitEdgeList G) xs

/-- Distinguish an explicit failure from an invalid output code. -/
def parseMachineOutput : List Bool → Option (Option (Σ k n, EdgeListGraph k n))
  | [false] => some none
  | true :: rest => do
    let (G, tail) ← BitProgram.decodeBinaryGraph rest
    if tail = [] then some (some G) else none
  | _ => none

/-- Decoding the machine's output recovers exactly the reported edge list. -/
theorem parseMachineOutput_encode {k : ℕ} (H : Option (GraphWithSize k)) :
    parseMachineOutput (encodeGraphOutput H) =
      some (H.map fun J => ⟨k, J.1, J.2⟩) := by
  cases H with
  | none => rfl
  | some J =>
    have h := BitProgram.decodeBinaryGraph_append J.2 []
    simp only [List.append_nil] at h
    simp [parseMachineOutput, encodeGraphOutput, h]

/-- The random tape consists of precisely `bits` independent binary coordinates. -/
theorem bitTape_cardinality (bits : ℕ) : Fintype.card (BitTape bits) = 2^bits := by
  rw [Fintype.card_congr (bitTapeEquiv bits)]
  simp [Seed]

private theorem explicit_machineSize {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ) :
    k+n+b+(explicitEdgeList G).edges.length+1 ≤ 2*(explicitInputSize G+b) := by
  rw [explicitEdgeList_length]
  have h := explicitInputSize_lower G
  omega

private theorem scaleCost {a l : ℕ} (h : a ≤ 2*l) (C D F : ℕ) :
    C*F*a^D ≤ (C*2^D)*F*l^D := by
  calc
    _ ≤ C*F*(2*l)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h D)
    _ = _ := by rw [Nat.mul_pow]; ring

private def timeSpace_mono {tm : Turing.FinTM2}
    {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))} {T S T' S' : ℕ}
    (h : TM2OutputsInTimeSpace tm l o T S) (ht : T ≤ T') (hs : S ≤ S') :
    TM2OutputsInTimeSpace tm l o T' S' :=
  ⟨{ h.toTime with steps_le_m := h.toTime.steps_le_m.trans ht },
    fun s hstep c hc => (h.space_le s hstep c hc).trans hs⟩

/-- Deterministic time and space in terms of actual graph input length. -/
def ExplicitSingleExponential : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n),
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeExplicitGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct*2^k*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))

/-- The same bit-length bounds with a cardinality cutoff in the original coordinates. -/
def ExplicitParameterSensitive : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n),
      (∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeExplicitGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct*stateBudget k r*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))

/-- The cutoff may instead be measured relative to a supplied feasible state. -/
def ExplicitParameterSensitiveTranslated : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n) (Y : Finset (Fin k)),
      Feasible G.toGraph Y →
      (∀ X : Finset (Fin k), Feasible G.toGraph X → (X ∆ Y).card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeExplicitGraph G ++ BitPolyEdmondsCorrect.encMask k
            (fun t => decide (t ∈ Y))).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct*stateBudget k r*(explicitInputSize G)^Dt) (Cs*(explicitInputSize G)^Ds))

theorem explicitSingleExponential : ExplicitSingleExponential := by
  obtain ⟨M, Ct, Dt, Cs, Ds, hM⟩ := singleExponentialMachineRealization
  refine ⟨M, Ct*2^Dt, Dt, Cs*2^Ds, Ds, ?_⟩
  intro k n G
  obtain ⟨H, heq, hsz, ⟨hrun⟩⟩ := hM k n (explicitEdgeList G)
  have heq' : Equivalent G.toGraph H.2.toGraph := by simpa using heq
  refine ⟨H, heq', hsz, ?_⟩
  have hb : k+n+(explicitEdgeList G).edges.length+1 ≤ 2*explicitInputSize G := by
    simpa using explicit_machineSize G 0
  refine ⟨timeSpace_mono hrun (scaleCost hb Ct Dt (2^k)) ?_⟩
  simpa only [Nat.mul_one] using scaleCost hb Cs Ds 1

theorem explicitParameterSensitive : ExplicitParameterSensitive := by
  obtain ⟨M, Ct, Dt, Cs, Ds, hM⟩ := parameterSensitiveMachineRealization
  refine ⟨M, Ct*2^Dt, Dt, Cs*2^Ds, Ds, ?_⟩
  intro k n r G hcap
  have hc : ∀ X, Feasible (explicitEdgeList G).toGraph X → X.card ≤ r := by simpa using hcap
  obtain ⟨H, heq, hsz, ⟨hrun⟩⟩ := hM k n r (explicitEdgeList G) hc
  have heq' : Equivalent G.toGraph H.2.toGraph := by simpa using heq
  refine ⟨H, heq', hsz, ?_⟩
  have hb : k+n+(explicitEdgeList G).edges.length+1 ≤ 2*explicitInputSize G := by
    simpa using explicit_machineSize G 0
  refine ⟨timeSpace_mono hrun (scaleCost hb Ct Dt (stateBudget k r)) ?_⟩
  simpa only [Nat.mul_one] using scaleCost hb Cs Ds 1

theorem explicitParameterSensitiveTranslated : ExplicitParameterSensitiveTranslated := by
  obtain ⟨M, Ct, Dt, Cs, Ds, hM⟩ := translatedParameterSensitiveMachineRealization
  refine ⟨M, Ct*2^Dt, Dt, Cs*2^Ds, Ds, ?_⟩
  intro k n r G Y hY hcap
  have hy : Feasible (explicitEdgeList G).toGraph Y := by simpa using hY
  have hc : ∀ Z : Finset (Fin k), Feasible (explicitEdgeList G).toGraph (Z ∆ Y) → Z.card ≤ r := by
    intro Z hZ
    have hz : Feasible G.toGraph (Z ∆ Y) := by simpa using hZ
    have h := hcap (Z ∆ Y) hz
    simpa only [symmDiff_symmDiff_cancel_right] using h
  obtain ⟨H, heq, hsz, ⟨hrun⟩⟩ := hM k n r (explicitEdgeList G) Y hy hc
  have heq' : Equivalent G.toGraph H.2.toGraph := by simpa using heq
  refine ⟨H, heq', hsz, ?_⟩
  have hb : k+n+(explicitEdgeList G).edges.length+1 ≤ 2*explicitInputSize G := by
    simpa using explicit_machineSize G 0
  refine ⟨timeSpace_mono hrun (scaleCost hb Ct Dt (stateBudget k r)) ?_⟩
  simpa only [Nat.mul_one] using scaleCost hb Cs Ds 1

/-- Execution on the explicit graph code with a uniform finite tape. -/
def explicitRandomRun {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) : Option (GraphWithSize k) :=
  constructFromBitTape (explicitEdgeList G) b tape

noncomputable def explicitBadTapes {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ) :
    Finset (BitTape (constructionBits (k+n) b)) :=
  badBitTapes (explicitEdgeList G) b

/-- A tape fails exactly when its output is absent, oversized or inequivalent. -/
theorem mem_explicitBadTapes {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) :
    tape ∈ explicitBadTapes G b ↔
      ¬ ∃ H : GraphWithSize k, explicitRandomRun G b tape = some H ∧
        Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ outputBound k := by
  unfold explicitBadTapes
  rw [mem_badBitTapes, explicitEdgeList_toGraph]
  change (¬ Good G.toGraph (decodeOutput (explicitRandomRun G b tape))) ↔ _
  cases h : explicitRandomRun G b tape with
  | none => simp [decodeOutput, Good]
  | some H => simp [decodeOutput, Good]

theorem explicitBadTapes_eq_filter {k n : ℕ} (G : EdgeListGraph k n) (b : ℕ) :
    explicitBadTapes G b = (by
      classical
      exact Finset.univ.filter fun tape =>
        ¬ ∃ H : GraphWithSize k, explicitRandomRun G b tape = some H ∧
          Equivalent G.toGraph H.2.toGraph ∧ k+H.1 ≤ outputBound k) := by
  classical
  ext tape
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_explicitBadTapes]

/-- Randomized bit-time and random-bit budget measured by the explicit graph
input length and error precision. All tapes obey the time and size bounds. -/
def ExplicitRandomized : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cr Dr : ℕ),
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
          k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)

theorem explicitRandomized : ExplicitRandomized := by
  obtain ⟨M, Ct, Dt, hM⟩ := RandomizedMachine.randomizedMachineRealization
  obtain ⟨Cr, Dr, hR⟩ := constructionBits_polynomial
  refine ⟨M, Ct*2^Dt, Dt, Cr, Dr, ?_⟩
  intro k n G b hb
  have hL := explicitInputSize_lower G
  have hbudget : k+n+b+1 ≤ explicitInputSize G+b := by omega
  refine ⟨(hR (k+n) b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbudget Dr)),
    badBitTapes_bound (explicitEdgeList G) b, mem_explicitBadTapes G b, ?_⟩
  intro tape
  obtain ⟨hrun⟩ := hM k n (explicitEdgeList G) b hb tape
  have htime := scaleCost (explicit_machineSize G b) Ct Dt 1
  have htime' : Ct*(k+n+b+(explicitEdgeList G).edges.length+1)^Dt ≤
      (Ct*2^Dt)*(explicitInputSize G+b)^Dt := by simpa only [Nat.mul_one] using htime
  exact ⟨⟨{ hrun with steps_le_m := hrun.steps_le_m.trans htime' }⟩,
    fun H h => constructFromBitTape_size (explicitEdgeList G) b tape H h⟩

end MMN.RandomizedQuartic
