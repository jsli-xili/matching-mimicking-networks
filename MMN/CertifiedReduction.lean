/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TightCutReduction

/-! # Reduction using the certificate and the clone columns

Search for a tight set first. If none exists, the weighted repair bound
allows an unmarked pair to be selected by elimination in the space of
skew response coordinates.
-/

namespace MMN.RandomizedQuartic
open EdgeListGraph
open scoped BigOperators

variable {k n p : ℕ}

private def upperPairOrder (k : ℕ) : LinearOrder (UpperPair (Fin k)) :=
  LinearOrder.lift' (fun q : UpperPair (Fin k) => finProdFinEquiv q.val)
    (fun _ _ h => Subtype.ext (finProdFinEquiv.injective h))

/-- Enumerate each response coordinate once, in label order. -/
def upperPairList (k : ℕ) : List (UpperPair (Fin k)) :=
  letI ord : LinearOrder (UpperPair (Fin k)) := upperPairOrder k
  letI : LE (UpperPair (Fin k)) := ord.toLE
  (Finset.univ : Finset (UpperPair (Fin k))).sort (fun a b => a ≤ b)

@[simp] theorem mem_upperPairList (a : UpperPair (Fin k)) : a ∈ upperPairList k := by
  letI := upperPairOrder k
  simp [upperPairList]

private theorem length_upperPairList (k : ℕ) :
    (upperPairList k).length = Fintype.card (UpperPair (Fin k)) := by
  letI := upperPairOrder k
  simp [upperPairList]

/-- The nonzero degree-two slice condition for a selected internal cut. -/
def CutSlices (G : EdgeListGraph k n) (D : Finset (Vertex k n)) : Prop :=
  letI := vertexOrder k n
  ∀ (X : Finset (Fin k)) [Fintype (retained (n := n) X)],
    Feasible G.toGraph X → weightSlice (cutIndicator (D : Set _)) 2
      ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : retained X → Vertex k n)
        Subtype.val).det ≠ 0

/-- A reduction with an already evaluated certificate and clone matrix.
The cut search and marking branch are both executable graph operations. -/
def reduceWithWeights (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (x : Sym2 (Vertex k n) → ℤ)
    (col : Fin p → UpperPair (Fin k) → ℚ) : Option (GraphWithSize k) :=
  match CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) with
  | none => none
  | some (some (q,B)) => some (contractReturnedCut G pair q B x)
  | some none => selectAndReduce G pair (upperPairList k) col (2*k*(k-2)+r)

/-- The marking branch uses only integer nonsingularity tests. -/
def reduceWithIntegralWeights (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (x : Sym2 (Vertex k n) → ℤ)
    (col : Fin p → UpperPair (Fin k) → ℤ) : Option (GraphWithSize k) :=
  match CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) with
  | none => none
  | some (some (q,B)) => some (contractReturnedCut G pair q B x)
  | some none => (selectIntegralUnmarked (upperPairList k) col
      (2*k*(k-2)+r) Finset.univ).map (fun j => reducePair G (pair (j,false)) (pair (j,true)))

/-- Clearing a common denominator changes neither branch nor selected pair. -/
theorem reduceWithIntegralWeights_eq (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (x : Sym2 (Vertex k n) → ℤ)
    (col : Fin p → UpperPair (Fin k) → ℤ) (d : ℤ) (hd : d ≠ 0) :
    reduceWithIntegralWeights G pair w r x col =
      reduceWithWeights G pair w r x (fun p a => (col p a : ℚ) / (d : ℚ)) := by
  unfold reduceWithIntegralWeights reduceWithWeights
  cases h : CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) with
  | none => rfl
  | some a =>
    cases a with
    | some q => rfl
    | none => rw [selectAndReduce, selectIntegralUnmarked_eq _ _ d hd]

/-- The numerical hypotheses of a round suffice for strict progress and
simultaneous preservation of all terminal states. The rank bound is used
only to compare the number of marked pairs with the stopping threshold. -/
theorem reduceWithWeights_spec (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (w : Vertex k n → Vertex k n → ℕ) (r N : ℕ) (hk : 2 ≤ k) (hr : r ≤ k.choose 2)
    (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hsym : ∀ a b, w a b = w b a)
    (hsupp : ∀ a b, ¬ G.toGraph.Adj a b → w a b = 0)
    (hdeg : ∀ a ∈ retained (k := k) (n := n) ∅, weightedDegree w a = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hlower : ∀ B, CutSearch.Candidate B → 2*(k-1)+1 ≤
      CutSearch.cutWeight (CutSearch.pairedCapacity pair w) B)
    (x : Sym2 (Vertex k n) → ℤ) (hx : edgeListPrincipalGood G x)
    (hs : ∀ q B, CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) =
      some (some (q,B)) → CutSlices G (CutSearch.graphCutVertices pair B))
    (col : Fin p → UpperPair (Fin k) → ℚ)
    (row : Finset (Fin k) → (UpperPair (Fin k) → ℚ) →ₗ[ℚ] ℚ)
    (hrep : ∀ X j, ¬ Feasible G.toGraph X →
      (MatchingOn (clonePair G.toGraph (.inr (pair (j,false))) (.inr (pair (j,true))))
        (cloneState (retained X)) ↔ row X (col j) ≠ 0)) :
    RoundSuccess N ⟨n,G⟩ (reduceWithWeights G pair w r x col) := by
  classical
  rcases CutSearch.findTightCut_spec (CutSearch.pairedCapacity pair w) (2*(k-1)+1) hlower with
    ⟨hsearch,_⟩ | ⟨q,B,hsearch,_,_⟩
  · have hb (X : Finset (Fin k)) (hX : ¬ Feasible G.toGraph X) :
        (bypassRepairSet G.toGraph pair X).card ≤ 2*k*(k-2)+r :=
      bypass_repair_bound_all_states G.toGraph pair hedge w r hk hsym hsupp hdeg hterm
        hlower hsearch X hX
    have hp : k.choose 2*(2*k*(k-2)+k.choose 2) < p :=
      internalPairing_large (⟨p,pair⟩ : InternalPairing n) hlarge
    have hd : Fintype.card (UpperPair (Fin k)) ≤ k.choose 2 := by
      simpa using card_upperPair_le (Fin k)
    have hmark : (2*k*(k-2)+r)*Fintype.card (UpperPair (Fin k)) < p := by
      apply lt_of_le_of_lt _ hp
      calc
        _ ≤ (2*k*(k-2)+k.choose 2)*k.choose 2 :=
          Nat.mul_le_mul (Nat.add_le_add_left hr _) hd
        _ = _ := Nat.mul_comm _ _
    obtain ⟨H,hH,he,hprogress⟩ := selectAndReduce_spec G pair hedge (upperPairList k)
      mem_upperPairList (length_upperPairList k) col row (2*k*(k-2)+r) hmark hrep hb
    have hprog := graphProgress_step N ⟨n,G⟩ H hN hprogress
    rw [reduceWithWeights,hsearch,hH]
    exact ⟨he,hprog⟩
  · rw [reduceWithWeights,hsearch]
    exact contractReturnedCut_spec G pair (CutSearch.pairedCapacity pair w) (2*(k-1)+1) N
      q B hsearch x hx hN (hs q B hsearch)

end MMN.RandomizedQuartic
