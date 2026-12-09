/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedReduction
import MMN.RandomizedQuarticProbability
import MMN.DoubleNormalization
import MMN.Construction

/-! # Normalization and bounded randomized reductions

The order on the vertices is induced by their finite labels. The initial
matching and the final reversal of the terminal flip use the same graph
representation as the deterministic construction.
-/

namespace MMN.RandomizedQuartic
open EdgeListGraph
open scoped symmDiff

variable {k n : ℕ}

/-- The order on labels is computable without a choice of enumeration. -/
def vertexOrder (k n : ℕ) : LinearOrder (Vertex k n) :=
  let e : Vertex k n ≃ Fin (k+n) := finSumFinEquiv
  LinearOrder.lift' e e.injective

def edgeListAdjDecidable (G : EdgeListGraph k n) : DecidableRel G.toGraph.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a,b) ∈ G.edges ∨ (b,a) ∈ G.edges)))

def edgeListPrincipalDecision (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    Finset (Vertex k n) → Bool :=
  letI := vertexOrder k n
  letI := edgeListAdjDecidable G
  principalDecision G.toGraph x

def edgeListPrincipalGood (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) : Prop :=
  letI := vertexOrder k n
  letI := edgeListAdjDecidable G
  principalGood G.toGraph x

theorem edgeListPrincipalDecision_complete (G : EdgeListGraph k n)
    (x : Sym2 (Vertex k n) → ℤ) (hx : edgeListPrincipalGood G x) (S : Finset (Vertex k n)) :
    edgeListPrincipalDecision G x S = true ↔ MatchingOn G.toGraph (S : Set _) := by
  letI := vertexOrder k n
  letI := edgeListAdjDecidable G
  exact principalDecision_complete G.toGraph x hx S

/-- A successful initialization returns the empty-family case or the flipped
input and its normalization state. -/
def «initialize» (G : EdgeListGraph k n) (x : Sym2 (Vertex 0 (2*(k+n))) → ℤ) :
    Option (Option (Finset (Fin k) × GraphWithSize k)) :=
  (findDoubledState G (edgeListPrincipalDecision (doubleEdgeList G) x)).map
    (Option.map fun Y => (Y,⟨_,flipEdgeListSet G Y⟩))

theorem initialize_spec (G : EdgeListGraph k n) (x : Sym2 (Vertex 0 (2*(k+n))) → ℤ)
    (hx : edgeListPrincipalGood (doubleEdgeList G) x) :
    («initialize» G x = some none ∧ (∀ X, ¬ Feasible G.toGraph X)) ∨
    ∃ Y H, «initialize» G x = some (some (Y,H)) ∧ Feasible H.2.toGraph ∅ ∧
      (∀ X, Feasible H.2.toGraph X ↔ Feasible G.toGraph (X ∆ Y)) ∧ H.1 ≤ n+k := by
  rcases findDoubledState_spec G (edgeListPrincipalDecision (doubleEdgeList G) x)
    (edgeListPrincipalDecision_complete (doubleEdgeList G) x hx) with ⟨he,hbad⟩ | ⟨Y,he,hY⟩
  · exact Or.inl ⟨by simp [«initialize»,he],hbad⟩
  · right
    refine ⟨Y,⟨_,flipEdgeListSet G Y⟩,by simp [«initialize»,he],
      flipEdgeListSet_normalized G Y hY,feasible_flipEdgeListSet G Y,?_⟩
    change n+Y.sort.length ≤ n+k
    have hy : Y.card ≤ k := by simpa using Finset.card_le_univ Y
    simpa using Nat.add_le_add_left hy n

def normalizedInternalBound (k : ℕ) : ℕ := 2*k.choose 2*(2*k*(k-2)+k.choose 2)

def restoreOutput (Y : Finset (Fin k)) (H : GraphWithSize k) : Output k :=
  some ⟨_,(flipEdgeListSet H.2 Y).toGraph⟩

theorem restoreOutput_good (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (K H : GraphWithSize k)
    (hflip : ∀ X, Feasible K.2.toGraph X ↔ Feasible G.toGraph (X ∆ Y))
    (he : Equivalent K.2.toGraph H.2.toGraph) (hsize : H.1 ≤ normalizedInternalBound k) :
    Good G.toGraph (restoreOutput Y H) := by
  change Equivalent G.toGraph (flipEdgeListSet H.2 Y).toGraph ∧
    k+(H.1+Y.sort.length) ≤ outputBound k
  refine ⟨?_,?_⟩
  · intro X
    rw [feasible_flipEdgeListSet,← he (X ∆ Y),hflip,symmDiff_symmDiff_cancel_right]
  · have hy : Y.card ≤ k := by simpa using Finset.card_le_univ Y
    have hl : Y.sort.length = Y.card := by simp
    unfold normalizedInternalBound at hsize
    by_cases hk : k = 0
    · subst k
      simp [outputBound] at hsize ⊢ <;> omega
    · simp only [outputBound,hk,if_false]
      omega

theorem emptyOutput_good (G : EdgeListGraph k n) (h : ∀ X, ¬ Feasible G.toGraph X) :
    Good G.toGraph (some ⟨1,(emptyFamilyGraph k).2.toGraph⟩) := by
  change Equivalent G.toGraph (emptyFamilyGraph k).2.toGraph ∧ k+1 ≤ outputBound k
  refine ⟨fun X => iff_of_false (h X) (emptyFamilyGraph_infeasible X),?_⟩
  by_cases hk : k = 0
  · simp [outputBound,hk]
  · simp only [outputBound,hk,if_false]
    omega

def graphProgress (N : ℕ) (H : GraphWithSize k) : ℕ :=
  reductionPotential (N*N) (k+H.1) (orientedEdges H.2).card

theorem graphProgress_initial (N : ℕ) (H : GraphWithSize k) (h : k+H.1 ≤ N) :
    graphProgress N H < (N+1)*(N*N+1) := reductionPotential_initial_bound _ _ _ h

theorem graphProgress_step (N : ℕ) (G H : GraphWithSize k) (hN : k+G.1 ≤ N)
    (h : H.1 + 2 ≤ G.1 ∨ (H.1 = G.1 ∧ (orientedEdges G.2).card < (orientedEdges H.2).card)) :
    k+H.1 ≤ N ∧ graphProgress N H < graphProgress N G := by
  rcases h with h | ⟨hsize,he⟩
  · exact ⟨by omega, reductionPotential_decreases_with_vertex_removal _ _ _ _ _ (by omega)⟩
  · have hv : k+H.1 ≤ N := by omega
    have hcap : (orientedEdges H.2).card ≤ N*N :=
      (orientedEdges_card_le H.2).trans (Nat.mul_le_mul hv hv)
    refine ⟨hv,?_⟩
    unfold graphProgress
    calc
      reductionPotential (N*N) (k+H.1) (orientedEdges H.2).card =
          reductionPotential (N*N) (k+G.1) (orientedEdges H.2).card :=
        congrArg (fun v => reductionPotential (N*N) (k+v) (orientedEdges H.2).card) hsize
      _ < _ := reductionPotential_decreases_with_edge_addition _ _ _ _ he hcap

/-- A state within the normalized size bound is absorbing; larger states
continue through the next reduction attempt. -/
def boundedRound {Ω : Type*} (attempt : ℕ → GraphWithSize k → Ω → Option (GraphWithSize k))
    (r : ℕ) (state : Option (GraphWithSize k)) (draw : Ω) : Option (GraphWithSize k) :=
  match state with
  | none => none
  | some H => if H.1 ≤ normalizedInternalBound k then some H else attempt r H draw

/-- Success for a single reduction means a concrete smaller-potential graph
with the same state family. -/
def RoundSuccess (N : ℕ) (G : GraphWithSize k) : Option (GraphWithSize k) → Prop
  | none => False
  | some H => Equivalent G.2.toGraph H.2.toGraph ∧ k+H.1 ≤ N ∧
      graphProgress N H < graphProgress N G

noncomputable def failedReductionDraws {Ω : Type*} [Fintype Ω]
    (attempt : ℕ → GraphWithSize k → Ω → Option (GraphWithSize k))
    (N r : ℕ) (H : GraphWithSize k) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun draw => ¬ RoundSuccess N H (attempt r H draw))

/-- Compose the local reduction estimates with the absorbing loop. The
hypothesis is the one-round failure count, independently of the history. -/
theorem correct_of_bounded_attempts {bits : ℕ} (G : EdgeListGraph k n) (Y : Finset (Fin k))
    (K : GraphWithSize k) (N p b : ℕ)
    (hflip : ∀ X, Feasible K.2.toGraph X ↔ Feasible G.toGraph (X ∆ Y))
    (hN : k+K.1 ≤ N)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (hlocal : ∀ r < (N+1)*(N*N+1), ∀ H : GraphWithSize k,
      Equivalent K.2.toGraph H.2.toGraph → k+H.1 ≤ N → normalizedInternalBound k < H.1 →
      (failedReductionDraws attempt N r H).card ≤ p)
    (hbudget : (((N+1)*(N*N+1))*p)*2^b ≤ Fintype.card (Seed bits)) :
    CorrectWithError G.toGraph b (fun tape : Seed (((N+1)*(N*N+1))*bits) =>
      (runAdaptive (boundedRound attempt) ((N+1)*(N*N+1))
        (roundSeeds ((N+1)*(N*N+1)) bits tape) (some K)).bind (restoreOutput Y)) := by
  classical
  let R := (N+1)*(N*N+1)
  let P (r : ℕ) (state : Option (GraphWithSize k)) : Prop :=
    ∃ H, state = some H ∧ Equivalent K.2.toGraph H.2.toGraph ∧ k+H.1 ≤ N ∧
      (H.1 ≤ normalizedInternalBound k ∨ graphProgress N H < R-r)
  have hstart : P 0 (some K) :=
    ⟨K,rfl,fun _ => Iff.rfl,hN,Or.inr (by simpa [R] using graphProgress_initial N K hN)⟩
  have hfinish : ∀ y, P R y → Good G.toGraph (y.bind (restoreOutput Y)) := by
    rintro y ⟨H,rfl,he,hv,hs | hs⟩
    · exact restoreOutput_good G Y K H hflip he hs
    · rw [Nat.sub_self] at hs
      omega
  refine correct_of_adaptive_rounds G.toGraph (boundedRound attempt) (fun y => y.bind (restoreOutput Y))
    P R p b (some K) hstart ?_ hfinish hbudget
  intro r hr y hy
  obtain ⟨H,rfl,he,hv,hs⟩ := hy
  by_cases hsmall : H.1 ≤ normalizedInternalBound k
  · have hempty : badRoundDraws (boundedRound attempt r) (P (r+1)) (some H) = ∅ := by
      ext draw
      constructor
      · intro hd
        exfalso
        simp only [badRoundDraws, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        apply hd
        rw [boundedRound,if_pos hsmall]
        exact ⟨H,rfl,he,hv,Or.inl hsmall⟩
      · intro hd
        simp at hd
    simp [hempty]
  · have hp : graphProgress N H < R-r := hs.resolve_left hsmall
    have hsub : badRoundDraws (boundedRound attempt r) (P (r+1)) (some H) ⊆
        failedReductionDraws attempt N r H := by
      intro draw hd
      simp only [failedReductionDraws, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hg
      simp only [badRoundDraws, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      apply hd
      rw [boundedRound,if_neg hsmall]
      cases ha : attempt r H draw with
      | none => simp [ha,RoundSuccess] at hg
      | some J =>
        simp only [ha] at hg
        have hg' : Equivalent H.2.toGraph J.2.toGraph ∧ k+J.1 ≤ N ∧
            graphProgress N J < graphProgress N H := hg
        have hprogress := hg'.2.2
        exact ⟨J,rfl,fun X => (he X).trans (hg'.1 X),hg'.2.1,Or.inr (by omega)⟩
    exact (Finset.card_le_card hsub).trans (hlocal r hr H he hv (Nat.lt_of_not_ge hsmall))

end MMN.RandomizedQuartic
