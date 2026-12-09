/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedAlgorithm

/-! # Edge-list output of the randomized construction

The loop retains a finite edge list. At termination its order is checked
before returning the graph. The check cannot reject a good execution.
-/
namespace MMN.RandomizedQuartic
open EdgeListGraph
variable {k n : ℕ}

/-- Interpret the explicit graph as the mathematical output. -/
def decodeOutput (H : Option (GraphWithSize k)) : Output k :=
  H.map fun J => ⟨J.1,J.2.toGraph⟩

/-- Reject an oversized result on any tape, and materialize the remaining
edge list. -/
def checkedOutput (H : Option (GraphWithSize k)) : Option (GraphWithSize k) :=
  H.bind fun J => if k+J.1 ≤ outputBound k then some (canonicalSized J) else none

theorem checkedOutput_size (H : Option (GraphWithSize k)) (J : GraphWithSize k)
    (h : checkedOutput H = some J) : k+J.1 ≤ outputBound k :=
  capResult_size (outputBound k) H J h

/-- A successful output retains its graph state after checking and materialization. -/
theorem checkedOutput_good (G : SimpleGraph (Vertex k n)) (H : Option (GraphWithSize k))
    (h : Good G (decodeOutput H)) : Good G (decodeOutput (checkedOutput H)) := by
  cases H with
  | none => exact False.elim (by simpa [decodeOutput,Good] using h)
  | some J =>
    have hs : k+J.1 ≤ outputBound k := h.2
    simpa [checkedOutput,hs,decodeOutput,Good,canonicalSized,canonicalInput_toGraph] using h

/-- Restore the terminal labels without erasing the finite representation. -/
def restoreEdges (Y : Finset (Fin k)) (H : GraphWithSize k) : GraphWithSize k :=
  ⟨_,flipEdgeListSet H.2 Y⟩

/-- Run `runAfterInitialization` while retaining the finite edge-list
representation of its output. -/
def runAfterInitializationEdges {bits : ℕ} (N : ℕ)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (init : Option (Option (Finset (Fin k) × GraphWithSize k)))
    (tape : Seed (reductionRounds N*bits)) : Option (GraphWithSize k) :=
  match init with
  | none => none
  | some none => some (emptyFamilyGraph k)
  | some (some (Y,H)) =>
    (runAdaptive (boundedRound attempt) (reductionRounds N)
      (roundSeeds (reductionRounds N) bits tape) (some H)).map (restoreEdges Y)

@[simp] theorem runAfterInitializationEdges_decode {bits : ℕ} (N : ℕ)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (init : Option (Option (Finset (Fin k) × GraphWithSize k)))
    (tape : Seed (reductionRounds N*bits)) :
    decodeOutput (runAfterInitializationEdges N attempt init tape) =
      runAfterInitialization N attempt init tape := by
  cases init with
  | none => rfl
  | some init =>
    cases init with
    | none => rfl
    | some init =>
      rcases init with ⟨Y,H⟩
      cases h : runAdaptive (boundedRound attempt) (reductionRounds N)
          (roundSeeds (reductionRounds N) bits tape) (some H) <;>
        simp [runAfterInitializationEdges,runAfterInitialization,h,decodeOutput,restoreEdges,restoreOutput]

/-- The order and list length of an explicit intermediate graph. -/
def BoundedEncoding (N : ℕ) (H : GraphWithSize k) : Prop :=
  k+H.1 ≤ N ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1)

/-- Initialization has bounded output on every sample, independently of
whether its numerical matching decisions were correct. -/
theorem initialize_encoding (G : EdgeListGraph k n)
    (x : Sym2 (Vertex 0 (2*(k+n))) → ℤ) (Y : Finset (Fin k)) (H : GraphWithSize k)
    (hG : G.edges.length ≤ (k+n)*(k+n)) (h : «initialize» G x = some (some (Y,H))) :
    BoundedEncoding (2*(k+n)) H := by
  cases ht : findDoubledState G (edgeListPrincipalDecision (doubleEdgeList G) x) with
  | none => simp [«initialize»,ht] at h
  | some Z =>
    cases Z with
    | none => simp [«initialize»,ht] at h
    | some Z =>
      have he : (Z,(⟨_,flipEdgeListSet G Z⟩ : GraphWithSize k)) = (Y,H) := by
        simpa [«initialize»,ht] using h
      have hH : (⟨_,flipEdgeListSet G Z⟩ : GraphWithSize k) = H := congrArg Prod.snd he
      rw [← hH]
      have hz : Z.sort.length ≤ k := by simpa using (Finset.card_le_univ Z)
      exact ⟨by change k+(n+Z.sort.length) ≤ 2*(k+n); omega,
        flipEdgeListSet_length G Z hG⟩

/-- The cap stores the graph at its actual order. -/
theorem capResult_encoding (N : ℕ) (H : Option (GraphWithSize k)) (J : GraphWithSize k)
    (h : capResult N H = some J) : BoundedEncoding N J := by
  refine ⟨capResult_size N H J h,?_⟩
  cases H with
  | none => simp [capResult] at h
  | some K =>
    by_cases hs : k+K.1 ≤ N
    · have he : canonicalSized K = J := by simpa [capResult,hs] using h
      rw [← he]
      exact canonicalInput_length K.2
    · simp [capResult,hs] at h

theorem globalAttempt_encoding (N b r : ℕ) (H J : GraphWithSize k)
    (tape : Seed (roundBits N b)) (h : globalAttempt N b r H tape = some J) :
    BoundedEncoding N J := by
  unfold globalAttempt at h
  dsimp only at h
  split at h
  next _ =>
    split at h
    next _ => exact capResult_encoding N _ J h
    next _ => contradiction
  next _ => contradiction

/-- The absorbing loop preserves the representation cap for arbitrary
random blocks, including every failed numerical certificate. -/
theorem adaptive_encoding (N b r : ℕ) (draws : Fin r → Seed (roundBits N b))
    (init : Option (GraphWithSize k))
    (hinit : ∀ H, init = some H → BoundedEncoding N H) :
    ∀ H, runAdaptive (boundedRound (globalAttempt N b)) r draws init = some H →
      BoundedEncoding N H := by
  induction r with
  | zero => simpa [runAdaptive] using hinit
  | succ r ih =>
    intro H h
    rw [runAdaptive] at h
    cases hprev : runAdaptive (boundedRound (globalAttempt N b)) r (Fin.init draws) init with
    | none => simp [boundedRound,hprev] at h
    | some J =>
      by_cases hs : J.1 ≤ normalizedInternalBound k
      · have he : J = H := by simpa [boundedRound,hprev,hs] using h
        rw [← he]
        exact ih (Fin.init draws) J hprev
      · have hstep : globalAttempt N b r J (draws (Fin.last r)) = some H := by
          simpa [boundedRound,hprev,hs] using h
        exact globalAttempt_encoding N b r J H _ hstep

/-- The unguarded finite representation of the randomized execution. -/
def constructRawEdges (G : EdgeListGraph k n) (b : ℕ)
    (tape : Seed (constructionBits (k+n) b)) : Option (GraphWithSize k) :=
  let N := 2*(k+n)
  let width := principalWidth N (roundPrecision N b)
  let u := splitSeed (initializationBits k n width) (reductionRounds N*roundBits N b) tape
  runAfterInitializationEdges N (globalAttempt N b)
    (initializeFromTape (canonicalInput G) width u.1) u.2

@[simp] theorem constructRawEdges_decode (G : EdgeListGraph k n) (b : ℕ)
    (tape : Seed (constructionBits (k+n) b)) :
    decodeOutput (constructRawEdges G b tape) = constructRandomized G b tape := by
  simp [constructRawEdges,constructRandomized,runWithInitialization]

/-- The executable output consists of a finite edge list or explicit failure. -/
def constructRandomizedEdges (G : EdgeListGraph k n) (b : ℕ)
    (tape : Seed (constructionBits (k+n) b)) : Option (GraphWithSize k) :=
  checkedOutput (constructRawEdges G b tape)

/-- On every tape, a returned graph meets the size bound and has a bounded
finite representation, even if its state family is incorrect. -/
theorem constructRandomizedEdges_size (G : EdgeListGraph k n) (b : ℕ)
    (tape : Seed (constructionBits (k+n) b)) (H : GraphWithSize k)
    (h : constructRandomizedEdges G b tape = some H) :
    k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1) := by
  refine ⟨checkedOutput_size _ _ h,?_⟩
  unfold constructRandomizedEdges checkedOutput at h
  cases hraw : constructRawEdges G b tape with
  | none => simp [hraw] at h
  | some J =>
    by_cases hs : k+J.1 ≤ outputBound k
    · have he : canonicalSized J = H := by simpa [hraw,hs] using h
      rw [← he]
      exact canonicalInput_length J.2
    · simp [hraw,hs] at h

/-- The explicit output satisfies the same simultaneous error bound. -/
theorem constructRandomizedEdges_correct (G : EdgeListGraph k n) (b : ℕ) :
    CorrectWithError G.toGraph b (fun tape => decodeOutput (constructRandomizedEdges G b tape)) := by
  classical
  have hsub : badSeeds G.toGraph (fun tape => decodeOutput (constructRandomizedEdges G b tape)) ⊆
      badSeeds G.toGraph (constructRandomized G b) := by
    intro tape ht
    simp only [badSeeds,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
    intro hg
    apply ht
    apply checkedOutput_good
    simpa only [constructRawEdges_decode] using hg
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans (constructRandomized_correct G b)

end MMN.RandomizedQuartic
