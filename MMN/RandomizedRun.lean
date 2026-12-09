/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedInput

/-! # Initialization and independent reduction tapes

The first tape is used only for the doubled input. Each subsequent round
has a fresh tape. The error bound combines initialization with the conditional
error of the normalized reduction loop.
-/

namespace MMN.RandomizedQuartic
open EdgeListGraph
open scoped symmDiff

variable {k n : ℕ}

/-- Split a tape into two blocks, which may have different lengths. -/
def splitSeed (a b : ℕ) : Seed (a+b) ≃ Seed a × Seed b where
  toFun t := (fun i => t (finSumFinEquiv (.inl i)),fun j => t (finSumFinEquiv (.inr j)))
  invFun u := fun i => Sum.elim u.1 u.2 (finSumFinEquiv.symm i)
  left_inv := by
    intro t
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).surjective i
    cases j <;> simp
  right_inv := by
    intro u
    apply Prod.ext <;> funext i <;> simp

/-- Two independent stages with errors at most `2^(-(b+1))` each have total
error at most `2^(-b)`. Only the second stage depends on the first tape. -/
theorem correct_of_two_stages {a c : ℕ} (G : SimpleGraph (Vertex k n))
    (run : Seed a → Seed c → Output k) (prior : Finset (Seed a)) (b : ℕ)
    (hprior : prior.card * 2^(b+1) ≤ Fintype.card (Seed a))
    (hsecond : ∀ u, u ∉ prior → CorrectWithError G (b+1) (run u)) :
    CorrectWithError G b (fun tape : Seed (a+c) =>
      run (splitSeed a c tape).1 (splitSeed a c tape).2) := by
  classical
  let A := Fintype.card (Seed a)
  let C := Fintype.card (Seed c)
  let p := C / 2^(b+1)
  let e := splitSeed a c
  let cover := (prior ×ˢ (Finset.univ : Finset (Seed c))) ∪
    (((Finset.univ : Finset (Seed a)) \ prior).biUnion fun u =>
      ({u} : Finset (Seed a)) ×ˢ badSeeds G (run u))
  let bad := badSeeds G (fun tape : Seed (a+c) => run (e tape).1 (e tape).2)
  have hcover : bad ⊆ cover.map e.symm.toEmbedding := by
    intro tape ht
    apply Finset.mem_map.mpr
    refine ⟨e tape,?_,e.symm_apply_apply tape⟩
    by_cases h : (e tape).1 ∈ prior
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(e tape).1,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩⟩
  have hlocal (u : Seed a) (hu : u ∈ (Finset.univ : Finset (Seed a)) \ prior) :
      (badSeeds G (run u)).card ≤ p := by
    have h := hsecond u (Finset.mem_sdiff.mp hu).2
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h
  have hcount : bad.card ≤ prior.card*C + A*p := by
    calc
      _ ≤ (cover.map e.symm.toEmbedding).card := Finset.card_le_card hcover
      _ = cover.card := Finset.card_map _
      _ ≤ _ := by
        simpa [cover,A,C] using adaptive_extend_count (Finset.univ : Finset (Seed a)) prior
          (Finset.univ : Finset (Seed c)) (fun u => badSeeds G (run u)) p hlocal
  have hp : p * 2^(b+1) ≤ C := Nat.div_mul_le_self _ _
  have hcard : Fintype.card (Seed (a+c)) = A*C := by
    rw [Fintype.card_congr e,Fintype.card_prod] <;> rfl
  have hbound : bad.card * 2^(b+1) ≤ 2*(A*C) := by
    calc
      _ ≤ (prior.card*C + A*p)*2^(b+1) := Nat.mul_le_mul_right _ hcount
      _ = (prior.card*2^(b+1))*C + A*(p*2^(b+1)) := by ring
      _ ≤ A*C + A*C := Nat.add_le_add (Nat.mul_le_mul_right _ hprior) (Nat.mul_le_mul_left _ hp)
      _ = _ := by ring
  change bad.card * 2^b ≤ Fintype.card (Seed (a+c))
  rw [hcard]
  apply (Nat.mul_le_mul_right_iff (by decide : 0 < 2)).mp
  simpa only [pow_succ,← Nat.mul_assoc,Nat.mul_comm 2 (A*C)] using hbound

def initializationBits (k n width : ℕ) : ℕ :=
  ((0+2*(k+n))*(0+2*(k+n)))*width

def initializeFromTape (G : EdgeListGraph k n) (width : ℕ)
    (tape : Seed (initializationBits k n width)) :
    Option (Option (Finset (Fin k) × GraphWithSize k)) :=
  «initialize» G (drawEdges 0 (2*(k+n)) width tape)

/-- Specification of initialization for a concrete draw on the doubled input. -/
theorem initializeFromTape_spec (G : EdgeListGraph k n) (width : ℕ)
    (tape : Seed (initializationBits k n width))
    (ht : tape ∉ principalFailureDraws (doubleEdgeList G) width) :
    (initializeFromTape G width tape = some none ∧ (∀ X, ¬ Feasible G.toGraph X)) ∨
    ∃ Y H, initializeFromTape G width tape = some (some (Y,H)) ∧ Feasible H.2.toGraph ∅ ∧
      (∀ X, Feasible H.2.toGraph X ↔ Feasible G.toGraph (X ∆ Y)) ∧ H.1 ≤ n+k := by
  classical
  have hg : edgeListPrincipalGood (doubleEdgeList G) (drawEdges 0 (2*(k+n)) width tape) := by
    by_contra hn
    exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  exact initialize_spec G _ hg

/-- The first-stage failure bound holds when the dyadic box is sufficiently large. -/
theorem initialization_error (G : EdgeListGraph k n) (width b : ℕ)
    (hw : ((0+2*(k+n))*2^(0+2*(k+n)))*2^(b+1) ≤ 2^width) :
    (principalFailureDraws (doubleEdgeList G) width).card * 2^(b+1) ≤
      Fintype.card (Seed (initializationBits k n width)) := by
  let P := (principalFailureDraws (doubleEdgeList G) width).card
  let C := Fintype.card (Seed (initializationBits k n width))
  let d := (0+2*(k+n))*2^(0+2*(k+n))
  have h : P * 2^width ≤ d*C := principalFailureDraws_bound (doubleEdgeList G) width
  change P * 2^(b+1) ≤ C
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < 2^width)).mp
  calc
    _ = (P*2^width)*2^(b+1) := by ring
    _ ≤ (d*C)*2^(b+1) := Nat.mul_le_mul_right _ h
    _ = C*(d*2^(b+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

def reductionRounds (N : ℕ) : ℕ := (N+1)*(N*N+1)

def runAfterInitialization {bits : ℕ} (N : ℕ)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (init : Option (Option (Finset (Fin k) × GraphWithSize k)))
    (tape : Seed (reductionRounds N*bits)) : Output k :=
  match init with
  | none => none
  | some none => some ⟨1,(emptyFamilyGraph k).2.toGraph⟩
  | some (some (Y,H)) =>
    (runAdaptive (boundedRound attempt) (reductionRounds N)
      (roundSeeds (reductionRounds N) bits tape) (some H)).bind (restoreOutput Y)

/-- The two blocks are disjoint, including unused draws after the loop stops. -/
def runWithInitialization {bits : ℕ} (G : EdgeListGraph k n) (width N : ℕ)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (tape : Seed (initializationBits k n width+reductionRounds N*bits)) : Output k :=
  let u := splitSeed (initializationBits k n width) (reductionRounds N*bits) tape
  runAfterInitialization N attempt (initializeFromTape G width u.1) u.2

/-- Combine the actual initialization with the bounded reduction loop. The
remaining probabilistic input is the uniform error estimate for one concrete
reduction attempt on a normalized graph. -/
theorem correct_of_initialized_reductions {bits : ℕ} (G : EdgeListGraph k n) (width N p b : ℕ)
    (hN : k+(n+k) ≤ N)
    (hw : ((0+2*(k+n))*2^(0+2*(k+n)))*2^(b+1) ≤ 2^width)
    (attempt : ℕ → GraphWithSize k → Seed bits → Option (GraphWithSize k))
    (hlocal : ∀ r < reductionRounds N, ∀ H : GraphWithSize k,
      Feasible H.2.toGraph ∅ → k+H.1 ≤ N → normalizedInternalBound k < H.1 →
      (failedReductionDraws attempt N r H).card ≤ p)
    (hbudget : (reductionRounds N*p)*2^(b+1) ≤ Fintype.card (Seed bits)) :
    CorrectWithError G.toGraph b (runWithInitialization G width N attempt) := by
  classical
  unfold runWithInitialization
  apply correct_of_two_stages G.toGraph
    (fun u v => runAfterInitialization N attempt (initializeFromTape G width u) v)
    (principalFailureDraws (doubleEdgeList G) width) b (initialization_error G width b hw)
  intro u hu
  rcases initializeFromTape_spec G width u hu with ⟨he,hbad⟩ | ⟨Y,H,he,hnorm,hflip,hsize⟩
  · have hg := emptyOutput_good G hbad
    simp [he,runAfterInitialization,CorrectWithError,badSeeds,hg]
  · have hn : k+H.1 ≤ N := by omega
    simp only [he,runAfterInitialization,reductionRounds]
    apply correct_of_bounded_attempts G Y H N p (b+1) hflip hn attempt
    · intro r hr J hEq hj hlarge
      exact hlocal r hr J ((hEq ∅).mp hnorm) hj hlarge
    · exact hbudget

end MMN.RandomizedQuartic
