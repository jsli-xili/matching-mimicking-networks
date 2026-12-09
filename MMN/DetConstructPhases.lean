/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterministicReductionCorrectness
import MMN.Construction
import MMN.BitPolyAlignKit

/-!
# Execution of the deterministic reduction loop

Initialization, saturation and pair or block reduction with time and state-length bounds.
-/

namespace MMN.RandomizedQuartic
namespace DetConstructPhases

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds BitPolyAlignKit
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases DetConstructMachine
open DeterministicPhaseCorrectness DeterministicSearchCorrectness DeterministicReductionCorrectness BitStackTM MMN.Edmonds
open RandomizedInitialization RandomizedRestoration
open scoped symmDiff

/-! ## 1. `doWhileState` & `DoWhileRun` composition -/

theorem doWhileState_zero (f : List Bool → List Bool) (x : List Bool) :
    doWhileState f 0 x = x := rfl

theorem doWhileState_add_uncond (f : List Bool → List Bool) (t j : ℕ) (x : List Bool) :
    doWhileState f (t + j) x = doWhileState f j (doWhileState f t x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show t + (j + 1) = (t + j) + 1 by omega]; simp only [doWhileState, ih]

theorem doWhileState_add (f : List Bool → List Bool) (t j : ℕ) (x : List Bool)
    (_hcont : ∀ i < t, ∃ y, f (doWhileState f i x) = true :: y) :
    doWhileState f (t + j) x = doWhileState f j (doWhileState f t x) :=
  doWhileState_add_uncond f t j x

theorem doWhileState_succ_cont (f : List Bool → List Bool) (x : List Bool) (y : List Bool)
    (h : f x = true :: y) (n : ℕ) :
    doWhileState f (n + 1) x = doWhileState f n y := by
  rw [show n + 1 = 1 + n by omega, doWhileState_add_uncond]; simp [doWhileState, h]

theorem iterDoWhile_succ_cont (f : List Bool → List Bool) (x : List Bool) (y : List Bool)
    (h : f x = true :: y) (n : ℕ) :
    iterDoWhile f (n + 1) x = iterDoWhile f n y := by simp [iterDoWhile, h]

theorem iterDoWhile_zero_halt (f : List Bool → List Bool) (x out : List Bool)
    (h : f x = false :: out) :
    iterDoWhile f 0 x = out := by simp [iterDoWhile, h]

theorem iterDoWhile_add (f : List Bool → List Bool) (t j : ℕ) (x : List Bool)
    (hcont : ∀ i < t, ∃ y, f (doWhileState f i x) = true :: y) :
    iterDoWhile f (t + j) x = iterDoWhile f j (doWhileState f t x) := by
  induction t generalizing x with
  | zero => simp [doWhileState]
  | succ t ih =>
    obtain ⟨y, hy⟩ := hcont 0 (Nat.succ_pos t)
    rw [show t + 1 + j = (t + j) + 1 by omega, iterDoWhile_succ_cont f x y hy,
      doWhileState_succ_cont f x y hy]
    exact ih y fun i hi => by
      have := hcont (i + 1) (Nat.succ_lt_succ hi)
      rwa [doWhileState_succ_cont f x y hy i] at this

/-- Compositional `t`-step run of `doWhileState f` from `x` to `y` within state bound `B`. -/
def DoWhileRun (f : List Bool → List Bool) (B : ℕ) (x : List Bool) (t : ℕ) (y : List Bool) : Prop :=
  (∀ i < t, ∃ z, f (doWhileState f i x) = true :: z) ∧
  (∀ i ≤ t, (doWhileState f i x).length ≤ B) ∧
  doWhileState f t x = y

theorem DoWhileRun.refl {f : List Bool → List Bool} {B : ℕ} {x : List Bool}
    (hx : x.length ≤ B) : DoWhileRun f B x 0 x :=
  ⟨fun _ h => by omega, fun i hi => by cases Nat.eq_zero_of_le_zero hi; exact hx, rfl⟩

theorem DoWhileRun.step {f : List Bool → List Bool} {B : ℕ} {x y : List Bool}
    (hx : x.length ≤ B) (hy : y.length ≤ B) (h : f x = true :: y) :
    DoWhileRun f B x 1 y := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · cases Nat.lt_one_iff.mp hi; exact ⟨y, h⟩
  · cases i with
    | zero => exact hx
    | succ i => cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hi); rw [doWhileState_succ_cont _ _ _ h, doWhileState_zero]; exact hy
  · rw [doWhileState_succ_cont _ _ _ h, doWhileState_zero]

theorem DoWhileRun.trans {f : List Bool → List Bool} {B t1 t2 : ℕ} {x y z : List Bool}
    (h1 : DoWhileRun f B x t1 y) (h2 : DoWhileRun f B y t2 z) :
    DoWhileRun f B x (t1 + t2) z := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · by_cases hlt : i < t1
    · exact h1.1 i hlt
    · rw [show i = t1 + (i - t1) by omega, doWhileState_add_uncond, h1.2.2]
      exact h2.1 (i - t1) (by omega)
  · by_cases hle : i ≤ t1
    · exact h1.2.1 i hle
    · rw [show i = t1 + (i - t1) by omega, doWhileState_add_uncond, h1.2.2]
      exact h2.2.1 (i - t1) (by omega)
  · rw [doWhileState_add_uncond, h1.2.2, h2.2.2]

/-! ## 2. Internal state representation & dispatch -/

/-- Canonical internal state `false :: false :: false :: false :: packDetPayload ...`. -/
def mkInternalState (phase fixed graph sat cand : List Bool) : List Bool :=
  false :: false :: false :: false :: packDetPayload phase fixed graph sat cand

theorem detStep_phase0 (transMode : Bool) (hdr graph sat cand : List Bool) :
    detConstructStep transMode (mkInternalState [] hdr graph sat cand) = phase0HeaderStep transMode hdr := by
  unfold detConstructStep mkInternalState; rw [isInternalStateBits_internal]
  dsimp only [iteBits, stripInternalTag, List.tail_cons, packDetPayload]
  simp only [unpackFst_packPair, unpackSnd_packPair, unaryEq_encNat 0 0]; rfl

theorem detStep_phase1 (transMode : Bool) (fixed graph sat cand : List Bool) :
    detConstructStep transMode (mkInternalState [true] fixed graph sat cand) = phase1CheckSizeStep fixed graph := by
  unfold detConstructStep mkInternalState; rw [isInternalStateBits_internal]
  dsimp only [iteBits, stripInternalTag, List.tail_cons, packDetPayload]
  simp only [unpackFst_packPair, unpackSnd_packPair]; rfl

theorem detStep_phase2 (transMode : Bool) (fixed graph sat cand : List Bool) :
    detConstructStep transMode (mkInternalState [true, true] fixed graph sat cand) = phase2SaturateStep fixed graph sat := by
  unfold detConstructStep mkInternalState; rw [isInternalStateBits_internal]
  dsimp only [iteBits, stripInternalTag, List.tail_cons, packDetPayload]
  simp only [unpackFst_packPair, unpackSnd_packPair]; rfl

theorem detStep_phase3 (transMode : Bool) (fixed graph sat cand : List Bool) :
    detConstructStep transMode (mkInternalState [true, true, true] fixed graph sat cand) = phase3ScanStep fixed graph sat := by
  unfold detConstructStep mkInternalState; rw [isInternalStateBits_internal]
  dsimp only [iteBits, stripInternalTag, List.tail_cons, packDetPayload]
  simp only [unpackFst_packPair, unpackSnd_packPair]; rfl

theorem detStep_phase4 (transMode : Bool) (fixed graph sat cand : List Bool) :
    detConstructStep transMode (mkInternalState [true, true, true, true] fixed graph sat cand) = phase4SearchStep fixed graph sat cand := by
  unfold detConstructStep mkInternalState; rw [isInternalStateBits_internal]
  dsimp only [iteBits, stripInternalTag, List.tail_cons, packDetPayload]
  simp only [unpackFst_packPair, unpackSnd_packPair]; rfl

theorem mkInternalState_length (p f g s c : List Bool) :
    (mkInternalState p f g s c).length =
      4 + (2 * p.length + (2 * f.length + (2 * g.length + (2 * s.length + c.length + 1) + 1) + 1) + 1) := by
  unfold mkInternalState packDetPayload; simp only [List.length_cons, packPair_length]; omega

/-- Uniform polynomial state-length bound (independent of `L(k, r)` and `2^k`). -/
def detStateBound (k n eLen : ℕ) : ℕ :=
  100 * (k + n + eLen + 1) ^ 3 + 200

theorem mkInternalState_length_le {k n eLen : ℕ} {p f g s c : List Bool}
    (hp : p.length ≤ 4)
    (hf : f.length ≤ 10 * (k + n + eLen + 1))
    (hg : g.length ≤ 4 * (k + n + eLen + 1) ^ 2 + 10)
    (hs : s.length ≤ 16 * (k + n + eLen + 1) ^ 3 + 40)
    (hc : c.length ≤ 16 * (k + n + eLen + 1) ^ 2 + 40) :
    (mkInternalState p f g s c).length ≤ detStateBound k n eLen := by
  rw [mkInternalState_length]; unfold detStateBound
  set N := k + n + eLen + 1
  have : N ≤ N ^ 2 := by nlinarith
  have : N ^ 2 ≤ N ^ 3 := by nlinarith
  omega

private theorem detFixed_len_le {k nMax eLen b : ℕ} (hb : b ≤ k) (f1 f2 : Fin k → Bool) :
    (packPair (encNat k) (packPair (encMask k f1) (packPair (encMask k f2) (encNat b)))).length ≤
      10 * (k + nMax + eLen + 1) := by
  simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encMask_length]; omega

private theorem detGraph_len_le {k n nMax eLen : ℕ} (hn : n ≤ nMax) (G : EdgeListGraph k n) :
    (packPair (encNat n) (encEdgeListAdj G)).length ≤ 4 * (k + nMax + eLen + 1) ^ 2 + 10 := by
  simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encEdgeListAdj_eq_encAdj, encAdj_length]
  set N := k + nMax + eLen + 1
  have hsq : (k + n) * (k + n) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hn2 : n ≤ N ^ 2 := by rw [sq]; exact (by omega : n ≤ N).trans (Nat.le_mul_of_pos_right N (by omega))
  omega

private theorem detSat_len_le {k n nMax eLen idx : ℕ} (hn : n ≤ nMax) (hidx : idx ≤ (k + n) * (k + n))
    (wv : Fin (k + n) → Fin (k + n) → Bool) (wm : Fin (k + n) → Fin (k + n) → Finset (Fin k))
    (mask : List Bool) (hmlen : mask.length ≤ k) :
    (packPair (encNat idx) (packPair (encAdj (k + n) wv) (packPair (encWitMasks k (k + n) wm) mask))).length ≤
      16 * (k + nMax + eLen + 1) ^ 3 + 40 := by
  simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encAdj_length, encWitMasks_length]
  set N := k + nMax + eLen + 1
  have hsq : (k + n) * (k + n) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (k + n) * (k + n) * k ≤ N ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul hsq (by omega : k ≤ N)
  have hvv3 : (k + n) * (k + n) ≤ N ^ 3 := hsq.trans hN3
  have hk3 : k ≤ N ^ 3 := (by omega : k ≤ N).trans (hN2.trans hN3)
  omega

private theorem detSatEmpty_len_le {k nMax eLen : ℕ} (mask : List Bool) (hmlen : mask.length ≤ k) :
    (packPair [] (packPair [] (packPair [] mask))).length ≤ 16 * (k + nMax + eLen + 1) ^ 3 + 40 := by
  simp only [packPair_length, List.length_nil]
  set N := k + nMax + eLen + 1
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hk3 : k ≤ N ^ 3 := (by omega : k ≤ N).trans (hN2.trans hN3)
  omega

private theorem detCand_len_le {k n m nMax eLen ci : ℕ} (hn : n ≤ nMax) (hm : m ≤ nMax)
    (hci : ci ≤ k + n + 1) (C : EdgeListGraph k n) (xWit : Finset (Fin k))
    (act : List Bool) (hact : act.length ≤ 1) (hG : List Bool)
    (hhG : hG.length ≤ 4 * (k + nMax + eLen + 1) ^ 2 + 10) :
    (packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
      (packPair (encNat ci) (packPair act hG)))).length ≤ 16 * (k + nMax + eLen + 1) ^ 2 + 40 := by
  simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encMask_length,
    encEdgeListAdj_eq_encAdj, encAdj_length]
  set N := k + nMax + eLen + 1
  have hsq : (k + n) * (k + n) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hN2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
  omega

/-! ## 3. Shared arithmetic, oracle, and bounded-mask-walk helpers -/

theorem unaryDiv_encNat_eq {idx v : ℕ} (hv : 0 < v) :
    unaryDiv (encNat idx) (encNat v) = encNat (idx / v) := by
  have hlen : (unaryDiv (encNat idx) (encNat v)).length = idx / v := by
    rw [unaryDiv_length, DeterministicPhaseCorrectness.encNat_length, DeterministicPhaseCorrectness.encNat_length]
  have hall : ∀ c ∈ unaryDiv (encNat idx) (encNat v), c = true := by
    unfold unaryDiv
    cases hv_eq : encNat v with
    | nil =>
      exfalso; have := congrArg List.length hv_eq
      simp [DeterministicPhaseCorrectness.encNat_length] at this; omega
    | cons b0 bs =>
      let stp : List Bool → List Bool → List Bool := fun _ acc =>
        let next := true :: acc
        iteBits (unaryLe (List.replicate (next.length * (b0 :: bs).length) true) (encNat idx)) next acc
      have hfl : ∀ cl, ∀ c ∈ fixedLoop (encNat idx) [] stp cl, c = true := by
        intro cl; induction cl with
        | nil => intro c hc; simp [fixedLoop] at hc
        | cons _ cls ih =>
          intro c hc
          have hc' := List.mem_of_mem_take hc
          simp only [stp] at hc'
          revert hc'
          refine iteBits_cases (P := fun y => c ∈ y → c = true) _ _ _
            (fun _ hc' => (List.mem_cons.mp hc').elim id (ih c)) (fun _ => ih c)
      exact hfl (encNat idx)
  exact List.eq_replicate_iff.mpr ⟨hlen, hall⟩

theorem buildRow_false_eq_replicate (m : ℕ) :
    buildRow (fun _ => false) (encNat m) = List.replicate m false := by
  apply List.ext_getElem (by rw [buildRow_length, DeterministicPhaseCorrectness.encNat_length, List.length_replicate])
  intro i h1 _
  rw [List.getElem_replicate]
  exact buildRow_getElem (fun _ => false) m i (by rw [buildRow_length, DeterministicPhaseCorrectness.encNat_length] at h1; exact h1)

theorem unaryMinBits_encNat_add2 (k m : ℕ) :
    unaryMinBits (encNat k) (true :: true :: encNat m) = encNat (min k (m + 2)) := by
  unfold unaryMinBits
  rw [show true :: true :: encNat m = encNat (m + 2) from by simp [encNat, List.replicate_succ], unaryLt_encNat]
  by_cases hlt : k < m + 2
  · simp [hlt, iteBits, Nat.min_eq_left (le_of_lt hlt)]
  · simp [hlt, iteBits, Nat.min_eq_right (le_of_not_gt hlt)]

theorem choosePrefix_ge_one (k b : ℕ) : 1 ≤ choosePrefix k b := by
  induction b with
  | zero => simp [choosePrefix]
  | succ _ ih => simp [choosePrefix]; omega

theorem edmondsOracle_feasible_iff {k n : ℕ} (G : EdgeListGraph k n) (X : Finset (Fin k)) :
    Edmonds.edmondsOracle k n G (retainedVertices X) = true ↔ Feasible G.toGraph X := by
  change Edmonds.edmondsOracleFamily k n G (retainedVertices X) = true ↔ _
  rw [Edmonds.edmondsOracleFamily_correct k n G (retainedVertices X), coe_retainedVertices, ← feasible_iff_matchingOn]

/-- Generic bounded-subset-mask walk for `doWhileState`. -/
theorem boundedMaskWalk_exec
    (step : List Bool → List Bool)
    (k b B : ℕ)
    (mkSt : List Bool → List Bool)
    (hit : List Bool → Bool)
    (hitSt : List Bool → List Bool)
    (missSt : List Bool)
    (hstep : ∀ mask, mask.length = k →
      step (mkSt mask) =
        if hit mask then true :: hitSt mask
        else match nextBoundedMaskOpt k b mask with
             | some nxt => true :: mkSt nxt
             | none => true :: missSt)
    (hlen_mk : ∀ mask, mask.length = k → (mkSt mask).length ≤ B)
    (hlen_hit : ∀ mask, mask.length = k → hit mask = true → (hitSt mask).length ≤ B)
    (hlen_miss : missSt.length ≤ B) :
    ∃ t : ℕ, t ≤ choosePrefix k b ∧ 1 ≤ t ∧
      (∀ i < t, ∃ y, step (doWhileState step i (mkSt (List.replicate k false))) = true :: y) ∧
      (∀ i ≤ t, (doWhileState step i (mkSt (List.replicate k false))).length ≤ B) ∧
      ((∃ msk ∈ collectMasks k b (choosePrefix k b) (List.replicate k false),
          hit msk = true ∧ doWhileState step t (mkSt (List.replicate k false)) = hitSt msk) ∨
       (doWhileState step t (mkSt (List.replicate k false)) = missSt ∧
          ∀ msk ∈ collectMasks k b (choosePrefix k b) (List.replicate k false), hit msk = false)) := by
  obtain ⟨hseq_valid, _, hseq_len, hseq_last⟩ := boundedSubsetEnum_complete k b
  have hwalk : ∀ (rem : ℕ) (cur : List Bool),
      1 ≤ rem →
      (∀ m ∈ collectMasks k b rem cur, m.length = k) →
      (collectMasks k b rem cur).length = rem →
      (∀ hne : collectMasks k b rem cur ≠ [], nextBoundedMaskOpt k b ((collectMasks k b rem cur).getLast hne) = none) →
      ∃ t : ℕ, t ≤ rem ∧ 1 ≤ t ∧
        (∃ out, DoWhileRun step B (mkSt cur) t out ∧
          ((∃ msk ∈ collectMasks k b rem cur, hit msk = true ∧ out = hitSt msk) ∨
           (out = missSt ∧ ∀ msk ∈ collectMasks k b rem cur, hit msk = false))) := by
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ rem ih =>
      intro cur _ hl_valid hl_len hl_last
      have hcur_mem : cur ∈ collectMasks k b (rem + 1) cur := by
        unfold collectMasks; cases nextBoundedMaskOpt k b cur <;> simp
      have hcur_len : cur.length = k := hl_valid cur hcur_mem
      have hs0 := hstep cur hcur_len
      cases hhit : hit cur with
      | true =>
        simp only [hhit, ↓reduceIte] at hs0
        exact ⟨1, by omega, le_rfl, hitSt cur, DoWhileRun.step (hlen_mk cur hcur_len) (hlen_hit cur hcur_len hhit) hs0,
          Or.inl ⟨cur, hcur_mem, hhit, rfl⟩⟩
      | false =>
        simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hs0
        cases hopt : nextBoundedMaskOpt k b cur with
        | none =>
          rw [hopt] at hs0
          have hl_eq : collectMasks k b (rem + 1) cur = [cur] := by simp [collectMasks, hopt]
          exact ⟨1, by omega, le_rfl, missSt, DoWhileRun.step (hlen_mk cur hcur_len) hlen_miss hs0,
            Or.inr ⟨rfl, fun m hm => by rw [hl_eq] at hm; simp at hm; subst hm; exact hhit⟩⟩
        | some nxt =>
          rw [hopt] at hs0
          have hl_eq : collectMasks k b (rem + 1) cur = cur :: collectMasks k b rem nxt := by simp [collectMasks, hopt]
          have hrem_pos : 1 ≤ rem := by
            cases rem with
            | zero =>
              have h1_eq : collectMasks k b 1 cur = [cur] := by simp [collectMasks, hopt]
              have hne : collectMasks k b 1 cur ≠ [] := by rw [h1_eq]; simp
              have hgl : (collectMasks k b 1 cur).getLast hne = cur := by rw [show (collectMasks k b 1 cur).getLast hne = ([cur].getLast (by simp)) from by simp [h1_eq]]; rfl
              have hlast := hl_last hne; rw [hgl, hopt] at hlast; cases hlast
            | succ _ => omega
          obtain ⟨t', ht'_le, ht'_pos, out, hrun', hspec'⟩ :=
            ih nxt hrem_pos
              (fun m hm => hl_valid m (by rw [hl_eq]; exact List.mem_cons_of_mem _ hm))
              (by rw [hl_eq, List.length_cons] at hl_len; omega)
              (fun hne => by
                have hne1 : collectMasks k b (rem + 1) cur ≠ [] := by rw [hl_eq]; simp
                simpa [hl_eq, List.getLast_cons hne] using hl_last hne1)
          have hstep1 := DoWhileRun.step (hlen_mk cur hcur_len) (hrun'.2.1 0 (Nat.zero_le _)) hs0
          refine ⟨1 + t', by omega, by omega, out, hstep1.trans hrun', ?_⟩
          rcases hspec' with ⟨m, hm, hm_hit, rfl⟩ | ⟨rfl, hall⟩
          · exact Or.inl ⟨m, by rw [hl_eq]; exact List.mem_cons_of_mem _ hm, hm_hit, rfl⟩
          · exact Or.inr ⟨rfl, fun m hm => by rw [hl_eq] at hm; rcases List.mem_cons.mp hm with rfl | hm'; exact hhit; exact hall m hm'⟩
  obtain ⟨t, ht_le, ht_pos, out, hrun, hspec⟩ :=
    hwalk (choosePrefix k b) (List.replicate k false) (choosePrefix_ge_one k b)
      (fun m hm => (hseq_valid m hm).1) hseq_len hseq_last
  refine ⟨t, ht_le, ht_pos, hrun.1, hrun.2.1, ?_⟩
  rcases hspec with ⟨m, hm, hh, rfl⟩ | ⟨rfl, hall⟩
  · exact Or.inl ⟨m, hm, hh, hrun.2.2⟩
  · exact Or.inr ⟨hrun.2.2, hall⟩

/-! ## 4. Phase 0: Header bit-shifting & initialization -/

theorem phase0_shift_bits (transMode : Bool) (doneCnt vals accBits : List Bool)
    (curVal : ℕ) (rest : List Bool) (B : ℕ)
    (hlen : ∀ i ≤ accBits.length,
      (mkInternalState [] (packPair doneCnt (packPair vals (packPair (accBits.drop i)
        (packPair (encNat ((accBits.take i).foldl (fun a b => if b then 2 * a + 1 else 2 * a) curVal)) rest)))) [] [] []).length ≤ B) :
    let st0 := mkInternalState [] (packPair doneCnt (packPair vals (packPair accBits (packPair (encNat curVal) rest)))) [] [] []
    let finalVal := accBits.foldl (fun a b => if b then 2 * a + 1 else 2 * a) curVal
    (∀ i < accBits.length, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st0) = true :: y) ∧
    (∀ i ≤ accBits.length, (doWhileState (detConstructStep transMode) i st0).length ≤ B) ∧
    doWhileState (detConstructStep transMode) accBits.length st0 =
      mkInternalState [] (packPair doneCnt (packPair vals (packPair [] (packPair (encNat finalVal) rest)))) [] [] [] := by
  induction accBits generalizing curVal with
  | nil =>
    exact ⟨fun _ h => by simp at h, fun i hi => by cases Nat.eq_zero_of_le_zero (by simpa using hi); exact hlen 0 le_rfl, rfl⟩
  | cons b bs ih =>
    dsimp only
    let nextVal := if b then 2 * curVal + 1 else 2 * curVal
    have hstep : detConstructStep transMode
        (mkInternalState [] (packPair doneCnt (packPair vals (packPair (b :: bs) (packPair (encNat curVal) rest)))) [] [] []) =
        true :: mkInternalState [] (packPair doneCnt (packPair vals (packPair bs (packPair (encNat nextVal) rest)))) [] [] [] := by
      rw [detStep_phase0]; unfold phase0HeaderStep; dsimp only
      simp only [unpackFst_packPair, unpackSnd_packPair]
      rw [show unaryLt [] (b :: bs) = [true] from by rw [unaryLt_eq]; simp]
      dsimp only [iteBits, List.tail_cons]
      have h2 : encNat curVal ++ encNat curVal = encNat (2 * curVal) := by rw [encNat_add, two_mul]
      cases b
      · simp only [nextVal, Bool.false_eq_true, ↓reduceIte, h2]; rfl
      · simp only [nextVal, ↓reduceIte, h2]; rw [show true :: encNat (2 * curVal) = encNat (2 * curVal + 1) from rfl]; rfl
    have hrun_tail : DoWhileRun (detConstructStep transMode) B
        (mkInternalState [] (packPair doneCnt (packPair vals (packPair bs (packPair (encNat nextVal) rest)))) [] [] [])
        bs.length
        (mkInternalState [] (packPair doneCnt (packPair vals (packPair [] (packPair (encNat (bs.foldl (fun a b => if b then 2 * a + 1 else 2 * a) nextVal)) rest)))) [] [] []) :=
      ih nextVal (fun i hi => by simpa [nextVal, List.take_succ_cons, List.drop_succ_cons, List.foldl_cons] using hlen (i + 1) (Nat.succ_le_succ hi))
    have hrun := (DoWhileRun.step (by simpa using hlen 0 (Nat.zero_le _)) (hrun_tail.2.1 0 (Nat.zero_le _)) hstep).trans hrun_tail
    simpa only [DoWhileRun, List.length_cons, Nat.add_comm 1 bs.length, List.foldl_cons, nextVal] using hrun

theorem phase0_exec {k n : ℕ} (G : EdgeListGraph k n) (transMode : Bool)
    (Y_in : Finset (Fin k))
    (hY_in : transMode = true → Feasible G.toGraph Y_in) :
    let x := if transMode then encodeBinaryGraph G ++ encMask k (fun t => decide (t ∈ Y_in))
             else encodeBinaryGraph G
    let B := detStateBound k (n + k) x.length
    (∃ t0 ≤ x.length + 4,
      (∀ i < t0, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i x) = true :: y) ∧
      (∀ i ≤ t0, (doWhileState (detConstructStep transMode) i x).length ≤ B) ∧
      ((transMode = false ∧ (∀ X : Finset (Fin k), ¬ Feasible G.toGraph X) ∧
        detConstructStep transMode (doWhileState (detConstructStep transMode) t0 x) =
          false :: encodeBinaryGraph (canonicalInput (emptyFamilyGraph k).2)) ∨
       (∃ (flipY yRef : Finset (Fin k)) (b : ℕ),
         let G0 := flipEdgeListSet G flipY
         let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
           (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
         let graph0 := packPair (encNat (n + (flipY.sort (· ≤ ·)).length)) (encEdgeListAdj G0)
         (transMode = false → yRef = flipY ∧ Feasible G.toGraph flipY ∧
           (∀ Z : Finset (Fin k), Feasible G.toGraph Z → Z.card ≤ flipY.card) ∧
           b = min k (flipY.card + 2)) ∧
         (transMode = true → flipY = Y_in ∧ yRef = ∅ ∧
           (∀ Z : Finset (Fin k), Feasible G0.toGraph Z → Z.card + 2 ≤ b ∨ b = k) ∧
           (∃ U : Finset (Fin k), Feasible G0.toGraph U ∧
             (∀ Z : Finset (Fin k), Feasible G0.toGraph Z → Z.card ≤ U.card) ∧
             b = min k (U.card + 2))) ∧
         Feasible G0.toGraph ∅ ∧
         StateCap G0 yRef b ∧
         b ≤ k ∧
         doWhileState (detConstructStep transMode) t0 x =
           mkInternalState [true] fixed graph0 [] []))) := by
  classical
  dsimp only
  let tailBits := if transMode then encMask k (fun t => decide (t ∈ Y_in)) else []
  let x := encodeBinaryGraph G ++ tailBits
  let B := detStateBound k (n + k) x.length
  have htail0 : k = 0 → tailBits = [] := fun hk => by subst hk; cases transMode <;> rfl
  have hx_eq : (if transMode then encodeBinaryGraph G ++ encMask k (fun t => decide (t ∈ Y_in))
                else encodeBinaryGraph G) = x := by cases transMode <;> simp [x, tailBits]
  rw [hx_eq]
  let eBits := G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)
  let s1 := encodeBinaryNat n ++ encodeBinaryNat G.edges.length ++ eBits ++ tailBits
  let s2 := encodeBinaryNat G.edges.length ++ eBits ++ tailBits
  let s3 := eBits ++ tailBits
  have hx_split : x = encodeBinaryNat k ++ s1 := by simp [x, encodeBinaryGraph, eBits, s1, List.append_assoc]
  have hs1_split : s1 = encodeBinaryNat n ++ s2 := by simp [s1, s2, List.append_assoc]
  have hs2_split : s2 = encodeBinaryNat G.edges.length ++ s3 := by simp [s2, s3, List.append_assoc]
  have hpeel_k := peelBinNatBits_encodeBinaryNat k s1
  have hpeel_n := peelBinNatBits_encodeBinaryNat n s2
  have hpeel_m := peelBinNatBits_encodeBinaryNat G.edges.length s3
  have hlen_bits : ∀ m s,
      (unpackFst (peelBinNatBits (encodeBinaryNat m ++ s))).length + (unpackSnd (peelBinNatBits (encodeBinaryNat m ++ s))).length ≤
        (encodeBinaryNat m ++ s).length := fun m s => by
    rw [peelBinNatBits_encodeBinaryNat, unpackFst_packPair, unpackSnd_packPair]
    unfold encodeBinaryNat; simp; omega
  let bK := (Computability.encodeNat k).reverse
  let bN := (Computability.encodeNat n).reverse
  let bM := (Computability.encodeNat G.edges.length).reverse
  have hlen_s1 : s1.length ≤ x.length := by have := congrArg List.length hx_split; simp at this; omega
  have hlen_s2 : s2.length ≤ s1.length := by have := congrArg List.length hs1_split; simp at this; omega
  have hlen_s3 : s3.length ≤ s2.length := by have := congrArg List.length hs2_split; simp at this; omega
  have hlen_bK : bK.length + s1.length ≤ x.length := by
    have := hlen_bits k s1; rw [hpeel_k, unpackFst_packPair, unpackSnd_packPair] at this; rw [hx_split]; exact this
  have hlen_bN : bN.length + s2.length ≤ s1.length := by
    have := hlen_bits n s2; rw [hpeel_n, unpackFst_packPair, unpackSnd_packPair] at this; rw [hs1_split]; exact this
  have hlen_bM : bM.length + s3.length ≤ s2.length := by
    have := hlen_bits G.edges.length s3; rw [hpeel_m, unpackFst_packPair, unpackSnd_packPair] at this; rw [hs2_split]; exact this
  have hfold_le : ∀ (bs : List Bool) (i : ℕ), i ≤ bs.length →
      (bs.take i).foldl (fun a b => if b then 2 * a + 1 else 2 * a) 0 ≤
        bs.foldl (fun a b => if b then 2 * a + 1 else 2 * a) 0 := fun bs i _ => by
    have hge : ∀ (l : List Bool) (a : ℕ), a ≤ l.foldl (fun x b => if b then 2 * x + 1 else 2 * x) a := by
      intro l; induction l with
      | nil => intro _; exact le_rfl
      | cons c cs ih => intro a; simp only [List.foldl_cons]; exact le_trans (by cases c <;> simp <;> omega) (ih _)
    conv_rhs => rw [← List.take_append_drop i bs, List.foldl_append]
    exact hge _ _
  have hvalK := decodeNat_msb_fold k
  have hvalN := decodeNat_msb_fold n
  have hvalM := decodeNat_msb_fold G.edges.length
  have hE_le : G.edges.length ≤ x.length := by
    have hgen : ∀ es : List (EdgeListGraph.Edge k n),
        es.length ≤ (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length := by
      intro es; induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have : 1 ≤ (encodeBinaryVertex e.1).length := by unfold encodeBinaryVertex encodeBinaryNat; simp; omega
        omega
    have h1 : G.edges.length ≤ eBits.length := hgen G.edges
    have h2 : eBits.length ≤ s3.length := by simp [s3]
    omega
  have hB_hdr : ∀ (dc va cb cu rs : List Bool),
      dc.length ≤ 2 → va.length ≤ 2 * k + n + 2 → cb.length ≤ x.length →
      cu.length ≤ k + n + x.length → rs.length ≤ x.length →
      (mkInternalState [] (packPair dc (packPair va (packPair cb (packPair cu rs)))) [] [] []).length ≤ B := by
    intro dc va cb cu rs _ _ _ _ _
    rw [mkInternalState_length]; simp only [packPair_length, List.length_nil]; unfold B detStateBound
    set N := k + (n + k) + x.length + 1
    have hN1 : 1 ≤ N := by omega
    have : N ≤ N ^ 2 := by nlinarith
    have : N ^ 2 ≤ N ^ 3 := by nlinarith
    omega
  have hx_len : x.length ≤ B := by
    unfold B detStateBound; set N := k + (n + k) + x.length + 1
    have hN1 : 1 ≤ N := by omega
    have : N ≤ N ^ 2 := by nlinarith
    have : N ^ 2 ≤ N ^ 3 := by nlinarith
    omega
  have hstep_raw : detConstructStep transMode x =
      true :: mkInternalState [] (packPair [] (packPair [] (packPair bK (packPair (encNat 0) s1)))) [] [] [] := by
    unfold detConstructStep; rw [DeterministicPhaseCorrectness.isInternalStateBits_raw G tailBits htail0]
    dsimp only [iteBits, phaseRawEntryStep]; rw [hx_split, hpeel_k, unpackFst_packPair, unpackSnd_packPair]; rfl
  have hrunK : DoWhileRun (detConstructStep transMode) B
      (mkInternalState [] (packPair [] (packPair [] (packPair bK (packPair (encNat 0) s1)))) [] [] []) bK.length
      (mkInternalState [] (packPair [] (packPair [] (packPair [] (packPair (encNat k) s1)))) [] [] []) := by
    have h := phase0_shift_bits transMode [] [] bK 0 s1 B (fun i hi =>
      hB_hdr _ _ _ _ _ (by simp) (by simp) (by simp; omega)
        (by rw [DeterministicPhaseCorrectness.encNat_length]; exact le_trans (hfold_le bK i hi) (by dsimp only [bK]; rw [hvalK]; omega)) (by omega))
    exact ⟨h.1, h.2.1, by simpa only [bK, hvalK] using h.2.2⟩
  have hstep_KN : detConstructStep transMode
      (mkInternalState [] (packPair [] (packPair [] (packPair [] (packPair (encNat k) s1)))) [] [] []) =
      true :: mkInternalState [] (packPair [true] (packPair (encNat k) (packPair bN (packPair (encNat 0) s2)))) [] [] [] := by
    rw [detStep_phase0]; unfold phase0HeaderStep; dsimp only
    simp only [unpackFst_packPair, unpackSnd_packPair, unaryLt_encNat 0 0, unaryEq_encNat 0 0]
    dsimp only [iteBits]; rw [hs1_split, hpeel_n, unpackFst_packPair, unpackSnd_packPair]; rfl
  have hrunN : DoWhileRun (detConstructStep transMode) B
      (mkInternalState [] (packPair [true] (packPair (encNat k) (packPair bN (packPair (encNat 0) s2)))) [] [] []) bN.length
      (mkInternalState [] (packPair [true] (packPair (encNat k) (packPair [] (packPair (encNat n) s2)))) [] [] []) := by
    have h := phase0_shift_bits transMode [true] (encNat k) bN 0 s2 B (fun i hi =>
      hB_hdr _ _ _ _ _ (by simp) (by rw [DeterministicPhaseCorrectness.encNat_length]; omega) (by simp; omega)
        (by rw [DeterministicPhaseCorrectness.encNat_length]; exact le_trans (hfold_le bN i hi) (by dsimp only [bN]; rw [hvalN]; omega)) (by omega))
    exact ⟨h.1, h.2.1, by simpa only [bN, hvalN] using h.2.2⟩
  have hstep_NM : detConstructStep transMode
      (mkInternalState [] (packPair [true] (packPair (encNat k) (packPair [] (packPair (encNat n) s2)))) [] [] []) =
      true :: mkInternalState [] (packPair [true, true] (packPair (packPair (encNat k) (encNat n)) (packPair bM (packPair (encNat 0) s3)))) [] [] [] := by
    rw [detStep_phase0]; unfold phase0HeaderStep; dsimp only
    simp only [unpackFst_packPair, unpackSnd_packPair, unaryLt_encNat 0 0]
    dsimp only [iteBits]; rw [hs2_split, hpeel_m, unpackFst_packPair, unpackSnd_packPair]; rfl
  have hrunM : DoWhileRun (detConstructStep transMode) B
      (mkInternalState [] (packPair [true, true] (packPair (packPair (encNat k) (encNat n)) (packPair bM (packPair (encNat 0) s3)))) [] [] []) bM.length
      (mkInternalState [] (packPair [true, true] (packPair (packPair (encNat k) (encNat n)) (packPair [] (packPair (encNat G.edges.length) s3)))) [] [] []) := by
    have h := phase0_shift_bits transMode [true, true] (packPair (encNat k) (encNat n)) bM 0 s3 B (fun i hi =>
      hB_hdr _ _ _ _ _ (by simp) (by simp [packPair_length, DeterministicPhaseCorrectness.encNat_length]; omega) (by simp; omega)
        (by rw [DeterministicPhaseCorrectness.encNat_length]; exact le_trans (hfold_le bM i hi) (by dsimp only [bM]; rw [hvalM]; omega)) (by omega))
    exact ⟨h.1, h.2.1, by simpa only [bM, hvalM] using h.2.2⟩
  let tPre := 1 + bK.length + 1 + bN.length + 1 + bM.length
  let stPre := mkInternalState []
    (packPair [true, true] (packPair (packPair (encNat k) (encNat n)) (packPair [] (packPair (encNat G.edges.length) s3)))) [] [] []
  have hpre_reach : DoWhileRun (detConstructStep transMode) B x tPre stPre :=
    (DoWhileRun.step hx_len (hrunK.2.1 0 (Nat.zero_le _)) hstep_raw)
      |>.trans hrunK
      |>.trans (DoWhileRun.step (by rw [← hrunK.2.2]; exact hrunK.2.1 bK.length le_rfl) (hrunN.2.1 0 (Nat.zero_le _)) hstep_KN)
      |>.trans hrunN
      |>.trans (DoWhileRun.step (by rw [← hrunN.2.2]; exact hrunN.2.1 bN.length le_rfl) (hrunM.2.1 0 (Nat.zero_le _)) hstep_NM)
      |>.trans hrunM
  have hstep_pre : detConstructStep transMode stPre =
      finishHeaderInit transMode (encNat k) (encNat n) (encNat G.edges.length) s3 := by
    rw [detStep_phase0]; unfold phase0HeaderStep; dsimp only
    simp only [unpackFst_packPair, unpackSnd_packPair, unaryLt_encNat 0 0]; rfl
  have hadj_eq : buildAdjFromBinEdges (true :: (encNat k ++ encNat n)) (encNat k ++ encNat n)
      (encNat G.edges.length) s3 = encEdgeListAdj G := by
    rw [encNat_add]; exact buildAdjFromBinEdges_encEdgeListAdj G tailBits
  have hrest_eq : unpackSnd (scanBinEdgesState (true :: (encNat k ++ encNat n)) (encNat k ++ encNat n)
      (encNat G.edges.length) s3) = tailBits := by
    rw [encNat_add]; exact scanBinEdgesState_rest G tailBits
  have hinit_len : ∀ (fY yR : Finset (Fin k)) (b : ℕ), b ≤ k →
      (mkInternalState [true]
        (packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ fY)))
          (packPair (encMask k (fun t => decide (t ∈ yR))) (encNat b))))
        (packPair (encNat (n + (fY.sort (· ≤ ·)).length)) (encEdgeListAdj (flipEdgeListSet G fY))) [] []).length ≤ B := by
    intro fY yR b hb
    have hcard : fY.card ≤ k := by simpa using Finset.card_le_univ fY
    apply mkInternalState_length_le (by simp)
      (by simp [packPair_length, DeterministicPhaseCorrectness.encNat_length, encMask_length]; omega) _ (by simp) (by simp)
    simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encEdgeListAdj_eq_encAdj, encAdj_length, Finset.length_sort]
    set N := k + (n + k) + x.length + 1
    have h1 : k + (n + fY.card) ≤ N := by omega
    have h2 : (k + (n + fY.card)) * (k + (n + fY.card)) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
    have h3 : n + fY.card ≤ N ^ 2 := by rw [sq]; exact (by omega : n + fY.card ≤ N).trans (Nat.le_mul_of_pos_right N (by omega))
    omega
  cases transMode with
  | false =>
    by_cases hfeas : ∃ X : Finset (Fin k), Feasible G.toGraph X
    · obtain ⟨yMax, hfind_eq, hyMax_feas, hyMax_max⟩ := findMaxStateBits_spec G hfeas
      let b := min k (yMax.card + 2)
      let G0 := flipEdgeListSet G yMax
      let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ yMax)))
        (packPair (encMask k (fun t => decide (t ∈ yMax))) (encNat b)))
      let graph0 := packPair (encNat (n + (yMax.sort (· ≤ ·)).length)) (encEdgeListAdj G0)
      have hstep_init : detConstructStep false stPre = true :: mkInternalState [true] fixed graph0 [] [] := by
        rw [hstep_pre]; unfold finishHeaderInit; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hadj_eq, hfind_eq]; unfold initOrigCore; dsimp only
        rw [unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
        rw [padFalse_encMask, countTrue_encMask_finset, unaryMinBits_encNat_add2, flipAdjBits_spec G yMax]; rfl
      have hrun := hpre_reach.trans (DoWhileRun.step (by rw [← hpre_reach.2.2]; exact hpre_reach.2.1 tPre le_rfl)
        (hinit_len yMax yMax b (Nat.min_le_left _ _)) hstep_init)
      refine ⟨tPre + 1, by omega, hrun.1, hrun.2.1, Or.inr ⟨yMax, yMax, b,
        fun _ => ⟨rfl, hyMax_feas, hyMax_max, rfl⟩, fun h => Bool.noConfusion h,
        flipEdgeListSet_normalized G yMax hyMax_feas, fun Z hZ => ?_, Nat.min_le_left _ _, hrun.2.2⟩⟩
      have h1 : Feasible G.toGraph Z := by
        simpa only [symmDiff_symmDiff_cancel_right] using (feasible_flipEdgeListSet G yMax (Z ∆ yMax)).mp hZ
      exact le_min (by simpa using Finset.card_le_univ Z) (by have := hyMax_max Z h1; omega)
    · push_neg at hfeas
      have hhalt : detConstructStep false stPre =
          false :: encodeBinaryGraph (canonicalInput (emptyFamilyGraph k).2) := by
        rw [hstep_pre]; unfold finishHeaderInit; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hadj_eq, findMaxStateBits_none G hfeas]; unfold initOrigCore; dsimp only
        rw [unpackFst_packPair]; dsimp only [iteBits]; unfold haltEmptyFamilyBits haltOut
        apply congrArg (List.cons false)
        have hempty_adj : buildRow (fun _ => false) (List.replicate ((true :: encNat k).length * (true :: encNat k).length) true) =
            encEdgeListAdj (emptyFamilyGraph k).2 := by
          rw [encEdgeListAdj_eq_encAdj, show (true :: encNat k).length = k + 1 by simp [DeterministicPhaseCorrectness.encNat_length]]
          have hfm_rep : ∀ a b, (List.range a).flatMap (fun _ => List.replicate b false) = List.replicate (a * b) false := by
            intro a b; induction a with
            | zero => simp
            | succ a ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul, List.replicate_add]
          have h1 : encAdj (k + 1) (fun x y => (emptyFamilyGraph k).2.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)) =
              List.replicate ((k + 1) * (k + 1)) false := by
            unfold encAdj; rw [BitPolyEdmondsCorrect.concatRows_eq_flatMap]
            trans ((List.range (k + 1)).flatMap (fun _ => List.replicate (k + 1) false))
            · refine List.flatMap_congr fun i hi => ?_
              rw [List.mem_range] at hi; rw [← buildRow_false_eq_replicate (k + 1)]
              apply buildRow_congr; intro j hj
              simp only [DeterministicPhaseCorrectness.encNat_length, hi, hj, ↓reduceDIte]
              unfold emptyFamilyGraph EdgeListGraph.adjacent
              simp only [List.not_mem_nil, or_self, and_false, decide_false]
            · exact hfm_rep (k + 1) (k + 1)
          exact (buildRow_false_eq_replicate ((k + 1) * (k + 1))).trans h1.symm
        rw [hempty_adj, serializeAdjGraph_eq (emptyFamilyGraph k).2 _ (encNat k) [true]
          (adjRep_encEdgeListAdj _) (DeterministicPhaseCorrectness.encNat_length k) rfl]
        simp only [encodeGraphOutput, List.tail_cons]
      exact ⟨tPre, by omega, hpre_reach.1, hpre_reach.2.1, Or.inl ⟨rfl, hfeas, by rw [hpre_reach.2.2]; exact hhalt⟩⟩
  | true =>
    have hY_feas : Feasible G.toGraph Y_in := hY_in rfl
    let G0 := flipEdgeListSet G Y_in
    have hG0_norm : Feasible G0.toGraph ∅ := flipEdgeListSet_normalized G Y_in hY_feas
    obtain ⟨uMax, hfind_eq, huMax_feas, huMax_max⟩ := findMaxStateBits_spec G0 ⟨∅, hG0_norm⟩
    let b := min k (uMax.card + 2)
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ Y_in)))
      (packPair (encMask k (fun t => decide (t ∈ (∅ : Finset (Fin k))))) (encNat b)))
    let graph0 := packPair (encNat (n + (Y_in.sort (· ≤ ·)).length)) (encEdgeListAdj G0)
    have hstep_init : detConstructStep true stPre = true :: mkInternalState [true] fixed graph0 [] [] := by
      rw [hstep_pre]; unfold finishHeaderInit; simp only [↓reduceIte]
      rw [hadj_eq, hrest_eq]; simp only [tailBits, ↓reduceIte]
      rw [padFalse_encMask, flipAdjBits_spec G Y_in, unpackFst_packPair, unpackSnd_packPair, hfind_eq]
      unfold initTransCore; dsimp only
      rw [unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
      rw [padFalse_encMask, countTrue_encMask_finset, unaryMinBits_encNat_add2]
      have hyRef : buildRow (fun _ => false) (encNat k) = encMask k (fun t => decide (t ∈ (∅ : Finset (Fin k)))) := by
        unfold encMask; exact buildRow_congr fun i hi => by simp [hi]
      rw [hyRef]; rfl
    have hrun := hpre_reach.trans (DoWhileRun.step (by rw [← hpre_reach.2.2]; exact hpre_reach.2.1 tPre le_rfl)
      (hinit_len Y_in ∅ b (Nat.min_le_left _ _)) hstep_init)
    refine ⟨tPre + 1, by omega, hrun.1, hrun.2.1, Or.inr ⟨Y_in, ∅, b, fun h => Bool.noConfusion h, fun _ => ?_, hG0_norm, fun Z hZ => ?_, Nat.min_le_left _ _, hrun.2.2⟩⟩
    · refine ⟨rfl, rfl, fun Z hZ => ?_, ⟨uMax, huMax_feas, huMax_max, rfl⟩⟩
      have := huMax_max Z hZ
      by_cases hlt : k < uMax.card + 2
      · right; exact Nat.min_eq_left (le_of_lt hlt)
      · left; dsimp only [b]; rw [Nat.min_eq_right (le_of_not_gt hlt)]; omega
    · rw [show Z ∆ (∅ : Finset (Fin k)) = Z by simp [symmDiff]] at hZ
      exact le_min (by simpa using Finset.card_le_univ Z) (by have := huMax_max Z hZ; omega)

/-! ## 4. Phase 2 (`Saturate`) Execution Proof -/

/-- One inner loop of Phase 2 for a fixed pair `(a, b)` with `a < b` and `¬ G.toGraph.Adj a b`:
enumerates `mask` via `nextBoundedSubsetBits` up to `choosePrefix k b` steps.
Either finds a witness `X = Z ∆ yRef` where `G` and `G.addEdge (a, b)` disagree (recording it in
`(witValid, witMasks)`), OR exhausts all `Z` with `Z.card ≤ b` and adds edge `(a, b)` while
preserving `Equivalent`. -/
theorem phase2_one_pair {k n nMax eLen : ℕ} (transMode : Bool)
    (G : EdgeListGraph k n) (flipY yRef : Finset (Fin k)) (r : ℕ)
    (hn : n ≤ nMax)
    (hnorm : Feasible G.toGraph ∅)
    (hcap : StateCap G yRef r)
    (witValid : Fin (k + n) → Fin (k + n) → Bool)
    (witMasks : Fin (k + n) → Fin (k + n) → Finset (Fin k))
    (idx : ℕ) (hidx : idx < (k + n) * (k + n))
    (a bIdx : Fin (k + n))
    (ha_eq : idx / (k + n) = a.val) (hb_eq : idx % (k + n) = bIdx.val)
    (hab : a.val < bIdx.val)
    (hna : ¬ G.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx)) :
    let b := min k (r + 2)
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
      (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
    let st0 := mkInternalState [true, true] fixed
      (packPair (encNat n) (encEdgeListAdj G))
      (packPair (encNat idx) (packPair (encAdj (k + n) witValid)
        (packPair (encWitMasks k (k + n) witMasks) (List.replicate k false)))) []
    let B := detStateBound k nMax eLen
    ∃ (t : ℕ) (G' : EdgeListGraph k n)
      (witValid' : Fin (k + n) → Fin (k + n) → Bool)
      (witMasks' : Fin (k + n) → Fin (k + n) → Finset (Fin k)),
      t ≤ choosePrefix k b ∧
      1 ≤ t ∧
      (∀ i < t, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st0) = true :: y) ∧
      (∀ i ≤ t, (doWhileState (detConstructStep transMode) i st0).length ≤ B) ∧
      doWhileState (detConstructStep transMode) t st0 =
        mkInternalState [true, true] fixed
          (packPair (encNat n) (encEdgeListAdj G'))
          (packPair (encNat (idx + 1)) (packPair (encAdj (k + n) witValid')
            (packPair (encWitMasks k (k + n) witMasks') (List.replicate k false)))) [] ∧
      G.toGraph ≤ G'.toGraph ∧
      Equivalent G.toGraph G'.toGraph ∧
      (∀ x y : Fin (k + n), (x ≠ a ∨ y ≠ bIdx) → witValid' x y = witValid x y ∧ witMasks' x y = witMasks x y) ∧
      ((G'.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) ∧ witValid' a bIdx = witValid a bIdx) ∨
        (witValid' a bIdx = true ∧ ¬ Feasible G'.toGraph (witMasks' a bIdx) ∧
         Feasible (G'.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)).toGraph (witMasks' a bIdx))) := by
  classical
  dsimp only
  let b := min k (r + 2)
  have hb : b ≤ k := Nat.min_le_left _ _
  let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
    (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
  let B := detStateBound k nMax eLen
  let v := k + n
  have hv_pos : 0 < v := by omega
  let Gplus := G.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)
  -- State-length bound for any mask of length `k`
  have hst_len : ∀ (Gcur : EdgeListGraph k n) (idx' : ℕ) (wv : Fin v → Fin v → Bool)
      (wm : Fin v → Fin v → Finset (Fin k)) (mask : List Bool),
      idx' ≤ v * v → mask.length = k →
      (mkInternalState [true, true] fixed
        (packPair (encNat n) (encEdgeListAdj Gcur))
        (packPair (encNat idx') (packPair (encAdj v wv) (packPair (encWitMasks k v wm) mask))) []).length ≤ B :=
    fun Gcur idx' wv wm mask hidx' hmlen =>
      mkInternalState_length_le (by simp) (detFixed_len_le hb _ _) (detGraph_len_le hn Gcur)
        (detSat_len_le hn hidx' wv wm mask hmlen.le) (by simp)
  -- Common evaluation of `phase2SaturateStep` at `(G, witValid, witMasks, idx, mask)`
  have hstep_mask : ∀ (mask : List Bool), mask.length = k →
      let Z := maskToFinset k mask
      let X := Z ∆ yRef
      detConstructStep transMode
        (mkInternalState [true, true] fixed
          (packPair (encNat n) (encEdgeListAdj G))
          (packPair (encNat idx) (packPair (encAdj v witValid) (packPair (encWitMasks k v witMasks) mask))) []) =
      if (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k n Gplus (retainedVertices X)) then
        true :: mkInternalState [true, true] fixed
          (packPair (encNat n) (encEdgeListAdj G))
          (packPair (encNat (idx + 1))
            (packPair (encAdj v (fun x y => witValid x y || (decide (x = a) && decide (y = bIdx))))
              (packPair (encWitMasks k v (fun x y => if x = a ∧ y = bIdx then X else witMasks x y))
                (List.replicate k false)))) []
      else
        match nextBoundedMaskOpt k b mask with
        | some nxt =>
          true :: mkInternalState [true, true] fixed
            (packPair (encNat n) (encEdgeListAdj G))
            (packPair (encNat idx) (packPair (encAdj v witValid) (packPair (encWitMasks k v witMasks) nxt))) []
        | none =>
          true :: mkInternalState [true, true] fixed
            (packPair (encNat n) (encEdgeListAdj Gplus))
            (packPair (encNat (idx + 1)) (packPair (encAdj v witValid) (packPair (encWitMasks k v witMasks) (List.replicate k false)))) [] := by
    intro mask hmlen Z X
    rw [detStep_phase2]
    unfold phase2SaturateStep; dsimp only
    simp only [fixed, unpackFst_packPair, unpackSnd_packPair, encNat_add, DeterministicPhaseCorrectness.encNat_length]
    have hlt_v2 : unaryLt (encNat idx) (List.replicate (v * v) true) = [true] := by
      rw [unaryLt_eq, DeterministicPhaseCorrectness.encNat_length, List.length_replicate, if_pos hidx]
    erw [hlt_v2]; dsimp only [iteBits]
    have ha_div : unaryDiv (encNat idx) (encNat v) = encNat a.val := by
      rw [unaryDiv_encNat_eq hv_pos, ha_eq]
    have hb_sub : unarySub (encNat idx) (List.replicate (a.val * v) true) = encNat bIdx.val := by
      rw [show List.replicate (a.val * v) true = encNat (a.val * v) from rfl, unarySub_encNat]
      congr 1; have := Nat.div_add_mod idx v; rw [ha_eq, hb_eq] at this
      have hcomm : v * a.val = a.val * v := Nat.mul_comm v a.val; omega
    erw [ha_div]
    rw [DeterministicPhaseCorrectness.encNat_length]
    erw [hb_sub]
    rw [buildRow_false_eq_replicate k]
    have hlt_ab : unaryLt (encNat a.val) (encNat bIdx.val) = [true] := by
      rw [unaryLt_encNat, if_pos hab]
    have hna_adj : adjGetBits (encNat v) (encEdgeListAdj G) (encNat a.val) (encNat bIdx.val) = [] := by
      rw [encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ a bIdx]
      have hfa : G.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) = false := by
        cases h : G.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx)
        · rfl
        · exfalso; exact hna ((EdgeListGraph.adjacent_eq_true G _ _).mp h)
      rw [hfa]; rfl
    rw [hlt_ab, hna_adj]; dsimp only [boolAnd, boolNot, iteBits]
    have hmask_enc : mask = encMask k (fun t => decide (t ∈ Z)) := (encMask_maskToFinset hmlen).symm
    have hxor : xorMaskBits (encNat k) mask (encMask k (fun t => decide (t ∈ yRef))) =
        encMask k (fun t => decide (t ∈ X)) := by
      conv_lhs => rw [hmask_enc]
      exact xorMaskBits_spec Z yRef
    have hadd : addEdgeAdjBits (encNat v) (encEdgeListAdj G) (encNat a.val) (encNat bIdx.val) =
        encEdgeListAdj Gplus := addEdgeAdjBits_spec G a bIdx
    rw [hxor, retainedMaskBits_spec X, hadd,
      edmondsActiveMatchingBits_spec G (retainedVertices X),
      edmondsActiveMatchingBits_spec Gplus (retainedVertices X)]
    have hbxor : boolXorBits (if Edmonds.edmondsOracle k n G (retainedVertices X) = true then [true] else [])
        (if Edmonds.edmondsOracle k n Gplus (retainedVertices X) = true then [true] else []) =
        if (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k n Gplus (retainedVertices X)) then [true] else [] := by
      cases Edmonds.edmondsOracle k n G (retainedVertices X) <;>
      cases Edmonds.edmondsOracle k n Gplus (retainedVertices X) <;> rfl
    rw [hbxor]
    cases hd : (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k n Gplus (retainedVertices X))
    · simp only [Bool.false_eq_true, ↓reduceIte, iteBits]
      unfold nextBoundedMaskOpt
      cases huf : unpackFst (nextBoundedSubsetBits (encNat k) (encNat b) mask) with
      | nil => simp [huf, iteBits]; rfl
      | cons b0 bs0 =>
        cases b0
        · simp [huf, iteBits]; rfl
        · simp [huf, iteBits]; rfl
    · simp only [↓reduceIte, iteBits]
      rw [setWitValidBits_spec witValid a bIdx, setWitMaskBits_spec witMasks a bIdx X]
      rfl
  -- Enumerate the masks from the all-zero initial state.
  obtain ⟨_, hseq_cover, _, _⟩ := boundedSubsetEnum_complete k b
  obtain ⟨t, ht_le, ht_pos, hc, hlen, hspec⟩ :=
    boundedMaskWalk_exec (detConstructStep transMode) k b B
      (fun msk => mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
        (packPair (encNat idx) (packPair (encAdj v witValid) (packPair (encWitMasks k v witMasks) msk))) [])
      (fun msk =>
        let X := maskToFinset k msk ∆ yRef
        Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k n Gplus (retainedVertices X))
      (fun msk =>
        let X := maskToFinset k msk ∆ yRef
        mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
          (packPair (encNat (idx + 1))
            (packPair (encAdj v (fun x y => witValid x y || (decide (x = a) && decide (y = bIdx))))
              (packPair (encWitMasks k v (fun x y => if x = a ∧ y = bIdx then X else witMasks x y))
                (List.replicate k false)))) [])
      (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj Gplus))
        (packPair (encNat (idx + 1)) (packPair (encAdj v witValid) (packPair (encWitMasks k v witMasks) (List.replicate k false)))) [])
      (fun msk hm => by simpa only using hstep_mask msk hm)
      (fun msk hm => hst_len G idx witValid witMasks msk (le_of_lt hidx) hm)
      (fun _ _ _ => hst_len G (idx + 1) _ _ (List.replicate k false) hidx List.length_replicate)
      (hst_len Gplus (idx + 1) witValid witMasks (List.replicate k false) hidx List.length_replicate)
  have hle : G.toGraph ≤ Gplus.toGraph := by
    intro x y hxy; rw [EdgeListGraph.toGraph_addEdge]; exact Or.inl hxy
  rcases hspec with ⟨m, _, hdiff, hend⟩ | ⟨hend, hall⟩
  · let X := maskToFinset k m ∆ yRef
    have hbad : ¬ Feasible G.toGraph X := by
      intro hf
      have hf1 := (edmondsOracle_feasible_iff G X).mpr hf
      have hf2 := (edmondsOracle_feasible_iff Gplus X).mpr (feasible_mono hle hf)
      dsimp only at hdiff; rw [hf1, hf2] at hdiff; cases hdiff
    have hgood : Feasible Gplus.toGraph X := by
      apply (edmondsOracle_feasible_iff Gplus X).mp
      dsimp only at hdiff
      cases h1 : Edmonds.edmondsOracle k n G (retainedVertices X) with
      | false =>
        cases h2 : Edmonds.edmondsOracle k n Gplus (retainedVertices X) with
        | false => rw [h1, h2] at hdiff; cases hdiff
        | true => rfl
      | true => exact absurd ((edmondsOracle_feasible_iff G X).mp h1) hbad
    refine ⟨t, G,
      (fun x y => witValid x y || (decide (x = a) && decide (y = bIdx))),
      (fun x y => if x = a ∧ y = bIdx then X else witMasks x y),
      ht_le, ht_pos, hc, hlen, hend, le_rfl, fun _ => Iff.rfl, ?_,
      Or.inr ⟨by simp, by simpa using hbad, by simpa [Gplus] using hgood⟩⟩
    intro x y hne; rcases hne with hx | hy
    · simp [hx]
    · simp [hy]
  · have heq : Equivalent G.toGraph Gplus.toGraph := by
      intro X; constructor
      · exact feasible_mono hle
      · intro hGp
        have hcapP := stateCap_addEdge (Edmonds.edmondsOracle k) (Edmonds.edmondsOracleFamily_correct k)
          G yRef r ⟨∅, hnorm⟩ hcap (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)
        let Z := X ∆ yRef
        have hZ_eq : Z ∆ yRef = X := symmDiff_symmDiff_cancel_right yRef X
        have hZb : Z.card ≤ b := le_min (by simpa using Finset.card_le_univ Z) (hcapP Z (by rwa [hZ_eq]))
        have hfalse := hall (encMask k (fun t => decide (t ∈ Z))) (hseq_cover Z hZb)
        dsimp only at hfalse
        rw [DeterministicPhaseCorrectness.maskToFinset_encMask Z, hZ_eq] at hfalse
        have heq_or := bne_eq_false_iff_eq.mp hfalse
        exact (edmondsOracle_feasible_iff G X).mp (heq_or.trans ((edmondsOracle_feasible_iff Gplus X).mpr hGp))
    refine ⟨t, Gplus, witValid, witMasks, ht_le, ht_pos, hc, hlen, hend, hle, heq, fun _ _ _ => ⟨rfl, rfl⟩, Or.inl ⟨?_, rfl⟩⟩
    rw [EdgeListGraph.toGraph_addEdge]; right
    have hne : finSumFinEquiv.symm a ≠ finSumFinEquiv.symm bIdx :=
      fun h => by have := congrArg Fin.val (finSumFinEquiv.symm.injective h); omega
    exact (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩

theorem phase2_exec {k n nMax eLen : ℕ} (transMode : Bool)
    (G : EdgeListGraph k n) (flipY yRef : Finset (Fin k)) (r : ℕ)
    (hn : n ≤ nMax)
    (hnorm : Feasible G.toGraph ∅)
    (hcap : StateCap G yRef r) :
    let b := min k (r + 2)
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
      (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
    let v := k + n
    let wv0 : Fin v → Fin v → Bool := fun _ _ => false
    let wm0 : Fin v → Fin v → Finset (Fin k) := fun _ _ => ∅
    let st0 := mkInternalState [true, true] fixed
      (packPair (encNat n) (encEdgeListAdj G))
      (packPair (encNat 0) (packPair (encAdj v wv0) (packPair (encWitMasks k v wm0) (List.replicate k false)))) []
    let B := detStateBound k nMax eLen
    ∃ (t : ℕ) (G' : EdgeListGraph k n)
      (witValid : Fin v → Fin v → Bool)
      (witMasks : Fin v → Fin v → Finset (Fin k)),
      t ≤ v * v * choosePrefix k b + 1 ∧
      (∀ i < t, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st0) = true :: y) ∧
      (∀ i ≤ t, (doWhileState (detConstructStep transMode) i st0).length ≤ B) ∧
      doWhileState (detConstructStep transMode) t st0 =
        mkInternalState [true, true, true] fixed
          (packPair (encNat n) (encEdgeListAdj G'))
          (packPair (encNat (v * v)) (packPair (encAdj v witValid)
            (packPair (encWitMasks k v witMasks) (List.replicate k false)))) [] ∧
      G.toGraph ≤ G'.toGraph ∧
      Equivalent G.toGraph G'.toGraph ∧
      Feasible G'.toGraph ∅ ∧
      StateCap G' yRef r ∧
      (∀ a bIdx : Fin v, witValid a bIdx = true →
        ¬ Feasible G'.toGraph (witMasks a bIdx) ∧
        Feasible (G'.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)).toGraph (witMasks a bIdx)) ∧
      (∀ a bIdx : Fin v, a.val < bIdx.val →
        ¬ G'.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) → witValid a bIdx = true) := by
  classical
  dsimp only
  let b := min k (r + 2)
  have hb : b ≤ k := Nat.min_le_left _ _
  let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
    (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
  let v := k + n
  let B := detStateBound k nMax eLen
  -- Helper: state length bound for Phase 2 or Phase 3 state
  have hst_len : ∀ (ph : List Bool) (Gcur : EdgeListGraph k n) (idx : ℕ)
      (wv : Fin v → Fin v → Bool) (wm : Fin v → Fin v → Finset (Fin k)),
      ph.length ≤ 4 → idx ≤ v * v →
      (mkInternalState ph fixed (packPair (encNat n) (encEdgeListAdj Gcur))
        (packPair (encNat idx) (packPair (encAdj v wv) (packPair (encWitMasks k v wm) (List.replicate k false)))) []).length ≤ B :=
    fun ph Gcur idx wv wm hph hidx =>
      mkInternalState_length_le hph (detFixed_len_le hb _ _) (detGraph_len_le hn Gcur)
        (detSat_len_le hn hidx wv wm _ (by simp)) (by simp)
  -- Induction on `idx` from `0` to `v * v`
  have hloop : ∀ (idx : ℕ), idx ≤ v * v →
      ∃ (t : ℕ) (Gcur : EdgeListGraph k n)
        (wv : Fin v → Fin v → Bool) (wm : Fin v → Fin v → Finset (Fin k)),
        t ≤ idx * choosePrefix k b ∧
        (∀ i < t, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i
          (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
            (packPair (encNat 0) (packPair (encAdj v (fun _ _ => false))
              (packPair (encWitMasks k v (fun _ _ => ∅)) (List.replicate k false)))) [])) = true :: y) ∧
        (∀ i ≤ t, (doWhileState (detConstructStep transMode) i
          (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
            (packPair (encNat 0) (packPair (encAdj v (fun _ _ => false))
              (packPair (encWitMasks k v (fun _ _ => ∅)) (List.replicate k false)))) [])).length ≤ B) ∧
        doWhileState (detConstructStep transMode) t
          (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
            (packPair (encNat 0) (packPair (encAdj v (fun _ _ => false))
              (packPair (encWitMasks k v (fun _ _ => ∅)) (List.replicate k false)))) []) =
          mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj Gcur))
            (packPair (encNat idx) (packPair (encAdj v wv) (packPair (encWitMasks k v wm) (List.replicate k false)))) [] ∧
        G.toGraph ≤ Gcur.toGraph ∧
        Equivalent G.toGraph Gcur.toGraph ∧
        (∀ a bIdx : Fin v, wv a bIdx = true →
          ¬ Feasible Gcur.toGraph (wm a bIdx) ∧
          Feasible (Gcur.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)).toGraph (wm a bIdx)) ∧
        (∀ a bIdx : Fin v, a.val * v + bIdx.val < idx → a.val < bIdx.val →
          ¬ Gcur.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) → wv a bIdx = true) ∧
        (∀ a bIdx : Fin v, wv a bIdx = true → a.val * v + bIdx.val < idx) := by
    intro idx
    induction idx with
    | zero =>
      intro _
      refine ⟨0, G, (fun _ _ => false), (fun _ _ => ∅), by omega,
        fun i hi => by omega, fun i hi => ?_, rfl, le_rfl, fun _ => Iff.rfl,
        fun _ _ h => Bool.noConfusion h, fun _ _ h => by omega, fun _ _ h => Bool.noConfusion h⟩
      have hi0 : i = 0 := by omega
      subst hi0; rw [doWhileState_zero]
      exact hst_len [true, true] G 0 _ _ (by simp) (Nat.zero_le _)
    | succ idx ih =>
      intro hidx_le
      have hidx_lt : idx < v * v := by omega
      have hv_pos : 0 < v := by
        by_contra h0
        have hv0 : v = 0 := by omega
        rw [hv0] at hidx_lt; simp at hidx_lt
      obtain ⟨t1, G1, wv1, wm1, ht1_le, hc1, hlen1, hend1, hle1, heq1, hval1, hcov1, hdom1⟩ := ih (by omega)
      have hnorm1 : Feasible G1.toGraph ∅ := (heq1 ∅).mp hnorm
      have hcap1 : StateCap G1 yRef r := hcap.ofEquivalent heq1
      let a : Fin v := ⟨idx / v, Nat.div_lt_of_lt_mul hidx_lt⟩
      let bIdx : Fin v := ⟨idx % v, Nat.mod_lt idx hv_pos⟩
      have ha_eq : idx / v = a.val := rfl
      have hb_eq : idx % v = bIdx.val := rfl
      have hidx_decomp : a.val * v + bIdx.val = idx := by
        have := Nat.div_add_mod idx v
        have hcomm : v * (idx / v) = (idx / v) * v := Nat.mul_comm _ _
        dsimp only [a, bIdx]; omega
      -- Split on whether `a < bIdx ∧ ¬ G1.toGraph.Adj a bIdx`
      by_cases htest : a.val < bIdx.val ∧ ¬ G1.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx)
      · obtain ⟨t2, G2, wv2, wm2, ht2_le, ht2_pos, hc2, hlen2, hend2, hle2, heq2, hsame2, hdone2⟩ :=
          phase2_one_pair transMode G1 flipY yRef r hn hnorm1 hcap1 wv1 wm1 idx hidx_lt a bIdx ha_eq hb_eq htest.1 htest.2
        have hrun : DoWhileRun (detConstructStep transMode) B _ (t1 + t2) _ :=
          DoWhileRun.trans ⟨hc1, hlen1, hend1⟩ ⟨hc2, hlen2, hend2⟩
        refine ⟨t1 + t2, G2, wv2, wm2, ?_, hrun.1, hrun.2.1, hrun.2.2, hle1.trans hle2, fun X => (heq1 X).trans (heq2 X), ?_, ?_, ?_⟩
        · have : (idx + 1) * choosePrefix k b = idx * choosePrefix k b + choosePrefix k b := by ring
          have ht2' : t2 ≤ choosePrefix k b := ht2_le; omega
        · intro x y hxy
          by_cases he : x = a ∧ y = bIdx
          · rcases he with ⟨rfl, rfl⟩
            rcases hdone2 with ⟨_, hwv_eq⟩ | ⟨_, hbad, hgood⟩
            · exfalso
              rw [hwv_eq] at hxy
              have := hdom1 a bIdx hxy
              omega
            · exact ⟨hbad, hgood⟩
          · have hne : x ≠ a ∨ y ≠ bIdx := by tauto
            obtain ⟨hwv_eq, hwm_eq⟩ := hsame2 x y hne
            rw [hwv_eq] at hxy
            rw [hwm_eq]
            obtain ⟨hbad1, hgood1⟩ := hval1 x y hxy
            refine ⟨fun h => hbad1 ((heq2 _).mpr h), ?_⟩
            have hle_add : (G1.addEdge (finSumFinEquiv.symm x, finSumFinEquiv.symm y)).toGraph ≤
                (G2.addEdge (finSumFinEquiv.symm x, finSumFinEquiv.symm y)).toGraph := by
              intro u w huw
              rw [EdgeListGraph.toGraph_addEdge] at huw ⊢
              rcases huw with h1 | h2
              · exact Or.inl (hle2 h1)
              · exact Or.inr h2
            exact feasible_mono hle_add hgood1
        · intro x y hxy_lt hxy_ord hna2
          by_cases he : x = a ∧ y = bIdx
          · rcases he with ⟨rfl, rfl⟩
            rcases hdone2 with ⟨hadj, _⟩ | ⟨hwv, _, _⟩
            · exact absurd hadj hna2
            · exact hwv
          · have hne : x ≠ a ∨ y ≠ bIdx := by tauto
            have hlt_idx : x.val * v + y.val < idx := by
              have hne_val : x.val * v + y.val ≠ idx := by
                intro heq
                have hx_eq : x.val = idx / v := by
                  have := Nat.div_eq_of_lt_le (m := x.val * v + y.val) (n := v) (k := x.val) (by omega) (by
                    have : y.val < v := y.isLt; nlinarith)
                  rw [heq] at this; exact this.symm
                have hy_eq : y.val = idx % v := by
                  have h1 := Nat.div_add_mod idx v
                  rw [← hx_eq] at h1
                  have hcomm : v * x.val = x.val * v := Nat.mul_comm _ _
                  omega
                exact he ⟨Fin.ext (hx_eq.trans ha_eq), Fin.ext (hy_eq.trans hb_eq)⟩
              omega
            rw [(hsame2 x y hne).1]
            exact hcov1 x y hlt_idx hxy_ord (fun h => hna2 (hle2 h))
        · intro x y hxy
          by_cases he : x = a ∧ y = bIdx
          · rcases he with ⟨rfl, rfl⟩; omega
          · have hne : x ≠ a ∨ y ≠ bIdx := by tauto
            rw [(hsame2 x y hne).1] at hxy
            exact Nat.lt_succ_of_lt (hdom1 x y hxy)
      · -- Skip pair `(a, bIdx)` in 1 step!
        have hstep_skip : detConstructStep transMode
            (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G1))
              (packPair (encNat idx) (packPair (encAdj v wv1) (packPair (encWitMasks k v wm1) (List.replicate k false)))) []) =
            true :: mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G1))
              (packPair (encNat (idx + 1)) (packPair (encAdj v wv1) (packPair (encWitMasks k v wm1) (List.replicate k false)))) [] := by
          rw [detStep_phase2]
          unfold phase2SaturateStep; dsimp only
          simp only [fixed, unpackFst_packPair, unpackSnd_packPair, encNat_add, DeterministicPhaseCorrectness.encNat_length]
          have hlt_v2 : unaryLt (encNat idx) (List.replicate (v * v) true) = [true] := by
            rw [unaryLt_eq, DeterministicPhaseCorrectness.encNat_length, List.length_replicate, if_pos hidx_lt]
          erw [hlt_v2]; dsimp only [iteBits]
          have ha_div : unaryDiv (encNat idx) (encNat v) = encNat a.val := by
            rw [unaryDiv_encNat_eq hv_pos, ha_eq]
          have hb_sub : unarySub (encNat idx) (List.replicate (a.val * v) true) = encNat bIdx.val := by
            rw [show List.replicate (a.val * v) true = encNat (a.val * v) from rfl, unarySub_encNat]
            congr 1; omega
          erw [ha_div]; rw [DeterministicPhaseCorrectness.encNat_length]; erw [hb_sub]
          rw [buildRow_false_eq_replicate k, unaryLt_encNat, encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ a bIdx]
          have hcond : boolAnd (if a.val < bIdx.val then [true] else [])
              (boolNot (if G1.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) = true then [true] else [])) = [] := by
            by_cases hlt : a.val < bIdx.val
            · have hadj : G1.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) := by
                by_contra hna; exact htest ⟨hlt, hna⟩
              have hadj_b : G1.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) = true :=
                (EdgeListGraph.adjacent_eq_true G1 _ _).mpr hadj
              simp [hlt, hadj_b, boolAnd, boolNot]
            · simp [hlt, boolAnd]
          rw [hcond]; rfl
        have hcp1 : 1 ≤ choosePrefix k b := choosePrefix_ge_one k b
        have hrun : DoWhileRun (detConstructStep transMode) B _ (t1 + 1) _ :=
          DoWhileRun.trans ⟨hc1, hlen1, hend1⟩ (DoWhileRun.step (by rw [← hend1]; exact hlen1 t1 le_rfl)
            (hst_len [true, true] G1 (idx + 1) wv1 wm1 (by simp) hidx_le) hstep_skip)
        refine ⟨t1 + 1, G1, wv1, wm1, ?_, hrun.1, hrun.2.1, hrun.2.2, hle1, heq1, hval1, ?_, fun x y hxy => Nat.lt_succ_of_lt (hdom1 x y hxy)⟩
        · have : (idx + 1) * choosePrefix k b = idx * choosePrefix k b + choosePrefix k b := by ring
          omega
        · intro x y hxy_lt hxy_ord hna1
          by_cases he : x = a ∧ y = bIdx
          · rcases he with ⟨rfl, rfl⟩
            exact absurd ⟨hxy_ord, hna1⟩ htest
          · have hlt_idx : x.val * v + y.val < idx := by
              have hne_val : x.val * v + y.val ≠ idx := by
                intro heq
                have hx_eq : x.val = idx / v := by
                  have := Nat.div_eq_of_lt_le (m := x.val * v + y.val) (n := v) (k := x.val) (by omega) (by
                    have : y.val < v := y.isLt; nlinarith)
                  rw [heq] at this; exact this.symm
                have hy_eq : y.val = idx % v := by
                  have h1 := Nat.div_add_mod idx v
                  rw [← hx_eq] at h1
                  have hcomm : v * x.val = x.val * v := Nat.mul_comm _ _
                  omega
                exact he ⟨Fin.ext (hx_eq.trans ha_eq), Fin.ext (hy_eq.trans hb_eq)⟩
              omega
            exact hcov1 x y hlt_idx hxy_ord hna1
  -- Apply `hloop (v * v)` and take 1 step from Phase 2 (`idx = v * v`) to Phase 3
  obtain ⟨tL, Gfin, wvL, wmL, htL_le, hcL, hlenL, hendL, hleL, heqL, hvalL, hcovL, _⟩ := hloop (v * v) le_rfl
  have hstep_to3 : detConstructStep transMode
      (mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj Gfin))
        (packPair (encNat (v * v)) (packPair (encAdj v wvL) (packPair (encWitMasks k v wmL) (List.replicate k false)))) []) =
      true :: mkInternalState [true, true, true] fixed (packPair (encNat n) (encEdgeListAdj Gfin))
        (packPair (encNat (v * v)) (packPair (encAdj v wvL) (packPair (encWitMasks k v wmL) (List.replicate k false)))) [] := by
    rw [detStep_phase2]
    unfold phase2SaturateStep; dsimp only
    simp only [fixed, unpackFst_packPair, unpackSnd_packPair, encNat_add, DeterministicPhaseCorrectness.encNat_length]
    have hlt : unaryLt (encNat (v * v)) (List.replicate (v * v) true) = [] := by
      rw [unaryLt_eq, DeterministicPhaseCorrectness.encNat_length, List.length_replicate]; simp
    erw [hlt]; rfl
  refine ⟨tL + 1, Gfin, wvL, wmL, Nat.add_le_add_right htL_le 1, ?_, ?_, ?_, hleL, heqL, (heqL ∅).mp hnorm, hcap.ofEquivalent heqL, hvalL, ?_⟩
  · intro i hi
    by_cases hlt : i < tL
    · exact hcL i hlt
    · have hi_eq : i = tL := by omega
      subst hi_eq; rw [hendL]; exact ⟨_, hstep_to3⟩
  · intro i hi
    by_cases hle : i ≤ tL
    · exact hlenL i hle
    · have hi_eq : i = tL + 1 := by omega
      subst hi_eq
      rw [doWhileState_add _ tL 1 _ hcL, hendL, doWhileState_succ_cont _ _ _ hstep_to3, doWhileState_zero]
      exact hst_len [true, true, true] Gfin (v * v) wvL wmL (by simp) le_rfl
  · rw [doWhileState_add _ tL 1 _ hcL, hendL, doWhileState_succ_cont _ _ _ hstep_to3, doWhileState_zero]
  · intro a bIdx hab hna
    apply hcovL a bIdx _ hab hna
    have h1 : a.val + 1 ≤ v := a.isLt
    have h2 : bIdx.val < v := bIdx.isLt
    nlinarith

open Classical in
theorem phase4_compare_cand {k n m nMax eLen : ℕ} (transMode : Bool)
    (G C : EdgeListGraph k n) (H : EdgeListGraph k m)
    (flipY yRef xWit : Finset (Fin k)) (r candIdx : ℕ)
    (hn : n ≤ nMax) (hm : m ≤ n) (hcand : candIdx < k + n)
    (hcap : StateCap G yRef r)
    (hsub : ∀ X : Finset (Fin k), Feasible H.toGraph X → Feasible G.toGraph X) :
    let b := min k (r + 2)
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
      (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
    let graph := packPair (encNat n) (encEdgeListAdj G)
    let hGraph := packPair (encNat m) (encEdgeListAdj H)
    let sat0 := packPair [] (packPair [] (packPair [] (List.replicate k false)))
    let candAct := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
      (packPair (encNat candIdx) (packPair [true] hGraph)))
    let candNext := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
      (packPair (encNat (candIdx + 1)) (packPair [] (packPair [] []))))
    let st0 := mkInternalState [true, true, true, true] fixed graph sat0 candAct
    let B := detStateBound k nMax eLen
    ∃ t : ℕ, t ≤ choosePrefix k b ∧ 1 ≤ t ∧
      (∀ i < t, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st0) = true :: y) ∧
      (∀ i ≤ t, (doWhileState (detConstructStep transMode) i st0).length ≤ B) ∧
      (if Equivalent G.toGraph H.toGraph then
         doWhileState (detConstructStep transMode) t st0 = mkInternalState [true] fixed hGraph [] []
       else
         doWhileState (detConstructStep transMode) t st0 =
           mkInternalState [true, true, true, true] fixed graph sat0 candNext) := by
  classical
  dsimp only
  let b := min k (r + 2)
  have hb : b ≤ k := Nat.min_le_left _ _
  let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
    (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
  let graph := packPair (encNat n) (encEdgeListAdj G)
  let hGraph := packPair (encNat m) (encEdgeListAdj H)
  let sat0 := packPair [] (packPair [] (packPair [] (List.replicate k false)))
  let candAct := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
    (packPair (encNat candIdx) (packPair [true] hGraph)))
  let candNext := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
    (packPair (encNat (candIdx + 1)) (packPair [] (packPair [] []))))
  let B := detStateBound k nMax eLen
  -- Uniform length bounds
  have hlen_ph1 : (mkInternalState [true] fixed hGraph [] []).length ≤ B :=
    mkInternalState_length_le (by simp) (detFixed_len_le (Nat.min_le_left _ _) _ _) (detGraph_len_le (by omega) H) (by simp) (by simp)
  have hlen_ph4 : ∀ (mask : List Bool) (cand : List Bool), mask.length = k →
      cand.length ≤ 16 * (k + nMax + eLen + 1) ^ 2 + 40 →
      (mkInternalState [true, true, true, true] fixed graph
        (packPair [] (packPair [] (packPair [] mask))) cand).length ≤ B :=
    fun mask cand hmlen hclen =>
      mkInternalState_length_le (by simp) (detFixed_len_le (Nat.min_le_left _ _) _ _)
        (detGraph_len_le hn G) (detSatEmpty_len_le mask hmlen.le) hclen
  have hcandAct_len : candAct.length ≤ 16 * (k + nMax + eLen + 1) ^ 2 + 40 :=
    detCand_len_le hn (by omega : m ≤ nMax) (by omega) C xWit [true] (by simp) hGraph (detGraph_len_le (by omega) H)
  have hcandNext_len : candNext.length ≤ 16 * (k + nMax + eLen + 1) ^ 2 + 40 :=
    detCand_len_le hn hn (by omega) C xWit [] (by simp) (packPair [] []) (by simp [packPair_length])
  -- Single-step evaluation of `phase4SearchStep` with `candAct` and `mask`
  have hstep_mask : ∀ (mask : List Bool), mask.length = k →
      let Z := maskToFinset k mask
      let X := Z ∆ yRef
      detConstructStep transMode
        (mkInternalState [true, true, true, true] fixed graph
          (packPair [] (packPair [] (packPair [] mask))) candAct) =
      if (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k m H (retainedVertices (n := m) X)) then
        true :: mkInternalState [true, true, true, true] fixed graph sat0 candNext
      else
        match nextBoundedMaskOpt k b mask with
        | some nxt =>
          true :: mkInternalState [true, true, true, true] fixed graph
            (packPair [] (packPair [] (packPair [] nxt))) candAct
        | none =>
          true :: mkInternalState [true] fixed hGraph [] [] := by
    intro mask hmlen Z X
    rw [detStep_phase4]
    unfold phase4SearchStep; dsimp only
    simp only [fixed, graph, hGraph, candAct, unpackFst_packPair, unpackSnd_packPair, encNat_add,
      buildRow_false_eq_replicate]
    dsimp only [iteBits]
    have hmask_enc : mask = encMask k (fun t => decide (t ∈ Z)) := (encMask_maskToFinset hmlen).symm
    have hxor : xorMaskBits (encNat k) mask (encMask k (fun t => decide (t ∈ yRef))) =
        encMask k (fun t => decide (t ∈ X)) := by
      conv_lhs => rw [hmask_enc]
      exact xorMaskBits_spec Z yRef
    rw [hxor, retainedMaskBits_spec X, retainedMaskBits_spec X,
      edmondsActiveMatchingBits_spec G (retainedVertices X),
      edmondsActiveMatchingBits_spec H (retainedVertices X)]
    have hbxor : boolXorBits (if Edmonds.edmondsOracle k n G (retainedVertices X) = true then [true] else [])
        (if Edmonds.edmondsOracle k m H (retainedVertices (n := m) X) = true then [true] else []) =
        if (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k m H (retainedVertices (n := m) X)) then [true] else [] := by
      cases Edmonds.edmondsOracle k n G (retainedVertices X) <;>
      cases Edmonds.edmondsOracle k m H (retainedVertices (n := m) X) <;> rfl
    rw [hbxor]
    cases hd : (Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k m H (retainedVertices (n := m) X))
    · simp only [Bool.false_eq_true, ↓reduceIte, iteBits]
      unfold nextBoundedMaskOpt
      cases huf : unpackFst (nextBoundedSubsetBits (encNat k) (encNat b) mask) with
      | nil => simp [huf, iteBits]; rfl
      | cons b0 bs0 =>
        cases b0
        · simp [huf, iteBits]; rfl
        · simp [huf, iteBits]; rfl
    · simp only [↓reduceIte, iteBits]; rfl
  obtain ⟨_, hseq_cover, _, _⟩ := boundedSubsetEnum_complete k b
  obtain ⟨t, ht_le, ht_pos, hc, hlen, hspec⟩ :=
    boundedMaskWalk_exec (detConstructStep transMode) k b B
      (fun msk => mkInternalState [true, true, true, true] fixed graph
        (packPair [] (packPair [] (packPair [] msk))) candAct)
      (fun msk =>
        let X := maskToFinset k msk ∆ yRef
        Edmonds.edmondsOracle k n G (retainedVertices X) != Edmonds.edmondsOracle k m H (retainedVertices (n := m) X))
      (fun _ => mkInternalState [true, true, true, true] fixed graph sat0 candNext)
      (mkInternalState [true] fixed hGraph [] [])
      (fun msk hm => by simpa only using hstep_mask msk hm)
      (fun msk hm => hlen_ph4 msk candAct hm hcandAct_len)
      (fun _ _ _ => hlen_ph4 (List.replicate k false) candNext List.length_replicate hcandNext_len)
      hlen_ph1
  refine ⟨t, ht_le, ht_pos, hc, hlen, ?_⟩
  rcases hspec with ⟨m0, _, hdiff, hend⟩ | ⟨hend, hall⟩
  · have hneq : ¬ Equivalent G.toGraph H.toGraph := by
      intro heq
      let X := maskToFinset k m0 ∆ yRef
      have h1 : Edmonds.edmondsOracle k n G (retainedVertices X) = Edmonds.edmondsOracle k m H (retainedVertices (n := m) X) := by
        apply Bool.eq_iff_iff.mpr
        rw [edmondsOracle_feasible_iff G X, edmondsOracle_feasible_iff H X]; exact heq X
      dsimp only at hdiff; rw [h1] at hdiff
      cases h : Edmonds.edmondsOracle k m H (retainedVertices (n := m) X) <;> rw [h] at hdiff <;> cases hdiff
    rw [ite_eq_right (fun h => absurd h hneq)]; exact hend
  · have heq : Equivalent G.toGraph H.toGraph := by
      intro X; constructor
      · intro hG
        let Z := X ∆ yRef
        have hZ_eq : Z ∆ yRef = X := symmDiff_symmDiff_cancel_right yRef X
        have hZb : Z.card ≤ b := le_min (by simpa using Finset.card_le_univ Z) (by have := hcap Z (by rwa [hZ_eq]); omega)
        have hfalse := hall (encMask k (fun t => decide (t ∈ Z))) (hseq_cover Z hZb)
        dsimp only at hfalse
        rw [DeterministicPhaseCorrectness.maskToFinset_encMask Z, hZ_eq] at hfalse
        have heq_or := bne_eq_false_iff_eq.mp hfalse
        exact (edmondsOracle_feasible_iff H X).mp (heq_or.symm.trans ((edmondsOracle_feasible_iff G X).mpr hG))
      · exact hsub X
    simp only [heq, ↓reduceIte]; exact hend

/-! ## 2. Phase 3 + Phase 4 Full Reduction (`phase3_and_4_exec`) -/

theorem phase3_and_4_exec {k n nMax eLen : ℕ} (transMode : Bool)
    (G : EdgeListGraph k n) (flipY yRef : Finset (Fin k)) (r : ℕ)
    (hn : n ≤ nMax)
    (hlarge : internalBound k < n)
    (hnorm : Feasible G.toGraph ∅)
    (hcap : StateCap G yRef r)
    (witValid : Fin (k + n) → Fin (k + n) → Bool)
    (witMasks : Fin (k + n) → Fin (k + n) → Finset (Fin k))
    (hvalid : ∀ a bIdx : Fin (k + n), witValid a bIdx = true →
      ¬ Feasible G.toGraph (witMasks a bIdx) ∧
      Feasible (G.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm bIdx)).toGraph (witMasks a bIdx))
    (hcover : ∀ a bIdx : Fin (k + n), a.val < bIdx.val →
      ¬ G.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm bIdx) → witValid a bIdx = true) :
    let b := min k (r + 2)
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
      (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
    let v := k + n
    let st3 := mkInternalState [true, true, true] fixed
      (packPair (encNat n) (encEdgeListAdj G))
      (packPair (encNat (v * v)) (packPair (encAdj v witValid)
        (packPair (encWitMasks k v witMasks) (List.replicate k false)))) []
    let B := detStateBound k nMax eLen
    ∃ (t : ℕ) (H : GraphWithSize k),
      t ≤ 1 + v * (choosePrefix k b + 1) ∧
      (∀ i < t, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st3) = true :: y) ∧
      (∀ i ≤ t, (doWhileState (detConstructStep transMode) i st3).length ≤ B) ∧
      doWhileState (detConstructStep transMode) t st3 =
        mkInternalState [true] fixed (packPair (encNat H.1) (encEdgeListAdj H.2)) [] [] ∧
      H.1 + 2 ≤ n ∧
      Equivalent G.toGraph H.2.toGraph ∧
      Feasible H.2.toGraph ∅ ∧
      StateCap H.2 yRef r := by
  classical
  dsimp only
  let b := min k (r + 2)
  have hb : b ≤ k := Nat.min_le_left _ _
  let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
    (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
  let v := k + n
  let st3 := mkInternalState [true, true, true] fixed
    (packPair (encNat n) (encEdgeListAdj G))
    (packPair (encNat (v * v)) (packPair (encAdj v witValid)
      (packPair (encWitMasks k v witMasks) (List.replicate k false)))) []
  let B := detStateBound k nMax eLen
  have hst3_len : st3.length ≤ B :=
    mkInternalState_length_le (by simp) (detFixed_len_le (Nat.min_le_left _ _) _ _)
      (detGraph_len_le hn G) (detSat_len_le hn le_rfl witValid witMasks _ (by simp)) (by simp)
  -- Dispatch on `scanAndSearchRepairsBits_spec`
  rcases scanAndSearchRepairsBits_spec G hnorm hlarge witValid witMasks hvalid hcover with
    ⟨i, j, hij_ne, hij_adj, hij_safe, hscan_eq⟩ | ⟨xWit, p, e, hedge, hxWit_bad, hxWit_rep, hscan_eq⟩
  · -- Case 1 deletes the safe internal pair `(i, j)`.
    let H := deleteInternalPair G i j
    have hstep : detConstructStep transMode st3 =
        true :: mkInternalState [true] fixed (packPair (encNat (pairKeep i j).card) (encEdgeListAdj H)) [] [] := by
      rw [detStep_phase3]
      unfold phase3ScanStep; dsimp only
      simp only [fixed, unpackFst_packPair, unpackSnd_packPair]
      rw [hscan_eq, unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
      rw [unpackFst_packPair, unpackSnd_packPair]
      exact congrArg (fun g => true :: mkInternalState [true] fixed g [] []) (deleteInternalPairAdjBits_spec G i j hij_ne)
    have hcard_le : (pairKeep i j).card + 2 ≤ n := (pairKeep_card i j hij_ne).le
    have heq : Equivalent G.toGraph H.toGraph := feasible_deleteInternalPair G i j hij_adj hij_safe
    refine ⟨1, ⟨(pairKeep i j).card, H⟩, by omega, ?_, ?_, ?_, hcard_le, heq, (heq ∅).mp hnorm, hcap.ofEquivalent heq⟩
    · intro idx hi
      have hi0 : idx = 0 := by omega
      subst hi0; rw [doWhileState_zero]; exact ⟨_, hstep⟩
    · intro idx hi
      cases idx with
      | zero => exact hst3_len
      | succ idx =>
        have hi0 : idx = 0 := by omega
        subst hi0; rw [doWhileState_succ_cont _ _ _ hstep, doWhileState_zero]
        exact mkInternalState_length_le (by simp) (detFixed_len_le (Nat.min_le_left _ _) _ _)
          (detGraph_len_le (by omega) H) (by simp) (by simp)
    · rw [doWhileState_succ_cont _ _ _ hstep, doWhileState_zero]
  · -- Case 2: Complete `xWit` and search root candidates `candIdx = 0 .. rStar`
    have hnomatchG : ¬ MatchingOn G.toGraph ((retainedVertices (n := n) xWit : Finset (Vertex k n)) : Set (Vertex k n)) := by
      rw [coe_retainedVertices]; exact fun h => hxWit_bad ((feasible_iff_matchingOn _ _).mpr h)
    obtain ⟨C, hC_eq, hCle, hCnomatch, hCmax⟩ := completeStateBits_spec G xWit hnomatchG
    obtain ⟨rStar, hrStar_in, hrStar_sub, hrStar_odd, hrStar_ne1, hrStar_sz, hrStar_eq⟩ :=
      exists_safe_block_of_maximal G C e hedge xWit hxWit_bad hxWit_rep hCle hCnomatch hCmax
    let graph := packPair (encNat n) (encEdgeListAdj G)
    let sat0 := packPair [] (packPair [] (packPair [] (List.replicate k false)))
    let mkCand (ci : ℕ) := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
      (packPair (encNat ci) (packPair [] (packPair [] []))))
    -- Step from Phase 3 into Phase 4 (`candIdx = 0`, `candActive = []`)
    have hstep34 : detConstructStep transMode st3 =
        true :: mkInternalState [true, true, true, true] fixed graph sat0 (mkCand 0) := by
      rw [detStep_phase3]
      unfold phase3ScanStep; dsimp only
      simp only [fixed, unpackFst_packPair, unpackSnd_packPair]
      rw [hscan_eq, unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
      rw [hC_eq, buildRow_false_eq_replicate k]; rfl
    have hlen_mkCand : ∀ ci ≤ v,
        (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci)).length ≤ B :=
      fun ci hci => mkInternalState_length_le (by simp) (detFixed_len_le (Nat.min_le_left _ _) _ _)
        (detGraph_len_le hn G) (detSatEmpty_len_le _ (by simp))
        (detCand_len_le hn hn (by omega) C xWit [] (by simp) (packPair [] []) (by simp [packPair_length]))
    -- Downward induction on `rem = rStar.val + 1 - ci` starting from `ci ≤ rStar.val`
    have hsearch : ∀ (rem ci : ℕ), ci + rem = rStar.val + 1 → 1 ≤ rem →
        ∃ (t4 : ℕ) (H : GraphWithSize k),
          t4 ≤ rem * (choosePrefix k b + 1) ∧
          (∀ i < t4, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i
            (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci))) = true :: y) ∧
          (∀ i ≤ t4, (doWhileState (detConstructStep transMode) i
            (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci))).length ≤ B) ∧
          doWhileState (detConstructStep transMode) t4
            (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci)) =
            mkInternalState [true] fixed (packPair (encNat H.1) (encEdgeListAdj H.2)) [] [] ∧
          H.1 + 2 ≤ n ∧ Equivalent G.toGraph H.2.toGraph := by
      intro rem
      induction rem with
      | zero => intro _ _ h1; omega
      | succ rem ih =>
        intro ci hsum _
        have hci_le : ci ≤ rStar.val := by omega
        have hci_lt : ci < k + n := lt_of_le_of_lt hci_le rStar.isLt
        let rFin : Fin (k + n) := ⟨ci, hci_lt⟩
        let S := retainedVertices (n := n) xWit
        let Bu := universalOn C S
        let D := blockAround C S Bu (finSumFinEquiv.symm rFin)
        have hrc := rootCandidateAtBits_spec C xWit rFin
        dsimp only at hrc
        -- Evaluate 1 inactive Phase 4 step at `ci`
        by_cases hval : finSumFinEquiv.symm rFin ∈ D ∧ (D : Set (Vertex k n)) ⊆ retained ∅ ∧ Odd D.card ∧ D.card ≠ 1
        · -- Materialize a valid candidate and compare its state family.
          let Hcand := materializeRoot (Edmonds.edmondsOracle k n) G D (finSumFinEquiv.symm rFin)
          have hsz : (rootKeep D (finSumFinEquiv.symm rFin)).card + 2 ≤ n :=
            rootKeep_card_add_two_le D (finSumFinEquiv.symm rFin) hval.1 hval.2.1 hval.2.2.1 hval.2.2.2
          have hsub : ∀ X : Finset (Fin k), Feasible Hcand.toGraph X → Feasible G.toGraph X :=
            fun X => feasible_of_materializeRoot (Edmonds.edmondsOracle k n) (Edmonds.edmondsOracleFamily_correct k n)
              G D (finSumFinEquiv.symm rFin) hval.1 hval.2.1 X
          let hGraph := packPair (encNat (rootKeep D (finSumFinEquiv.symm rFin)).card) (encEdgeListAdj Hcand)
          let candAct := packPair (encEdgeListAdj C) (packPair (encMask k (fun t => decide (t ∈ xWit)))
            (packPair (encNat ci) (packPair [true] hGraph)))
          have hstep_mat : detConstructStep transMode
              (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci)) =
              true :: mkInternalState [true, true, true, true] fixed graph sat0 candAct := by
            rw [detStep_phase4]
            unfold phase4SearchStep; dsimp only
            simp only [fixed, graph, sat0, mkCand, unpackFst_packPair, unpackSnd_packPair,
              buildRow_false_eq_replicate]
            dsimp only [iteBits]
            rw [hrc, if_pos hval, unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
            rw [materializeRootBits_spec G D rFin hval.2.1]; rfl
          obtain ⟨tc, htc_le, htc_pos, hcc, hlenc, hendc⟩ :=
            phase4_compare_cand transMode G C Hcand flipY yRef xWit r ci hn (by omega) hci_lt hcap hsub
          by_cases heqH : Equivalent G.toGraph Hcand.toGraph
          · -- The candidate is accepted.
            rw [if_pos heqH] at hendc
            have hrun := (DoWhileRun.step (hlen_mkCand ci (le_of_lt hci_lt)) (hlenc 0 (Nat.zero_le _)) hstep_mat).trans ⟨hcc, hlenc, hendc⟩
            refine ⟨1 + tc, ⟨_, Hcand⟩, ?_, hrun.1, hrun.2.1, hrun.2.2, hsz, heqH⟩
            have : (rem + 1) * (choosePrefix k b + 1) = rem * (choosePrefix k b + 1) + (choosePrefix k b + 1) := by ring
            have htc' : tc ≤ choosePrefix k b := htc_le; omega
          · -- A rejected candidate leaves at least one root index to inspect.
            have hrem_pos : 1 ≤ rem := by
              by_contra h0
              have hrem0 : rem = 0 := by omega
              have hci_eq : ci = rStar.val := by omega
              have hr_eq : rFin = rStar := Fin.ext hci_eq
              subst hr_eq
              exact heqH hrStar_eq
            rw [if_neg heqH] at hendc
            obtain ⟨tRest, Hres, htR_le, hcR, hlenR, hendR, hszR, heqR⟩ :=
              ih (ci + 1) (by omega) hrem_pos
            have hrun := ((DoWhileRun.step (hlen_mkCand ci (le_of_lt hci_lt)) (hlenc 0 (Nat.zero_le _)) hstep_mat)
              |>.trans ⟨hcc, hlenc, hendc⟩).trans ⟨hcR, hlenR, hendR⟩
            refine ⟨(1 + tc) + tRest, Hres, ?_, hrun.1, hrun.2.1, hrun.2.2, hszR, heqR⟩
            have : (rem + 1) * (choosePrefix k b + 1) = rem * (choosePrefix k b + 1) + (choosePrefix k b + 1) := by ring
            have htc' : tc ≤ choosePrefix k b := htc_le; omega
        · -- An invalid candidate advances the root index by one step.
          have hrem_pos : 1 ≤ rem := by
            by_contra h0
            have hrem0 : rem = 0 := by omega
            have hci_eq : ci = rStar.val := by omega
            have hr_eq : rFin = rStar := Fin.ext hci_eq
            subst hr_eq
            exact hval ⟨hrStar_in, hrStar_sub, hrStar_odd, hrStar_ne1⟩
          have hstep_skip : detConstructStep transMode
              (mkInternalState [true, true, true, true] fixed graph sat0 (mkCand ci)) =
              true :: mkInternalState [true, true, true, true] fixed graph sat0 (mkCand (ci + 1)) := by
            rw [detStep_phase4]
            unfold phase4SearchStep; dsimp only
            simp only [fixed, graph, sat0, mkCand, unpackFst_packPair, unpackSnd_packPair,
              buildRow_false_eq_replicate]
            dsimp only [iteBits]
            rw [hrc, if_neg hval, unpackFst_packPair]; rfl
          obtain ⟨tRest, Hres, htR_le, hcR, hlenR, hendR, hszR, heqR⟩ :=
            ih (ci + 1) (by omega) hrem_pos
          have hrun := (DoWhileRun.step (hlen_mkCand ci (le_of_lt hci_lt)) (hlenR 0 (Nat.zero_le _)) hstep_skip).trans ⟨hcR, hlenR, hendR⟩
          refine ⟨1 + tRest, Hres, ?_, hrun.1, hrun.2.1, hrun.2.2, hszR, heqR⟩
          have : (rem + 1) * (choosePrefix k b + 1) = rem * (choosePrefix k b + 1) + (choosePrefix k b + 1) := by ring
          omega
    obtain ⟨t4, H, ht4_le, hc4, hlen4, hend4, hsz, heq⟩ :=
      hsearch (rStar.val + 1) 0 (by omega) (Nat.succ_pos _)
    have hrStar_le : rStar.val + 1 ≤ v := rStar.isLt
    have ht4_bound : t4 ≤ v * (choosePrefix k b + 1) :=
      ht4_le.trans (Nat.mul_le_mul_right _ hrStar_le)
    have hrun := (DoWhileRun.step hst3_len (hlen4 0 (Nat.zero_le _)) hstep34).trans ⟨hc4, hlen4, hend4⟩
    exact ⟨1 + t4, H, Nat.add_le_add_left ht4_bound 1, hrun.1, hrun.2.1, hrun.2.2, hsz, heq, (heq ∅).mp hnorm, hcap.ofEquivalent heq⟩

end DetConstructPhases
end MMN.RandomizedQuartic
