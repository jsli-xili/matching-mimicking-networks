/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DetConstructPhases

/-!
# Correctness and complexity of deterministic construction

The reduction loop preserves equivalence, attains the vertex bound and has polynomial state size.
-/

namespace MMN.RandomizedQuartic
namespace DetConstructCorrect

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases DetConstructMachine
open DeterministicPhaseCorrectness DeterministicSearchCorrectness DeterministicReductionCorrectness
open DetConstructPhases
open BitStackTM MMN.Edmonds RandomizedInitialization RandomizedRestoration
open scoped symmDiff

/-! ## 1. Elementary Bounds (`choosePrefix`, `encodeBinaryGraph`, `vertexBound`) -/

theorem choosePrefix_mono_right (k : ℕ) {a b : ℕ} (h : a ≤ b) :
    choosePrefix k a ≤ choosePrefix k b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp [choosePrefix]; omega

theorem choosePrefix_le_two_pow (k b : ℕ) : choosePrefix k b ≤ 2 ^ k := by
  have hcard := card_subsets_le k b
  rw [← hcard]
  calc (Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ b)).card
      ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_filter_le _ _
    _ = 2 ^ k := by simp

theorem encodeBinaryNat_length_le (m : ℕ) : (encodeBinaryNat m).length ≤ 2 * m + 3 := by
  unfold encodeBinaryNat
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have hlen : (Computability.encodeNat m).length ≤ m + 1 := by
    have hpos : ∀ p : PosNum, 1 ≤ (p : ℕ) ∧ (Computability.encodePosNum p).length ≤ (p : ℕ) := by
      intro p; induction p with
      | one => simp [Computability.encodePosNum]
      | bit0 p ih =>
        simp only [Computability.encodePosNum, List.length_cons]
        have h2 : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by simp [PosNum.cast_bit0]; ring
        omega
      | bit1 p ih =>
        simp only [Computability.encodePosNum, List.length_cons]
        have h2 : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by simp [PosNum.cast_bit1]; ring
        omega
    cases hm : (m : Num) with
    | zero =>
      have hm0 : m = 0 := by
        have := congrArg (fun x : Num => (x : ℕ)) hm; simpa using this
      subst hm0; simp [Computability.encodeNat, Computability.encodeNum]
    | pos p =>
      have hmp : (p : ℕ) = m := by
        have := congrArg (fun x : Num => (x : ℕ)) hm; simpa using this.symm
      have heq : Computability.encodeNat m = Computability.encodePosNum p := by
        unfold Computability.encodeNat; rw [hm]; rfl
      rw [heq]; have := (hpos p).2; omega
  omega

theorem encodeBinaryGraph_length_le {k n : ℕ} (G : EdgeListGraph k n) :
    (encodeBinaryGraph G).length ≤ 16 * (k + n + G.edges.length + 1) ^ 2 := by
  unfold encodeBinaryGraph
  simp only [List.length_append]
  have hk := encodeBinaryNat_length_le k
  have hn := encodeBinaryNat_length_le n
  have hm := encodeBinaryNat_length_le G.edges.length
  have he : (G.edges.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length ≤
      G.edges.length * (4 * (k + n) + 6) := by
    have hgen : ∀ (es : List (EdgeListGraph.Edge k n)),
        (es.flatMap (fun e => encodeBinaryVertex e.1 ++ encodeBinaryVertex e.2)).length ≤
        es.length * (4 * (k + n) + 6) := by
      intro es; induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 : (encodeBinaryVertex e.1).length ≤ 2 * (finSumFinEquiv e.1).val + 3 :=
          encodeBinaryNat_length_le (finSumFinEquiv e.1).val
        have h2 : (encodeBinaryVertex e.2).length ≤ 2 * (finSumFinEquiv e.2).val + 3 :=
          encodeBinaryNat_length_le (finSumFinEquiv e.2).val
        have hlt1 : (finSumFinEquiv e.1).val < k + n := (finSumFinEquiv e.1).isLt
        have hlt2 : (finSumFinEquiv e.2).val < k + n := (finSumFinEquiv e.2).isLt
        have hpair : (encodeBinaryVertex e.1).length + (encodeBinaryVertex e.2).length ≤ 4 * (k + n) + 6 := by omega
        linarith
    exact hgen G.edges
  set N := k + n + G.edges.length + 1
  have h1 : G.edges.length * (4 * (k + n) + 6) ≤ N * (6 * N) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : N * (6 * N) = 6 * N ^ 2 := by ring
  have h3 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
  have h4 : 1 ≤ N ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
  omega

theorem size_le_vertexBound_of_internalBound {k n : ℕ} (Y : Finset (Fin k))
    (hn : n ≤ internalBound k) :
    k + (n + (Y.sort (· ≤ ·)).length) ≤ vertexBound k := by
  rw [Finset.length_sort]
  have hY : Y.card ≤ k := by simpa using Finset.card_le_univ Y
  unfold internalBound at hn; unfold vertexBound
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.choose, mul_zero, zero_mul, Nat.le_zero] at hn
    simp only [Finset.card_eq_zero.mpr (Subsingleton.elim Y ∅), ↓reduceIte, hn]; omega
  · simp only [hk, ↓reduceIte]
    have hassoc : 2 * (k.choose 2 * repairBound k) = 2 * k.choose 2 * repairBound k := by ring
    omega

/-! ## 2. Phase 1 Strong Induction (`phase1_loop_exec`) -/

theorem phase1_loop_exec {k nMax eLen : ℕ} (transMode : Bool)
    (flipY yRef : Finset (Fin k)) (r : ℕ) :
    ∀ (n : ℕ) (G : EdgeListGraph k n),
      n ≤ nMax →
      Feasible G.toGraph ∅ →
      StateCap G yRef r →
      let b := min k (r + 2)
      let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
        (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
      let st1 := mkInternalState [true] fixed (packPair (encNat n) (encEdgeListAdj G)) [] []
      let B := detStateBound k nMax eLen
      ∃ (K : ℕ) (H : GraphWithSize k),
        K ≤ 4 * (k + n + 1) ^ 3 * (choosePrefix k b + 1) ∧
        (∀ i < K, ∃ y, detConstructStep transMode (doWhileState (detConstructStep transMode) i st1) = true :: y) ∧
        (∀ i ≤ K, (doWhileState (detConstructStep transMode) i st1).length ≤ B) ∧
        detConstructStep transMode (doWhileState (detConstructStep transMode) K st1) =
          false :: encodeBinaryGraph H.2 ∧
        Equivalent (flipEdgeListSet G flipY).toGraph H.2.toGraph ∧
        k + H.1 ≤ vertexBound k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn hnorm hcap
    dsimp only
    let b := min k (r + 2)
    have hb : b ≤ k := Nat.min_le_left _ _
    let fixed := packPair (encNat k) (packPair (encMask k (fun t => decide (t ∈ flipY)))
      (packPair (encMask k (fun t => decide (t ∈ yRef))) (encNat b)))
    let st1 := mkInternalState [true] fixed (packPair (encNat n) (encEdgeListAdj G)) [] []
    let B := detStateBound k nMax eLen
    have hst1_len : st1.length ≤ B := by
      apply mkInternalState_length_le (by simp)
      · simp only [fixed, packPair_length, DeterministicPhaseCorrectness.encNat_length, encMask_length]; omega
      · simp only [packPair_length, DeterministicPhaseCorrectness.encNat_length, encEdgeListAdj_eq_encAdj, encAdj_length]
        set N := k + nMax + eLen + 1
        have hvN : k + n ≤ N := by omega
        have hvv : (k + n) * (k + n) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hvN hvN
        have hn2 : n ≤ N ^ 2 := by rw [sq]; exact (by omega : n ≤ N).trans (Nat.le_mul_of_pos_right N (by omega))
        omega
      · simp
      · simp
    by_cases hlarge : internalBound k < n
    · -- Inductive case: 1 step into Phase 2, then Phase 2, then Phase 3 & 4, then IH!
      let v := k + n
      let wv0 : Fin v → Fin v → Bool := fun _ _ => false
      let wm0 : Fin v → Fin v → Finset (Fin k) := fun _ _ => ∅
      let st2 := mkInternalState [true, true] fixed (packPair (encNat n) (encEdgeListAdj G))
        (packPair (encNat 0) (packPair (encAdj v wv0) (packPair (encWitMasks k v wm0) (List.replicate k false)))) []
      have hstep12 : detConstructStep transMode st1 = true :: st2 := by
        rw [detStep_phase1]
        unfold phase1CheckSizeStep; dsimp only
        simp only [fixed, unpackFst_packPair, unpackSnd_packPair, encNat_add, DeterministicPhaseCorrectness.encNat_length]
        rw [unaryLt_eq, internalBoundBits_spec k, DeterministicPhaseCorrectness.encNat_length, if_pos hlarge]
        dsimp only [iteBits]
        rw [buildRow_false_eq_replicate k]
        -- Align `witValid = buildRow (fun _ => false) (v * v)` with `encAdj v wv0`
        have hwv_eq : buildRow (fun _ => false) (List.replicate (v * v) true) = encAdj v wv0 := by
          have h1 : buildRow (fun _ => false) (List.replicate (v * v) true) = List.replicate (v * v) false :=
            buildRow_false_eq_replicate (v * v)
          rw [h1]; unfold encAdj; rw [BitPolyEdmondsCorrect.concatRows_eq_flatMap]
          have hfm_rep : ∀ (a c : ℕ), (List.range a).flatMap (fun _ => List.replicate c false) = List.replicate (a * c) false := by
            intro a c; induction a with
            | zero => simp
            | succ a iha => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, iha, Nat.succ_mul, List.replicate_add]
          rw [← hfm_rep v v]
          symm; apply List.flatMap_congr; intro i hi
          rw [List.mem_range] at hi
          rw [← buildRow_false_eq_replicate v]
          apply buildRow_congr; intro j hj
          simp [DeterministicPhaseCorrectness.encNat_length, hi, hj, wv0]
        have hwm_eq : buildRow (fun _ => false) (List.replicate ((List.replicate (v * v) true).length * k) true) =
            encWitMasks k v wm0 := by
          rw [List.length_replicate]
          have h1 : buildRow (fun _ => false) (List.replicate (v * v * k) true) = List.replicate (v * v * k) false :=
            buildRow_false_eq_replicate (v * v * k)
          rw [h1]; unfold encWitMasks
          have hfm_rep : ∀ (a c : ℕ), (List.range a).flatMap (fun _ => List.replicate c false) = List.replicate (a * c) false := by
            intro a c; induction a with
            | zero => simp
            | succ a iha => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, iha, Nat.succ_mul, List.replicate_add]
          by_cases hv0 : 0 < v
          · rw [← hfm_rep (v * v) k]
            symm; apply List.flatMap_congr; intro idx hidx
            rw [List.mem_range] at hidx
            simp only [hv0, hidx, ↓reduceDIte, wm0]
            rw [← buildRow_false_eq_replicate k]; unfold encMask
            apply buildRow_congr; intro j hj; simp [hj]
          · have hvz : v = 0 := by omega
            simp [hvz]
        erw [hwv_eq, hwm_eq]; rfl
      obtain ⟨t2, G2, wv2, wm2, ht2_le, hc2, hlen2, hend2, _, heq2, hnorm2, hcap2, hval2, hcov2⟩ :=
        phase2_exec (nMax := nMax) (eLen := eLen) transMode G flipY yRef r hn hnorm hcap
      obtain ⟨t34, H1, ht34_le, hc34, hlen34, hend34, hsz1, heq34, hnorm1, hcap1⟩ :=
        phase3_and_4_exec (nMax := nMax) (eLen := eLen) transMode G2 flipY yRef r hn hlarge hnorm2 hcap2 wv2 wm2 hval2 hcov2
      obtain ⟨Krest, Hfin, hKr_le, hcR, hlenR, hhaltR, heqR, hszFin⟩ :=
        ih H1.1 (by omega) H1.2 (by omega) hnorm1 hcap1
      have hrun : DoWhileRun (detConstructStep transMode) B st1 ((1 + t2) + t34 + Krest) _ :=
        (DoWhileRun.step hst1_len (hlen2 0 (Nat.zero_le _)) hstep12)
          |>.trans ⟨hc2, hlen2, hend2⟩
          |>.trans ⟨hc34, hlen34, hend34⟩
          |>.trans ⟨hcR, hlenR, rfl⟩
      -- Step count algebra: `(1 + t2) + t34 + Krest ≤ 4 * (k + n + 1)^3 * (L + 1)`
      let L := choosePrefix k b
      have hK_bound : (1 + t2) + t34 + Krest ≤ 4 * (k + n + 1) ^ 3 * (L + 1) := by
        have ht2' : t2 ≤ v * v * L + 1 := ht2_le
        have ht34' : t34 ≤ 1 + v * (L + 1) := ht34_le
        have hKr' : Krest ≤ 4 * (k + H1.1 + 1) ^ 3 * (L + 1) := hKr_le
        have hround : (1 + t2) + t34 ≤ 4 * (k + n + 1) ^ 2 * (L + 1) := by
          have h1 : v * v * L ≤ v * v * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
          have h2 : v * v ≤ (k + n + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have h3 : v ≤ (k + n + 1) ^ 2 := by rw [sq]; exact (by omega : v ≤ k + n + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
          have h4 : 3 ≤ 2 * (k + n + 1) ^ 2 * (L + 1) := by
            have hsq : 1 ≤ (k + n + 1) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
            have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
            have : 1 ≤ (k + n + 1) ^ 2 * (L + 1) := Nat.mul_pos hsq hL1
            have : 2 ≤ (k + n + 1) ^ 2 := by
              have hkn : 2 ≤ k + n + 1 := by omega
              rw [sq]; exact (by omega : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hkn hkn)
            nlinarith
          nlinarith
        have hcube_diff : (k + H1.1 + 1) ^ 3 + (k + n + 1) ^ 2 ≤ (k + n + 1) ^ 3 := by
          have hle1 : k + H1.1 + 1 + 1 ≤ k + n + 1 := by omega
          set A := k + H1.1 + 1
          set C := k + n + 1
          have hAC : A + 1 ≤ C := hle1
          have h1 : A ^ 3 ≤ (C - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have hC1 : 1 ≤ C := by omega
          have hexp : (C - 1) ^ 3 + C ^ 2 ≤ C ^ 3 := by
            rcases Nat.exists_eq_add_of_le' hC1 with ⟨c, hc⟩
            rw [hc]
            simp only [Nat.add_sub_cancel]
            nlinarith
          omega
        have hmul := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (L + 1) hcube_diff)
        have hdist : 4 * (((k + H1.1 + 1) ^ 3 + (k + n + 1) ^ 2) * (L + 1)) =
            4 * (k + H1.1 + 1) ^ 3 * (L + 1) + 4 * (k + n + 1) ^ 2 * (L + 1) := by ring
        have hdist2 : 4 * ((k + n + 1) ^ 3 * (L + 1)) = 4 * (k + n + 1) ^ 3 * (L + 1) := by ring
        omega
      -- Equivalence through `flipEdgeListSet`
      have heqG_H1 : Equivalent G.toGraph H1.2.toGraph := fun X => (heq2 X).trans (heq34 X)
      have heq_flip : Equivalent (flipEdgeListSet G flipY).toGraph Hfin.2.toGraph := by
        intro X
        rw [feasible_flipEdgeListSet G flipY X, heqG_H1 (X ∆ flipY), ← feasible_flipEdgeListSet H1.2 flipY X]
        exact heqR X
      exact ⟨(1 + t2) + t34 + Krest, Hfin, hK_bound, hrun.1, hrun.2.1, by rw [hrun.2.2]; exact hhaltR, heq_flip, hszFin⟩
    · -- Base case: `n ≤ internalBound k`, unflip by `flipY`, serialize, and HALT in 0 continuing steps!
      have hn_le : n ≤ internalBound k := le_of_not_gt hlarge
      let Gout := flipEdgeListSet G flipY
      let Hfin : GraphWithSize k := ⟨n + (flipY.sort (· ≤ ·)).length, canonicalInput Gout⟩
      have hhalt : detConstructStep transMode st1 = false :: encodeBinaryGraph Hfin.2 := by
        rw [detStep_phase1]
        unfold phase1CheckSizeStep; dsimp only
        simp only [fixed, unpackFst_packPair, unpackSnd_packPair]
        rw [unaryLt_eq, internalBoundBits_spec k, DeterministicPhaseCorrectness.encNat_length, if_neg hlarge]
        dsimp only [iteBits]
        rw [flipAdjBits_spec G flipY, unpackFst_packPair, unpackSnd_packPair]
        unfold haltOut
        apply congrArg (List.cons false)
        have hser := serializeAdjGraph_eq Gout (encEdgeListAdj Gout) (encNat k)
          (encNat (n + (flipY.sort (· ≤ ·)).length)) (adjRep_encEdgeListAdj Gout)
          (DeterministicPhaseCorrectness.encNat_length k) (DeterministicPhaseCorrectness.encNat_length _)
        erw [hser]
        simp only [encodeGraphOutput, List.tail_cons, Hfin]
      have heq_can : Equivalent Gout.toGraph (canonicalInput Gout).toGraph := by
        intro X; rw [canonicalInput_toGraph]
      refine ⟨0, Hfin, Nat.zero_le _, fun i hi => by omega, fun i hi => ?_, hhalt, heq_can,
        size_le_vertexBound_of_internalBound flipY hn_le⟩
      have hi0 : i = 0 := by omega
      subst hi0; rw [doWhileState_zero]; exact hst1_len

/-! ## 3. End-to-End Execution Theorems (Original & Translated Coordinates) -/

/-- End-to-end execution of `detConstructStep false` on `encodeBinaryGraph G` (Results 3 & 4 original). -/
theorem detConstruct_orig_exec {k n r : ℕ} (G : EdgeListGraph k n)
    (hcap : ∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) :
    let x := encodeBinaryGraph G
    let B := detStateBound k (n + k) x.length
    ∃ (K : ℕ) (H : GraphWithSize k),
      K ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + x.length + 5 ∧
      (∀ i ≤ K, (doWhileState (detConstructStep false) i x).length ≤ B) ∧
      (detConstructStep false (doWhileState (detConstructStep false) K x)).head? ≠ some true ∧
      iterDoWhile (detConstructStep false) K x = encodeBinaryGraph H.2 ∧
      Equivalent G.toGraph H.2.toGraph ∧
      k + H.1 ≤ vertexBound k := by
  classical
  dsimp only
  let x := encodeBinaryGraph G
  let B := detStateBound k (n + k) x.length
  obtain ⟨t0, ht0_le, hc0, hlen0, hres0⟩ := phase0_exec G false ∅ (fun h => Bool.noConfusion h)
  simp only [Bool.false_eq_true, ↓reduceIte] at ht0_le hc0 hlen0 hres0
  rcases hres0 with ⟨_, hno_feas, hhalt0⟩ | ⟨flipY, yRef, b, horig, _, hnorm0, _, _, hend0⟩
  · -- Empty family: halted at `t0`
    let Hfin : GraphWithSize k := ⟨(emptyFamilyGraph k).1, canonicalInput (emptyFamilyGraph k).2⟩
    have heq_empty : Equivalent G.toGraph Hfin.2.toGraph := by
      intro X
      rw [canonicalInput_toGraph]
      exact ⟨fun h => absurd h (hno_feas X), fun h => absurd h (emptyFamilyGraph_infeasible X)⟩
    have ht0_bound : t0 ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + x.length + 5 := by
      have : t0 ≤ x.length + 4 := ht0_le
      omega
    refine ⟨t0, Hfin, ht0_bound, hlen0, ?_, ?_, heq_empty, emptyFamilyGraph_size k⟩
    · rw [hhalt0]; simp
    · rw [show t0 = t0 + 0 by omega, iterDoWhile_add _ t0 0 x hc0]
      exact iterDoWhile_zero_halt _ _ _ hhalt0
  · -- Feasible state `flipY` found; enter Phase 1 loop!
    obtain ⟨hyRef_eq, hY_feas, hY_max, hb_eq⟩ := horig trivial
    subst yRef
    have hY_le_r : flipY.card ≤ r := hcap flipY hY_feas
    have hcapG0 : StateCap (flipEdgeListSet G flipY) flipY flipY.card := by
      intro Z hZ
      have h1 : Feasible G.toGraph Z := by
        have := (feasible_flipEdgeListSet G flipY (Z ∆ flipY)).mp hZ
        simpa only [symmDiff_symmDiff_cancel_right] using this
      exact hY_max Z h1
    have hcard_le : (flipY.sort (· ≤ ·)).length ≤ k := by
      rw [Finset.length_sort]; simpa using Finset.card_le_univ flipY
    obtain ⟨K1, Hfin, hK1_le, hc1, hlen1, hhalt1, heq1, hsz1⟩ :=
      phase1_loop_exec (nMax := n + k) (eLen := x.length) false flipY flipY flipY.card
        (n + (flipY.sort (· ≤ ·)).length) (flipEdgeListSet G flipY) (by omega) hnorm0 hcapG0
    have hcp_le : choosePrefix k (min k (flipY.card + 2)) ≤ stateBudget k r := by
      unfold stateBudget
      exact choosePrefix_mono_right k (min_le_min le_rfl (by omega))
    have hK_bound : t0 + K1 ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + x.length + 5 := by
      have h1 : (k + (n + (flipY.sort (· ≤ ·)).length) + 1) ^ 3 ≤ (k + (n + k) + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have h2 : 4 * (k + (n + (flipY.sort (· ≤ ·)).length) + 1) ^ 3 * (choosePrefix k (min k (flipY.card + 2)) + 1) ≤
          4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) (Nat.add_le_add_right hcp_le 1)
      have h3 : K1 ≤ 4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) := hK1_le.trans h2
      have h45 : 4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have ht0' : t0 ≤ x.length + 4 := ht0_le
      omega
    have heq_G : Equivalent G.toGraph Hfin.2.toGraph := by
      intro X
      have h1 : Feasible G.toGraph X ↔ Feasible (flipEdgeListSet (flipEdgeListSet G flipY) flipY).toGraph X := by
        rw [feasible_flipEdgeListSet, feasible_flipEdgeListSet, symmDiff_symmDiff_cancel_right]
      exact h1.trans (heq1 X)
    refine ⟨t0 + K1, Hfin, hK_bound, ?_, ?_, ?_, heq_G, hsz1⟩
    · intro i hi
      by_cases hle : i ≤ t0
      · exact hlen0 i hle
      · rw [show i = t0 + (i - t0) by omega, doWhileState_add _ t0 _ _ hc0, hend0, hb_eq]
        exact hlen1 _ (by omega)
    · rw [doWhileState_add _ t0 K1 _ hc0, hend0, hb_eq, hhalt1]; simp
    · rw [iterDoWhile_add _ t0 K1 x hc0, hend0, hb_eq, show K1 = K1 + 0 by omega, iterDoWhile_add _ K1 0 _ hc1]
      exact iterDoWhile_zero_halt _ _ _ hhalt1

/-- End-to-end execution of `detConstructStep true` on `encodeBinaryGraph G ++ encMask k Y`
(Result 4 translated coordinates). -/
theorem detConstruct_trans_exec {k n r : ℕ} (G : EdgeListGraph k n)
    (Y : Finset (Fin k)) (hY : Feasible G.toGraph Y)
    (hcap : ∀ Z : Finset (Fin k), Feasible G.toGraph (Z ∆ Y) → Z.card ≤ r) :
    let x := encodeBinaryGraph G ++ encMask k (fun t => decide (t ∈ Y))
    let B := detStateBound k (n + k) x.length
    ∃ (K : ℕ) (H : GraphWithSize k),
      K ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + x.length + 5 ∧
      (∀ i ≤ K, (doWhileState (detConstructStep true) i x).length ≤ B) ∧
      (detConstructStep true (doWhileState (detConstructStep true) K x)).head? ≠ some true ∧
      iterDoWhile (detConstructStep true) K x = encodeBinaryGraph H.2 ∧
      Equivalent G.toGraph H.2.toGraph ∧
      k + H.1 ≤ vertexBound k := by
  classical
  dsimp only
  let x := encodeBinaryGraph G ++ encMask k (fun t => decide (t ∈ Y))
  let B := detStateBound k (n + k) x.length
  obtain ⟨t0, ht0_le, hc0, hlen0, hres0⟩ := phase0_exec G true Y (fun _ => hY)
  simp only [↓reduceIte] at ht0_le hc0 hlen0 hres0
  rcases hres0 with ⟨hfalse, _, _⟩ | ⟨flipY, yRef, b, _, htrans, hnorm0, _, _, hend0⟩
  · cases hfalse
  · obtain ⟨hflip_eq, hyRef_eq, _, uMax, huMax_feas, huMax_max, hb_eq⟩ := htrans trivial
    subst flipY; subst yRef
    have huMax_le_r : uMax.card ≤ r :=
      hcap uMax ((feasible_flipEdgeListSet G Y uMax).mp huMax_feas)
    have hcapG0 : StateCap (flipEdgeListSet G Y) ∅ uMax.card := by
      intro Z hZ
      have hZ0 : Z ∆ (∅ : Finset (Fin k)) = Z := by simp [symmDiff]
      rw [hZ0] at hZ
      exact huMax_max Z hZ
    have hcard_le : (Y.sort (· ≤ ·)).length ≤ k := by
      rw [Finset.length_sort]; simpa using Finset.card_le_univ Y
    obtain ⟨K1, Hfin, hK1_le, hc1, hlen1, hhalt1, heq1, hsz1⟩ :=
      phase1_loop_exec (nMax := n + k) (eLen := x.length) true Y ∅ uMax.card
        (n + (Y.sort (· ≤ ·)).length) (flipEdgeListSet G Y) (by omega) hnorm0 hcapG0
    have hcp_le : choosePrefix k (min k (uMax.card + 2)) ≤ stateBudget k r := by
      unfold stateBudget
      exact choosePrefix_mono_right k (min_le_min le_rfl (by omega))
    have hK_bound : t0 + K1 ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + x.length + 5 := by
      have h1 : (k + (n + (Y.sort (· ≤ ·)).length) + 1) ^ 3 ≤ (k + (n + k) + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have h2 : 4 * (k + (n + (Y.sort (· ≤ ·)).length) + 1) ^ 3 * (choosePrefix k (min k (uMax.card + 2)) + 1) ≤
          4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) (Nat.add_le_add_right hcp_le 1)
      have h3 : K1 ≤ 4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) := hK1_le.trans h2
      have h45 : 4 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have ht0' : t0 ≤ x.length + 4 := ht0_le
      omega
    have heq_G : Equivalent G.toGraph Hfin.2.toGraph := by
      intro X
      have h1 : Feasible G.toGraph X ↔ Feasible (flipEdgeListSet (flipEdgeListSet G Y) Y).toGraph X := by
        rw [feasible_flipEdgeListSet, feasible_flipEdgeListSet, symmDiff_symmDiff_cancel_right]
      exact h1.trans (heq1 X)
    refine ⟨t0 + K1, Hfin, hK_bound, ?_, ?_, ?_, heq_G, hsz1⟩
    · intro i hi
      by_cases hle : i ≤ t0
      · exact hlen0 i hle
      · rw [show i = t0 + (i - t0) by omega, doWhileState_add _ t0 _ _ hc0, hend0, hb_eq]
        exact hlen1 _ (by omega)
    · rw [doWhileState_add _ t0 K1 _ hc0, hend0, hb_eq, hhalt1]; simp
    · rw [iterDoWhile_add _ t0 K1 x hc0, hend0, hb_eq, show K1 = K1 + 0 by omega, iterDoWhile_add _ K1 0 _ hc1]
      exact iterDoWhile_zero_halt _ _ _ hhalt1

end DetConstructCorrect
end MMN.RandomizedQuartic
