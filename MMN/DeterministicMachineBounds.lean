/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DetConstructCorrect

/-! # Deterministic construction: time and space

The graph reduction is implemented by a fixed finite-alphabet machine. Its
iteration count controls the time bound, while the peak total stack space
is polynomial in the graph order and edge-list length.
-/

namespace MMN.RandomizedQuartic
namespace DeterministicMachineBounds

open BitPolyAlgebra BitPolyUtils BitPolyEdmondsCorrect BitPolyDetPhases DetConstructMachine
open DeterministicPhaseCorrectness DetConstructPhases DetConstructCorrect BitStackTM
open scoped symmDiff

/-! ## Machine-level specifications -/

/-- Deterministic single-exponential bit-time and polynomial peak total
stack space on a fixed finite-alphabet Mathlib `Turing.FinTM2`. -/
def SingleExponentialMachineRealization : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n : ℕ) (G : EdgeListGraph k n),
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧
        k + H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * 2 ^ k * (k + n + G.edges.length + 1) ^ Dt)
          (Cs * (k + n + G.edges.length + 1) ^ Ds))

/-- Deterministic parameter-sensitive bit-time
`O(stateBudget k r * poly(k + n + |E|))` and polynomial peak total stack space
`O(poly(k + n + |E|))` in the original terminal coordinates, on a fixed
finite-alphabet Mathlib `Turing.FinTM2`. -/
def ParameterSensitiveMachineRealization : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n),
      (∀ X : Finset (Fin k), Feasible G.toGraph X → X.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧
        k + H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          ((encodeBinaryGraph G).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * stateBudget k r * (k + n + G.edges.length + 1) ^ Dt)
          (Cs * (k + n + G.edges.length + 1) ^ Ds))

/-- Deterministic parameter-sensitive bit-time
`O(stateBudget k r * poly(k + n + |E|))` and polynomial peak total stack space
`O(poly(k + n + |E|))` in coordinates translated by a supplied feasible state,
on a fixed finite-alphabet Mathlib `Turing.FinTM2`. -/
def TranslatedParameterSensitiveMachineRealization : Prop :=
  ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
    ∀ (k n r : ℕ) (G : EdgeListGraph k n) (Y : Finset (Fin k)),
      Feasible G.toGraph Y →
      (∀ Z : Finset (Fin k), Feasible G.toGraph (Z ∆ Y) → Z.card ≤ r) →
      ∃ H : GraphWithSize k,
        Equivalent G.toGraph H.2.toGraph ∧
        k + H.1 ≤ vertexBound k ∧
        Nonempty (TM2OutputsInTimeSpace M.tm
          (((encodeBinaryGraph G) ++ encMask k (fun t => decide (t ∈ Y))).map M.inputAlphabet.invFun)
          (some ((encodeBinaryGraph H.2).map M.outputAlphabet.invFun))
          (Ct * stateBudget k r * (k + n + G.edges.length + 1) ^ Dt)
          (Cs * (k + n + G.edges.length + 1) ^ Ds))

/-! ## 2. Monotonicity & Polynomial Bound Helpers -/

private def tm2OutputsInTimeSpace_mono {tm : Turing.FinTM2}
    {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))} {T1 T2 S1 S2 : ℕ}
    (h : TM2OutputsInTimeSpace tm l o T1 S1) (hT : T1 ≤ T2) (hS : S1 ≤ S2) :
    TM2OutputsInTimeSpace tm l o T2 S2 :=
  ⟨{ h.toTime with steps_le_m := h.toTime.steps_le_m.trans hT },
   fun s hs c hc => (h.space_le s hs c hc).trans hS⟩

private theorem detStateBound_poly {k n eLen N : ℕ} (hN : k + n + 1 ≤ N) (he : eLen ≤ 17 * N ^ 2) :
    detStateBound k (n + k) eLen + 1 ≤ 801000 * N ^ 6 := by
  unfold detStateBound
  have hN1 : 1 ≤ N := by omega
  have hN_le2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hN2_pos : 1 ≤ N ^ 2 := by rw [sq]; exact Nat.mul_pos hN1 hN1
  have hinner : k + (n + k) + eLen + 1 ≤ 20 * N ^ 2 := by omega
  have hcube : (k + (n + k) + eLen + 1) ^ 3 ≤ (20 * N ^ 2) ^ 3 := Nat.pow_le_pow_left hinner 3
  have h20 : (20 * N ^ 2) ^ 3 = 8000 * N ^ 6 := by ring
  have h1_le6 : 1 ≤ N ^ 6 := by
    have : N ^ 6 = (N ^ 2) ^ 3 := by ring
    rw [this]; exact Nat.one_le_pow 3 _ hN2_pos
  omega

private theorem stateBudget_pos (k r : ℕ) : 1 ≤ stateBudget k r := by
  unfold stateBudget
  induction min k (r + 2) with
  | zero => simp [choosePrefix]
  | succ b ih => simp [choosePrefix]; omega

/-- Shared polynomial time-space assembly for both original and translated coordinate loops. -/
private def detConstruct_timeSpace_bound {tm : Turing.FinTM2}
    {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))}
    {C1 D1 C2 D2 k n r K eLen N : ℕ}
    (hN : k + n + 1 ≤ N) (he : eLen ≤ 17 * N ^ 2)
    (hK_le : K ≤ 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) + eLen + 5)
    (hrun : TM2OutputsInTimeSpace tm l o
      (C1 * (K + 1) * (detStateBound k (n + k) eLen + 1) ^ D1)
      (C2 * (detStateBound k (n + k) eLen + 1) ^ D2)) :
    TM2OutputsInTimeSpace tm l o
      (C1 * 1000 * 801000 ^ D1 * stateBudget k r * N ^ (3 + 6 * D1))
      (C2 * 801000 ^ D2 * N ^ (6 * D2)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_le2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have hN2_le3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN1
  have hB1_le : detStateBound k (n + k) eLen + 1 ≤ 801000 * N ^ 6 := detStateBound_poly hN he
  have hK1_le : K + 1 ≤ 1000 * stateBudget k r * N ^ 3 := by
    have hL1 : 1 ≤ stateBudget k r := stateBudget_pos k r
    have hkn : k + (n + k) + 1 ≤ 2 * N := by omega
    have hkn3 : (k + (n + k) + 1) ^ 3 ≤ (2 * N) ^ 3 := Nat.pow_le_pow_left hkn 3
    have h2N3 : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
    have h1 : 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1) ≤ 80 * stateBudget k r * N ^ 3 := by
      have ha : 5 * (k + (n + k) + 1) ^ 3 ≤ 40 * N ^ 3 := by omega
      have hb : stateBudget k r + 1 ≤ 2 * stateBudget k r := by omega
      calc 5 * (k + (n + k) + 1) ^ 3 * (stateBudget k r + 1)
          ≤ (40 * N ^ 3) * (2 * stateBudget k r) := Nat.mul_le_mul ha hb
        _ = 80 * stateBudget k r * N ^ 3 := by ring
    have h2 : eLen + 6 ≤ 23 * N ^ 3 := by
      have h1_le3 : 1 ≤ N ^ 3 := hN1.trans (hN_le2.trans hN2_le3)
      omega
    have h3 : 23 * N ^ 3 ≤ 23 * stateBudget k r * N ^ 3 := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (N ^ 3) (Nat.le_mul_of_pos_right 23 hL1)
    have h4 : 80 * stateBudget k r * N ^ 3 + 23 * stateBudget k r * N ^ 3 = 103 * stateBudget k r * N ^ 3 := by ring
    have h5 : 103 * stateBudget k r * N ^ 3 ≤ 1000 * stateBudget k r * N ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hpow : ∀ D, (detStateBound k (n + k) eLen + 1) ^ D ≤ 801000 ^ D * N ^ (6 * D) := fun D => by
    calc (detStateBound k (n + k) eLen + 1) ^ D
        ≤ (801000 * N ^ 6) ^ D := Nat.pow_le_pow_left hB1_le D
      _ = 801000 ^ D * (N ^ 6) ^ D := Nat.mul_pow _ _ _
      _ = 801000 ^ D * N ^ (6 * D) := by rw [← Nat.pow_mul]
  have hT_le : C1 * (K + 1) * (detStateBound k (n + k) eLen + 1) ^ D1 ≤
      C1 * 1000 * 801000 ^ D1 * stateBudget k r * N ^ (3 + 6 * D1) := by
    calc C1 * (K + 1) * (detStateBound k (n + k) eLen + 1) ^ D1
        ≤ C1 * (1000 * stateBudget k r * N ^ 3) * (801000 ^ D1 * N ^ (6 * D1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C1 hK1_le) (hpow D1)
      _ = (C1 * 1000 * 801000 ^ D1) * stateBudget k r * (N ^ 3 * N ^ (6 * D1)) := by ring
      _ = C1 * 1000 * 801000 ^ D1 * stateBudget k r * N ^ (3 + 6 * D1) := by rw [← Nat.pow_add]
  have hS_le : C2 * (detStateBound k (n + k) eLen + 1) ^ D2 ≤ C2 * 801000 ^ D2 * N ^ (6 * D2) := by
    calc C2 * (detStateBound k (n + k) eLen + 1) ^ D2
        ≤ C2 * (801000 ^ D2 * N ^ (6 * D2)) := Nat.mul_le_mul_left C2 (hpow D2)
      _ = C2 * 801000 ^ D2 * N ^ (6 * D2) := by ring
  exact tm2OutputsInTimeSpace_mono hrun hT_le hS_le

/-! ## Machine-level theorems -/

theorem parameterSensitiveMachineRealization : ParameterSensitiveMachineRealization := by
  obtain ⟨M, C1, D1, C2, D2, hM⟩ := doWhile_finTM2_time_space (detConstructStep_bitPoly false)
  refine ⟨M, C1 * 1000 * 801000 ^ D1, 3 + 6 * D1, C2 * 801000 ^ D2, 6 * D2, ?_⟩
  intro k n r G hcap
  obtain ⟨K, H, hK_le, hB_le, hhalt, hout, heq, hsz⟩ := detConstruct_orig_exec G hcap
  refine ⟨H, heq, hsz, ?_⟩
  obtain ⟨hrun⟩ := hM (encodeBinaryGraph G) K (detStateBound k (n + k) (encodeBinaryGraph G).length) hB_le hhalt
  rw [hout] at hrun
  exact ⟨detConstruct_timeSpace_bound (by omega)
    ((encodeBinaryGraph_length_le G).trans (Nat.mul_le_mul_right _ (by omega))) hK_le hrun⟩

theorem singleExponentialMachineRealization : SingleExponentialMachineRealization := by
  obtain ⟨M, Ct, Dt, Cs, Ds, h4⟩ := parameterSensitiveMachineRealization
  refine ⟨M, Ct, Dt, Cs, Ds, ?_⟩
  intro k n G
  obtain ⟨H, heq, hsz, ⟨hrun⟩⟩ := h4 k n k G (fun X _ => by simpa using Finset.card_le_univ X)
  refine ⟨H, heq, hsz, ⟨tm2OutputsInTimeSpace_mono hrun ?_ le_rfl⟩⟩
  have hsb : stateBudget k k ≤ 2 ^ k := choosePrefix_le_two_pow k (min k (k + 2))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Ct hsb)

theorem translatedParameterSensitiveMachineRealization : TranslatedParameterSensitiveMachineRealization := by
  obtain ⟨M, C1, D1, C2, D2, hM⟩ := doWhile_finTM2_time_space (detConstructStep_bitPoly true)
  refine ⟨M, C1 * 1000 * 801000 ^ D1, 3 + 6 * D1, C2 * 801000 ^ D2, 6 * D2, ?_⟩
  intro k n r G Y hY hcap
  obtain ⟨K, H, hK_le, hB_le, hhalt, hout, heq, hsz⟩ := detConstruct_trans_exec G Y hY hcap
  refine ⟨H, heq, hsz, ?_⟩
  let x := encodeBinaryGraph G ++ encMask k (fun t => decide (t ∈ Y))
  obtain ⟨hrun⟩ := hM x K (detStateBound k (n + k) x.length) hB_le hhalt
  rw [hout] at hrun
  have hx_le : x.length ≤ 17 * (k + n + G.edges.length + 1) ^ 2 := by
    simp only [x, List.length_append, encMask_length]
    have h1 : (encodeBinaryGraph G).length ≤ 16 * (k + n + G.edges.length + 1) ^ 2 :=
      encodeBinaryGraph_length_le G
    have hN1 : 1 ≤ k + n + G.edges.length + 1 := by omega
    have hk2 : k ≤ (k + n + G.edges.length + 1) ^ 2 :=
      (by omega : k ≤ k + n + G.edges.length + 1).trans
        (by rw [sq]; exact Nat.le_mul_of_pos_right _ hN1)
    omega
  exact ⟨detConstruct_timeSpace_bound (by omega) hx_le hK_le hrun⟩

end DeterministicMachineBounds
end MMN.RandomizedQuartic
