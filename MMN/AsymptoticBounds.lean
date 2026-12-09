/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.QuadraticLowerBound
import MMN.RandomizedQuarticSpec

/-! # Explicit asymptotic constants -/
namespace MMN

/-- A quartic bound valid also for zero terminals. -/
theorem vertexBound_quartic (k : ℕ) : vertexBound k ≤ 58*(k+1)^4 := by
  have hbin : k.choose 2 ≤ (k+1)^2 :=
    (Nat.choose_le_pow k 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have h5 : (5*k)^2 ≤ 25*(k+1)^2 := by
    calc
      _ = 25*k^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hp : k+1 ≤ (k+1)^2 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ k+1 by omega) (show 1 ≤ 2 by decide)
  have hrepair : repairBound k ≤ 28*(k+1)^2 := by
    unfold repairBound
    have h := Nat.choose_le_pow (5*k) 2
    omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hbin) hrepair
  have he : 2*(k+1)^2*(28*(k+1)^2) = 56*(k+1)^4 := by ring
  rw [he] at hm
  have hk4 : k+1 ≤ (k+1)^4 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ k+1 by omega) (show 1 ≤ 4 by decide)
  unfold vertexBound
  split <;> omega

/-- The random construction has an explicit quartic output bound. -/
theorem RandomizedQuartic.outputBound_quartic (k : ℕ) :
    RandomizedQuartic.outputBound k ≤ 8*(k+1)^4 := by
  have hbin : k.choose 2 ≤ (k+1)^2 :=
    (Nat.choose_le_pow k 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hprod : 2*k*(k-2) ≤ 2*(k+1)^2 := by
    calc
      _ ≤ (2*(k+1))*(k+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hrepair : 2*k*(k-2)+k.choose 2 ≤ 3*(k+1)^2 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hbin) hrepair
  have he : 2*(k+1)^2*(3*(k+1)^2) = 6*(k+1)^4 := by ring
  rw [he] at hm
  have hk4 : k+1 ≤ (k+1)^4 := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ k+1 by omega) (show 1 ≤ 4 by decide)
  unfold RandomizedQuartic.outputBound
  split <;> omega

/-- Bipartite instances require quadratically many internal vertices, even
when the mimicker is allowed to be an arbitrary simple graph. -/
theorem quadraticLowerBound_internal_asymptotic (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex k n)), G.IsBipartite ∧
      ∀ (q : ℕ) (H : SimpleGraph (Vertex k q)), Equivalent G H → k*k ≤ 128*q := by
  obtain ⟨n, G, hb, hG⟩ := quadraticLowerBound_internal k (by omega)
  refine ⟨n, G, hb, ?_⟩
  intro q H heq
  let m := k/4
  have hm : 8 ≤ m := by dsimp [m]; omega
  have hkm : k ≤ 8*m := by dsimp [m]; omega
  have hquad : m*m - 4*m ≤ q := hG q H heq
  have h8 := Nat.mul_le_mul_right m hm
  have hmq : m*m ≤ 2*q := by omega
  calc
    _ ≤ (8*m)*(8*m) := Nat.mul_le_mul hkm hkm
    _ = 64*(m*m) := by ring
    _ ≤ 64*(2*q) := Nat.mul_le_mul_left _ hmq
    _ = _ := by ring

end MMN
