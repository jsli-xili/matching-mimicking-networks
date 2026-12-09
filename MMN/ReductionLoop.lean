/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.StateSearch

/-!
# Finite reduction loop

Defines the abstract reduction step and iterates it while tracking state preservation
and the number of rounds.
-/

namespace MMN

/-- A reduction step reports the next object, if any, and its oracle calls. -/
structure ReductionStep (α : Type*) where
  next : Option α
  calls : ℕ

structure ReductionResult (α : Type*) where
  output : α
  calls : ℕ
  rounds : ℕ

/-- Execute a deterministic reduction routine with a finite round budget. -/
def runReduction {α : Type*} (step : α → ReductionStep α) : ℕ → α → ReductionResult α
  | 0, x => ⟨x, 0, 0⟩
  | fuel + 1, x =>
    let s := step x
    match s.next with
    | none => ⟨x, s.calls, 1⟩
    | some y =>
      let r := runReduction step fuel y
      ⟨r.output, s.calls + r.calls, r.rounds + 1⟩

theorem runReduction_preserves {α : Type*} (step : α → ReductionStep α)
    (P : α → Prop) (hp : ∀ x y, P x → (step x).next = some y → P y)
    (fuel : ℕ) (x : α) (hx : P x) : P (runReduction step fuel x).output := by
  induction fuel generalizing x with
  | zero => exact hx
  | succ fuel ih =>
    cases h : (step x).next with
    | none => simpa only [runReduction, h] using hx
    | some y => simpa only [runReduction, h] using ih y (hp x y hx h)

theorem runReduction_rounds_le {α : Type*} (step : α → ReductionStep α)
    (fuel : ℕ) (x : α) : (runReduction step fuel x).rounds ≤ fuel := by
  induction fuel generalizing x with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    cases h : (step x).next with
    | none => simp [runReduction, h]
    | some y => simpa only [runReduction, h] using Nat.succ_le_succ (ih y)

/-- A strictly decreasing routine cannot exhaust more than its initial
natural-valued size, provided every stopping state satisfies `Q`. -/
theorem runReduction_good {α : Type*} (step : α → ReductionStep α)
    (P Q : α → Prop) (size : α → ℕ)
    (hp : ∀ x y, P x → (step x).next = some y → P y)
    (hdec : ∀ x y, P x → (step x).next = some y → size y < size x)
    (hstop : ∀ x, P x → (step x).next = none → Q x)
    (fuel : ℕ) (x : α) (hx : P x) (hf : size x < fuel) :
    Q (runReduction step fuel x).output := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    cases h : (step x).next with
    | none => simpa only [runReduction, h] using hstop x hx h
    | some y =>
      have hsize := hdec x y hx h
      have hf' : size y < fuel := by omega
      simpa only [runReduction, h] using ih y (hp x y hx h) hf'

end MMN
