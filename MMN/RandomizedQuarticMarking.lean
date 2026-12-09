/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.Rank
import Mathlib.Tactic

/-!
# Layered marking of repair vectors
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators Classical

section Marking
variable {P : Type*} [DecidableEq P]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A layer covers all nonzero evaluations on the remaining columns. -/
def PickerSpec (v : P → V) (d : ℕ) (pick : Finset P → Finset P) : Prop :=
  ∀ S, pick S ⊆ S ∧ (pick S).card ≤ d ∧
    ∀ (ℓ : V →ₗ[F] F) p, p ∈ S → ℓ (v p) ≠ 0 →
      ∃ q ∈ pick S, ℓ (v q) ≠ 0

/-- Given a concrete finite basis picker, this loop is executable. -/
def markLayers (pick : Finset P → Finset P) : ℕ → Finset P → Finset P
  | 0, _ => ∅
  | R+1, S => pick S ∪ markLayers pick R (S \ pick S)

theorem markLayers_card {v : P → V} {d : ℕ} {pick : Finset P → Finset P}
    (hp : PickerSpec (F := F) v d pick) (R : ℕ) (S : Finset P) :
    (markLayers pick R S).card ≤ R*d := by
  induction R generalizing S with
  | zero => simp [markLayers]
  | succ R ih =>
    rw [markLayers]
    calc
      (pick S ∪ markLayers pick R (S \ pick S)).card ≤
          (pick S).card + (markLayers pick R (S \ pick S)).card := Finset.card_union_le _ _
      _ ≤ d + R*d := Nat.add_le_add (hp S).2.1 (ih _)
      _ = (R+1)*d := by ring

/-- The layered marking invariant forces every nonzero unmarked evaluation
to have at least `R+1` support positions. -/
theorem unmarked_support_gt {v : P → V} {d : ℕ} {pick : Finset P → Finset P}
    (hp : PickerSpec (F := F) v d pick) (ℓ : V →ₗ[F] F)
    (R : ℕ) (S : Finset P) (p : P) (hS : p ∈ S)
    (hn : p ∉ markLayers pick R S) (hne : ℓ (v p) ≠ 0) :
    R < (S.filter (fun q => ℓ (v q) ≠ 0)).card := by
  classical
  induction R generalizing S with
  | zero =>
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hS,hne⟩⟩
  | succ R ih =>
    have hn₁ : p ∉ pick S := fun h => hn (by simp [markLayers,h])
    have hn₂ : p ∉ markLayers pick R (S \ pick S) := fun h =>
      hn (by simp [markLayers,h])
    obtain ⟨q,hq,hqne⟩ := (hp S).2.2 ℓ p hS hne
    have hqS : q ∈ S.filter (fun j => ℓ (v j) ≠ 0) :=
      Finset.mem_filter.mpr ⟨(hp S).1 hq,hqne⟩
    have hsub : ((S \ pick S).filter (fun j => ℓ (v j) ≠ 0)) ⊆
        (S.filter (fun j => ℓ (v j) ≠ 0)).erase q := by
      intro j hj
      obtain ⟨hjS,hjne⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjS,hjnot⟩ := Finset.mem_sdiff.mp hjS
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hjS,hjne⟩⟩
      intro he
      exact hjnot (he.symm ▸ hq)
    have hsmall := ih (S \ pick S) (Finset.mem_sdiff.mpr ⟨hS,hn₁⟩) hn₂
    have hcard := Finset.card_le_card hsub
    have herase := Finset.card_erase_add_one hqS
    omega

theorem unmarked_evaluation_zero {v : P → V} {d : ℕ} {pick : Finset P → Finset P}
    (hp : PickerSpec (F := F) v d pick) (ℓ : V →ₗ[F] F)
    (R : ℕ) (S : Finset P) (p : P) (hS : p ∈ S)
    (hn : p ∉ markLayers pick R S)
    (hsparse : (S.filter (fun q => ℓ (v q) ≠ 0)).card ≤ R) : ℓ (v p) = 0 := by
  by_contra hne
  exact (not_lt_of_ge hsparse) (unmarked_support_gt hp ℓ R S p hS hn hne)

end Marking
end MMN.RandomizedQuartic
