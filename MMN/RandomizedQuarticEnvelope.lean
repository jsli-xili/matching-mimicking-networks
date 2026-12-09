/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Lower-envelope tie bound

The number of weights at which minimizing affine functions have
different slopes is bounded by the range of their integer slopes.
-/

namespace MMN.RandomizedQuartic

/-- At a smaller parameter, every minimizing slope is at least every
minimizing slope at a larger parameter. -/
theorem envelope_slope_antitone {A : Type*} (S : Finset A)
    (c : A → ℤ) (a : A → ℕ) (u v : ℤ) (x y : A)
    (huv : u < v) (hx : x ∈ S) (hy : y ∈ S)
    (hxu : ∀ z ∈ S, c x + (a x : ℤ)*u ≤ c z + (a z : ℤ)*u)
    (hyv : ∀ z ∈ S, c y + (a y : ℤ)*v ≤ c z + (a z : ℤ)*v) : a y ≤ a x := by
  by_contra! h
  have hpos : 0 < ((a y : ℤ) - (a x : ℤ)) * (v-u) :=
    mul_pos (by omega) (by omega)
  have h₁ := hxu y hy
  have h₂ := hyv x hx
  nlinarith only [h₁,h₂,hpos]

/-- At most s distinct parameter values can have a tie between different
slopes in [0,s]. At each tie, pick its lower slope; those chosen values are
strictly decreasing, and they all lie in Fin s. -/
theorem envelope_tie_count {A : Type*} (S : Finset A) (c : A → ℤ)
    (a : A → ℕ) (s : ℕ) (T : Finset ℤ)
    (hbound : ∀ x ∈ S, a x ≤ s)
    (htie : ∀ t ∈ T, ∃ x ∈ S, ∃ y ∈ S, a x < a y ∧
      (∀ z ∈ S, c x + (a x : ℤ)*t ≤ c z + (a z : ℤ)*t) ∧
      (∀ z ∈ S, c y + (a y : ℤ)*t ≤ c z + (a z : ℤ)*t)) : T.card ≤ s := by
  classical
  have H (t : T) : ∃ p : A × A, p.1 ∈ S ∧ p.2 ∈ S ∧ a p.1 < a p.2 ∧
      (∀ z ∈ S, c p.1 + (a p.1 : ℤ)*(t : ℤ) ≤ c z + (a z : ℤ)*(t : ℤ)) ∧
      (∀ z ∈ S, c p.2 + (a p.2 : ℤ)*(t : ℤ) ≤ c z + (a z : ℤ)*(t : ℤ)) := by
    obtain ⟨x,hx,y,hy,hlt,h₁,h₂⟩ := htie t.val t.property
    exact ⟨(x,y),hx,hy,hlt,h₁,h₂⟩
  let p (t : T) : A × A := Classical.choose (H t)
  have hp (t : T) := Classical.choose_spec (H t)
  let f : T → Fin s := fun t => ⟨a (p t).1, (hp t).2.2.1.trans_le (hbound _ (hp t).2.1)⟩
  have hstrict (u v : T) (huv : u.val < v.val) : a (p v).1 < a (p u).1 := by
    have h := envelope_slope_antitone S c a u.val v.val (p u).1 (p v).2 huv
      (hp u).1 (hp v).2.1 (hp u).2.2.2.1 (hp v).2.2.2.2
    exact (hp v).2.2.1.trans_le h
  have hinj : Function.Injective f := by
    intro u v h
    have he : a (p u).1 = a (p v).1 := congrArg Fin.val h
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact (False.elim ((ne_of_lt (hstrict u v hlt)) he.symm))
    · exact Subtype.ext heq
    · exact (False.elim ((ne_of_lt (hstrict v u hgt)) he))
  simpa using Fintype.card_le_of_injective f hinj

end MMN.RandomizedQuartic
