/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

/-!
# Boolean equality for sum vertices

Supplies the lawful `BEq` instance for sum types used by `Vertex k n` and vertex pairs
in the explicit edge-list representation.
-/

universe u v

namespace MMN

instance instLawfulBEqSum {α : Type u} {β : Type v} [BEq α] [BEq β]
    [LawfulBEq α] [LawfulBEq β] : LawfulBEq (α ⊕ β) :=
  { toReflBEq :=
      { rfl := by
          intro a
          cases a with
          | inl a => exact (ReflBEq.rfl : (a == a) = true)
          | inr b => exact (ReflBEq.rfl : (b == b) = true) }
    eq_of_beq := by
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have h' : (a == b) = true := h
          exact congrArg Sum.inl (LawfulBEq.eq_of_beq h')
        | inr b => cases h
      | inr a =>
        cases b with
        | inl b => cases h
        | inr b =>
          have h' : (a == b) = true := h
          exact congrArg Sum.inr (LawfulBEq.eq_of_beq h') }

end MMN
