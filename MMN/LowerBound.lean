/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic

/-!
# Grid cut counting

Proves the cardinality estimate for the family of grid cuts used in the quadratic lower
bound.
-/

namespace MMN

/-- A path is represented here by its vertex set. A simultaneous linkage
contains a disjoint pair of paths through the two specified cuts. -/
theorem grid_cuts_card_le {m : ℕ} {V : Type*} [Fintype V]
    (cut : Fin m × Fin m → V)
    (hlink : ∀ a b : Fin m × Fin m, a ≠ b →
      ∃ P Q : Set V, Disjoint P Q ∧ cut a ∈ P ∧ cut b ∈ Q) :
    m*m ≤ Fintype.card V := by
  have hinj : Function.Injective cut := by
    intro a b h
    by_contra hne
    obtain ⟨P,Q,hdis,hP,hQ⟩ := hlink a b hne
    exact Set.disjoint_left.mp hdis hP (h.symm ▸ hQ)
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective cut hinj

end MMN
