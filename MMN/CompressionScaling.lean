/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CompressionPush
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Scaling component contributions

Shows that scaling the selected component basis preserves the determinant conditions
used in the compression argument.
-/

namespace MMN
open Matrix
open scoped BigOperators

variable {F I W C : Type*} [Field F] [IsAlgClosed F]
  [Fintype I] [DecidableEq I] [Fintype W] [LinearOrder W] [Fintype C]

/-- Realize the basis coefficients by nonzero square scalings. A zero
coefficient means the component is discarded, not scaled by zero (which
would be illegal on a component with a root). The residual is reproduced
exactly, simultaneously for all terminal states. -/
theorem square_scaled_component_basis (E : Matrix I W F) (A : C → Matrix I I F)
    (h2 : (2 : F) ≠ 0) (hA : ∀ c, (A c).transpose = -A c) :
    ∃ B : Finset C, B.card ≤ (Fintype.card W).choose 2 ∧
      ∃ a : C → F, (∀ c ∈ B, a c ≠ 0) ∧
        (∑ c, E.transpose * A c * E) =
          ∑ c ∈ B, (a c)^2 • (E.transpose * A c * E) := by
  classical
  obtain ⟨B, hB, b, hb⟩ := pushed_component_basis E A h2 hA
  have hr (c : C) : ∃ x : F, x ^ 2 = b c :=
    IsAlgClosed.exists_pow_nat_eq (b c) (by decide : 0 < (2 : ℕ))
  choose a ha using hr
  let D := B.filter (fun c => b c ≠ 0)
  refine ⟨D, (Finset.card_le_card (show D ⊆ B from Finset.filter_subset _ _)).trans hB,
    a, ?_, ?_⟩
  · intro c hc hz
    have hne : b c ≠ 0 := (Finset.mem_filter.mp hc).2
    apply hne
    simpa [hz] using (ha c).symm
  · calc
      (∑ c, E.transpose * A c * E) = ∑ c ∈ B, b c • (E.transpose * A c * E) := hb
      _ = ∑ c ∈ D, b c • (E.transpose * A c * E) := by
        symm
        simp only [D, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : b c = 0 <;> simp [hc]
      _ = ∑ c ∈ D, (a c)^2 • (E.transpose * A c * E) := by
        simp only [ha]

end MMN
