/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rank bounds for skew coordinates

Defines the upper-pair coordinate space and proves the finite-dimensional spanning
bounds used to count repair witnesses.
-/

namespace MMN

open scoped BigOperators

/-- An ordered coordinate for the off-diagonal entries of a skew matrix. -/
abbrev UpperPair (ι : Type*) [LT ι] := { p : ι × ι // p.1 < p.2 }

theorem card_upperPair_le (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Fintype.card (UpperPair ι) ≤ (Fintype.card ι).choose 2 := by
  classical
  let f (p : UpperPair ι) : { e : Sym2 ι // ¬ e.IsDiag } :=
    ⟨s(p.1.1, p.1.2), fun h => p.2.ne (Sym2.mk_isDiag_iff.mp h)⟩
  rw [← Sym2.card_subtype_not_diag]
  apply Fintype.card_le_of_injective f
  intro p q h
  rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with hpq | hpq
  · exact Subtype.ext hpq
  · have hp := p.2
    rw [hpq] at hp
    exact (lt_asymm q.2 hp).elim

/-- A finite family of vectors has a spanning subfamily of size at most the dimension of
    the ambient vector space. -/
theorem small_spanning_subfamily {F V Row : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [Fintype Row] (v : Row → V) :
    ∃ B : Finset Row, B.card ≤ Module.finrank F V ∧
      ∀ r, ∃ a : Row → F, ∑ s ∈ B, a s • v s = v r := by
  classical
  let h := linearIndepOn_empty F v
  let hs : (∅ : Set Row) ⊆ Set.univ := Set.empty_subset _
  let S := h.extend hs
  let B := S.toFinset
  have hB : (B : Set Row) = S := Set.coe_toFinset _
  have hind : LinearIndepOn F v (B : Set Row) := hB ▸ h.linearIndepOn_extend hs
  refine ⟨B, ?_, fun r => ?_⟩
  · have hcard := LinearIndependent.fintype_card_le_finrank hind
    let e : (↥B) ≃ (↥(B : Set Row)) :=
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Subtype.ext rfl }
    calc
      B.card = Fintype.card (↥B) := (Fintype.card_coe B).symm
      _ = Fintype.card (↥(B : Set Row)) := Fintype.card_congr e
      _ ≤ Module.finrank F V := hcard
  · apply (Submodule.mem_span_image_finset_iff_exists_fun' (R := F) (v := v)).mp
    rw [hB, h.span_image_extend_eq_span_image hs]
    exact Submodule.subset_span ⟨r, Set.mem_univ _, rfl⟩

/-- A factorization through `D` coordinates gives spanning rows for the sparse row-support
    bound. -/
theorem sparse_factorized_bound {F Row Col D : Type*} [Field F]
    [Fintype Row] [Fintype Col] [Fintype D]
    (M : Row → Col → F) (u : Row → D → F) (v : D → Col → F) (R : ℕ)
    (hfactor : ∀ r c, M r c = ∑ i, u r i * v i c)
    (hrows : ∀ r, (rowSupport M r).card ≤ R)
    (hcols : ∀ c, ∃ r, M r c ≠ 0) :
    Fintype.card Col ≤ Fintype.card D * R := by
  classical
  obtain ⟨B, hB, hspan⟩ := small_spanning_subfamily (F := F) u
  apply sparse_row_bound M B (Fintype.card D) R (by simpa using hB) _ (fun r _ => hrows r) hcols
  intro r
  obtain ⟨a, ha⟩ := hspan r
  refine ⟨a, fun c => ?_⟩
  have ha' (i : D) : u r i = ∑ s ∈ B, a s * u s i := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun w : D → F => w i) ha.symm
  simp only [hfactor]
  simp_rw [ha', Finset.sum_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_comm

end MMN
