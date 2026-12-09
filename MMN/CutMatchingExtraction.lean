/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutPolynomialOrder
import MMN.WeightedTutte

/-! # From a cut-degree-two coefficient to a single-crossing matching -/
namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix

variable {V : Type*} [LinearOrder V] [Fintype V] [Fintype (Sym2 V)]

theorem exponentWeight_eq_multiplicity (w : Sym2 V → ℕ) (a : Sym2 V →₀ ℕ) :
    exponentWeight w a = edgeMultiplicityWeight w a := by
  classical
  unfold exponentWeight edgeMultiplicityWeight Finsupp.sum
  exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by
    simp only [Finsupp.notMem_support_iff.mp he, mul_zero])

/-- Integral coefficients may be compared using the baseline rational
Tutte determinant. -/
theorem integer_tutte_coeff_ne_zero (G : SimpleGraph V) (D : MvPolynomial (Sym2 V) ℤ)
    (hmap : MvPolynomial.map (Int.castRingHom ℚ) D = (tutteMatrix G).det)
    (a : Sym2 V →₀ ℕ) : D.coeff a ≠ 0 ↔ (tutteMatrix G).det.coeff a ≠ 0 := by
  rw [← hmap,MvPolynomial.coeff_map]
  change D.coeff a ≠ 0 ↔ ((D.coeff a : ℤ) : ℚ) ≠ 0
  exact_mod_cast Iff.rfl

/-- A nonzero degree-two slice yields a matching of cut weight one, by
splitting its exponent into two perfect matchings. No Pfaffian or weighted
optimization is needed in this logical extraction step. -/
theorem singleCrossing_of_cutSlice (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (D : MvPolynomial (Sym2 V) ℤ)
    (hmap : MvPolynomial.map (Int.castRingHom ℚ) D = (tutteMatrix G).det)
    (hmin : ∀ M : G.Subgraph, M.IsPerfectMatching → 1 ≤ edgeMultiplicityWeight w (matchingMultiplicity M))
    (h : weightSlice w 2 D ≠ 0) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ edgeMultiplicityWeight w (matchingMultiplicity M) = 1 := by
  obtain ⟨a,ha,hw⟩ := (weightSlice_ne_zero_iff w 2 D).mp h
  obtain ⟨M,N,hM,hN,hab⟩ := coefficient_two_matchings G a
    ((integer_tutte_coeff_ne_zero G D hmap a).mp ha)
  rw [exponentWeight_eq_multiplicity] at hw
  have he : edgeMultiplicityWeight w a = edgeMultiplicityWeight w (matchingMultiplicity M) +
      edgeMultiplicityWeight w (matchingMultiplicity N) := by
    unfold edgeMultiplicityWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add,← hab]
  have hm := hmin M hM
  have hn := hmin N hN
  exact ⟨M,hM,by omega⟩

end MMN.RandomizedQuartic
