/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.TutteMatrix
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Incidence degrees of Tutte determinants

Each variable is weighted by its incidence with a vertex. In a determinant
term the row and column indexing the vertex each contribute one incidence.
The logarithmic derivative acts diagonally on monomials and preserves this
grading.
-/

namespace MMN

open scoped BigOperators
open MvPolynomial

section Polynomial

variable {E R : Type*} [CommRing R]

theorem coeff_logDerivative (f : MvPolynomial E R) (e : E) (a : E →₀ ℕ) :
    (X e * pderiv e f).coeff a = a e • f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp [mul_add, hf, hg, smul_add]
  | monomial b c =>
    rw [X_mul_pderiv_monomial, coeff_smul]
    by_cases h : b = a
    · subst b
      simp
    · simp [coeff_monomial, h]

/-- Logarithmic differentiation changes coefficients within a fixed degree. -/
theorem IsWeightedHomogeneous.logDerivative {w : E → ℕ} {f : MvPolynomial E R} {n : ℕ}
    (h : f.IsWeightedHomogeneous w n) (e : E) :
    (X e * pderiv e f).IsWeightedHomogeneous w n := by
  intro a ha
  rw [coeff_logDerivative] at ha
  exact h (fun hz => ha (by rw [hz, smul_zero]))

/-- In characteristic zero the weighted Euler identity also forces homogeneity. -/
theorem isWeightedHomogeneous_of_euler [Fintype E] [IsDomain R] [CharZero R]
    (w : E → ℕ) (f : MvPolynomial E R) (n : ℕ)
    (h : ∑ e : E, w e • (X e * pderiv e f) = n • f) :
    f.IsWeightedHomogeneous w n := by
  intro a ha
  have hc := congrArg (fun p : MvPolynomial E R => p.coeff a) h
  simp only [coeff_sum, coeff_smul, coeff_logDerivative, smul_smul, ← Finset.sum_smul] at hc
  rw [Finsupp.weight_eq_sum]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum] at hc ⊢
  have he := mul_right_cancel₀ ha hc
  change (∑ e : E, a e * w e) = n
  simp_rw [mul_comm (a _) (w _)]
  exact_mod_cast he

end Polynomial

section Determinant

variable {E R A : Type*} [CommRing R] [Fintype A] [DecidableEq A]

/-- Row and column weights add along any term of the determinant expansion. -/
theorem det_isWeightedHomogeneous (w : E → ℕ) (a b : A → ℕ)
    (M : Matrix A A (MvPolynomial E R))
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (a i + b j)) :
    M.det.IsWeightedHomogeneous w ((∑ i, a i) + ∑ i, b i) := by
  classical
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro σ _
  have hprod := IsWeightedHomogeneous.prod Finset.univ
    (fun i => M (σ i) i) (fun i => a (σ i) + b i) (fun i _ => h (σ i) i)
  rw [Finset.sum_add_distrib, Equiv.sum_comp] at hprod
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · simpa [hsign] using hprod
  · simpa [hsign, Units.smul_def] using hprod.neg

end Determinant

section Tutte

variable {V : Type*} [LinearOrder V]

/-- Give each endpoint at the chosen vertex one unit of weight. -/
def incidenceWeight (v : V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => (if x = v then 1 else 0) + (if y = v then 1 else 0),
    fun _ _ => Nat.add_comm _ _⟩

end Tutte
end MMN
