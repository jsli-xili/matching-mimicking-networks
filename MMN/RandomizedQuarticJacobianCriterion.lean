/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-! The differential test for algebraic independence used in the specialization
argument. The test is for actual derivations of a characteristic-zero field. -/

namespace MMN.RandomizedQuartic

open MvPolynomial
open scoped BigOperators Matrix

variable {K F I J : Type*} [Field K] [Field F] [Algebra K F]

/-- The coordinate variables remain a transcendence basis after passage
from a multivariate polynomial ring to its fraction field. -/
theorem fraction_variables_transcendenceBasis
    [Algebra (MvPolynomial J K) F] [IsScalarTower K (MvPolynomial J K) F]
    [IsFractionRing (MvPolynomial J K) F] :
    IsTranscendenceBasis K (fun i : J => algebraMap (MvPolynomial J K) F (X i)) := by
  let : Algebra.IsAlgebraic (MvPolynomial J K) F :=
    IsLocalization.isAlgebraic F (nonZeroDivisors (MvPolynomial J K))
  let : FaithfulSMul (MvPolynomial J K) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  exact (IsTranscendenceBasis.mvPolynomial J K).algebraMap_comp

/-- Chain rule for a derivation applied to a multivariate polynomial value. -/
theorem derivation_aeval_mvPolynomial [Fintype I]
    (δ : Derivation K F F) (x : I → F) (p : MvPolynomial I K) :
    δ (aeval x p) = ∑ i, aeval x (pderiv i p) * δ (x i) := by
  classical
  have hX (j : I) :
      ∑ i, aeval x (pderiv i (X j : MvPolynomial I K)) * δ (x i) = δ (x j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [pderiv_X_of_ne hij.symm]
    · simp
  induction p using MvPolynomial.induction_on with
  | C a => simp [δ.map_algebraMap]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    calc
      δ (aeval x (p * X j)) =
          (x j) * (∑ i, aeval x (pderiv i p) * δ (x i)) +
            aeval x p * (∑ i, aeval x (pderiv i (X j)) * δ (x i)) := by
        rw [map_mul, aeval_X, δ.leibniz, hp, hX]
        simp [smul_eq_mul, add_comm]
      _ = ∑ i, aeval x (pderiv i (p * X j)) * δ (x i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [pderiv_mul, map_add, map_mul, aeval_X]
        ring

private theorem pderiv_totalDegree_lt {p : MvPolynomial I K} {i : I}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  have hbound (m : I →₀ ℕ) (hm : m ∈ (pderiv i p).support) :
      m.degree + 1 ≤ p.totalDegree := by
    have hc := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hs : m + Finsupp.single i 1 ∈ p.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have hd : (m + Finsupp.single i 1).degree ≤ p.totalDegree := le_totalDegree hs
    simpa using hd
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h
  have hb := hbound m (mem_support_iff.mpr hm)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    apply Finset.sup_le
    intro d hd
    change d.degree ≤ p.totalDegree - 1
    have := hbound d hd
    omega
  omega

private theorem exists_pderiv_ne_zero [CharZero K] {p : MvPolynomial I K}
    (h : p ≠ C (p.coeff 0)) : ∃ i, pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero (sub_ne_zero.mpr h)
  rw [coeff_sub, coeff_C] at hm
  have hm0 : m ≠ 0 := by
    intro he
    subst m
    simp at hm
  have hc : p.coeff m ≠ 0 := by simpa [Ne.symm hm0] using hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
  have hi0 := Finsupp.mem_support_iff.mp hi
  refine ⟨i, fun he => ?_⟩
  have hn : (pderiv i p).coeff (m - Finsupp.single i 1) ≠ 0 := by
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi0]
    refine mul_ne_zero hc ?_
    let d : I →₀ ℕ := m - Finsupp.single i 1
    have hn : ((d i + 1 : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    simpa only [Nat.cast_add, Nat.cast_one, d] using hn
  exact hn (by simp [he])

/-- Linearly independent differential rows give algebraic independence.
The derivative of a least-degree polynomial relation would give a nonzero
linear dependence of these rows. -/
theorem algebraicIndependent_of_derivation_rows [CharZero K] [Fintype I]
    (δ : J → Derivation K F F) (x : I → F)
    (h : LinearIndependent F (fun i j => δ j (x i))) :
    AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  intro q hq
  by_contra hq0
  let P (n : ℕ) := ∃ p : MvPolynomial I K, p ≠ 0 ∧ aeval x p = 0 ∧ p.totalDegree = n
  have hex : ∃ n, P n := ⟨q.totalDegree, q, hq0, hq, rfl⟩
  obtain ⟨p, hp0, hp, hd⟩ := Nat.find_spec hex
  have hn : p ≠ C (p.coeff 0) := by
    intro he
    have haz := congrArg (aeval x) he
    rw [hp, aeval_C] at haz
    have hc := (algebraMap K F).injective (haz.symm.trans (map_zero _).symm)
    exact hp0 (he.trans (by rw [hc, C_0]))
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero hn
  have hrel : ∑ i, aeval x (pderiv i p) • (fun j => δ j (x i)) = (0 : J → F) := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hp, map_zero] using
      (derivation_aeval_mvPolynomial (δ j) x p).symm
  have hz := (Fintype.linearIndependent_iff.mp h) _ hrel i
  have hle := Nat.find_min' hex ⟨pderiv i p, hi, hz, rfl⟩
  have hlt := pderiv_totalDegree_lt hi
  omega

/-- A nonzero square Jacobian minor certifies the algebraic independence of
its selected responses. -/
theorem algebraicIndependent_of_derivation_det [CharZero K] [Fintype I] [DecidableEq I]
    (δ : I → Derivation K F F) (x : I → F)
    (h : (Matrix.of (fun i j => δ j (x i))).det ≠ 0) :
    AlgebraicIndependent K x :=
  algebraicIndependent_of_derivation_rows δ x (Matrix.linearIndependent_rows_of_det_ne_zero h)

/-- Derivatives of elements algebraic over a generated subfield lie in the
linear span of the derivatives of its generators. -/
theorem derivation_mem_span_of_isAlgebraic [CharZero K]
    {M : Type*} [AddCommGroup M] [Module F M] [Module K M] [IsScalarTower K F M]
    (δ : Derivation K F M) (s : Set F) {a : F}
    (ha : IsAlgebraic (IntermediateField.adjoin K s) a) :
    δ a ∈ Submodule.span F (δ '' s) := by
  let L := Submodule.span F (δ '' s)
  let H : IntermediateField K F :=
    { carrier := {b | δ b ∈ L}
      zero_mem' := by simp [L]
      one_mem' := by simp [L]
      add_mem' := by
        intro x y hx hy
        change δ (x + y) ∈ L
        rw [map_add]
        exact L.add_mem hx hy
      mul_mem' := by
        intro x y hx hy
        change δ (x * y) ∈ L
        rw [δ.leibniz]
        exact L.add_mem (L.smul_mem x hy) (L.smul_mem y hx)
      algebraMap_mem' := by
        intro x
        simp [δ.map_algebraMap]
      inv_mem' := by
        intro x hx
        change δ x⁻¹ ∈ L
        rw [δ.leibniz_inv]
        exact L.smul_mem _ hx }
  let A := IntermediateField.adjoin K s
  have hAH : A ≤ H := IntermediateField.adjoin_le_iff.mpr
    (fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩)
  let p : Polynomial A := minpoly A a
  let c : F := Polynomial.aeval a p.derivative
  let v : M := (((δ.compAlgebraMap A).mapCoeffs p).map F LinearMap.id).eval a
  have hc : c ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero
      (minpoly.irreducible ha.isIntegral).separable (minpoly.aeval A a)
  have hv (q : Polynomial A) :
      (((δ.compAlgebraMap A).mapCoeffs q).map F LinearMap.id).eval a ∈ L := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using L.add_mem hf hg
    | monomial n b =>
      have hb : (δ.compAlgebraMap A) b ∈ L := hAH b.property
      simpa only [Derivation.mapCoeffs_monomial, PolynomialModule.map_single,
        PolynomialModule.eval_single, LinearMap.id_apply] using L.smul_mem (a ^ n) hb
  have hzero : 0 = v + c • δ a := by
    simpa only [p, v, c, minpoly.aeval, map_zero] using δ.apply_aeval_eq a p
  have he : c • δ a = -v := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_comm] using hzero.symm
  have hmem : c • δ a ∈ L := he.symm ▸ L.neg_mem (hv p)
  have hback := L.smul_mem c⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hback

private def familyDerivation (δ : J → Derivation K F F) :
    Derivation K F (J → F) where
  toLinearMap := LinearMap.pi (fun j => (δ j).toLinearMap)
  map_one_eq_zero' := funext (fun j => (δ j).map_one_eq_zero)
  leibniz' x y := funext (fun j => (δ j).leibniz x y)

/-- For a complete family of derivations, independent responses have
independent differential rows. Completeness is certified by a spanning
Jacobian on one finite transcendence basis of the ambient field. -/
theorem derivation_rows_of_algebraicIndependent [CharZero K] [Fintype J]
    (δ : J → Derivation K F F) (z : J → F)
    (hz : IsTranscendenceBasis K z)
    (hspan : Submodule.span F (Set.range (fun i j => δ j (z i))) = ⊤)
    (x : I → F) (hx : AlgebraicIndependent K x) :
    LinearIndependent F (fun i j => δ j (x i)) := by
  classical
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp (ht.lift_cardinalMk_eq hz)
  let : Fintype t := Fintype.ofEquiv J e.symm
  let D := familyDerivation δ
  have hDspan : ⊤ ≤ Submodule.span F (Set.range (fun b : t => D b)) := by
    rw [← hspan]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change D (z i) ∈ Submodule.span F (Set.range (fun b : t => D b))
    have hzi := ht.isAlgebraic_field.1 (z i)
    simpa only [← Set.range_comp, Function.comp_def] using
      derivation_mem_span_of_isAlgebraic D (Set.range (fun b : t => (b : F))) hzi
  have hDind : LinearIndependent F (fun b : t => D b) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hDspan
      ((Fintype.card_congr e).trans (Module.finrank_fintype_fun_eq_card F).symm)
  exact hDind.comp (fun i => ⟨x i, hxt ⟨i, rfl⟩⟩)
    (fun _ _ h => hx.injective (congrArg Subtype.val h))

/-- The rows selected by a nonsingular minor of maximal size span the full
row space. The rank bound can come from exact rank computation. -/
theorem row_span_eq_of_rank_minor {L : Type*} [Finite I] [Fintype J]
    [Fintype L] [DecidableEq L] (A : Matrix I J F) (r : L → I) (c : L → J)
    (hminor : (A.submatrix r c).det ≠ 0) (hrank : A.rank ≤ Fintype.card L) :
    Submodule.span F (Set.range (A.row ∘ r)) = Submodule.span F (Set.range A.row) := by
  classical
  have hind : LinearIndependent F (A.row ∘ r) :=
    LinearIndependent.of_comp (LinearMap.funLeft F F c)
      (show LinearIndependent F (A.submatrix r c).row from
        Matrix.linearIndependent_rows_of_det_ne_zero hminor)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨r i, rfl⟩
  · rw [← A.rank_eq_finrank_span_row, finrank_span_eq_card hind]
    exact hrank

end MMN.RandomizedQuartic
