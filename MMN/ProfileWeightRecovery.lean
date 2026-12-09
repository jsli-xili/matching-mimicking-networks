/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RecoveredCertificate

/-! # Simultaneous weight queries

A single multiplier vector serves the base query and all coordinate
perturbations. A product of leading slices is used only to bound the
probability that a required query fails.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {k n : ℕ}

abbrev EdgeLabel (k n : ℕ) := Sym2 (Vertex k n)

/-- The denominator of the numerical certificate. -/
noncomputable def profileDenominator (G : EdgeListGraph k n) :
    MvPolynomial (EdgeLabel k n) ℤ := (signedVariableMatrix (certificateInternal G)).det

theorem profileDenominator_ne_zero (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    profileDenominator G ≠ 0 := by
  classical
  letI := vertexOrder k n
  intro hz
  have he := congrArg (tutteIntegerPolynomialMap (Vertex k n)) hz
  change tutteIntegerPolynomialMap _ (signedVariableMatrix (certificateInternal G)).det = _ at he
  rw [map_zero, (tutteIntegerPolynomialMap (Vertex k n)).map_det,certificateInternal_eq] at he
  have hm : (((integerTutteMatrix G.toGraph).submatrix (Sum.inr : Fin n → Vertex k n)
      Sum.inr).map (tutteIntegerPolynomialMap _)) =
      (genericTutteMatrix G.toGraph).submatrix Sum.inr Sum.inr := by
    ext1 i j
    exact congrFun (congrFun (integerTutteMatrix_map G.toGraph) (.inr i)) (.inr j)
  change (((integerTutteMatrix G.toGraph).submatrix (Sum.inr : Fin n → Vertex k n)
    Sum.inr).map (tutteIntegerPolynomialMap _)).det = 0 at he
  rw [hm] at he
  exact genericInternal_ne_zero G hG he

/-- The base weight and its two perturbations at each unordered label. -/
def profileQueryWeight (r : ℕ) (w : EdgeLabel k n → ℕ) :
    Option (EdgeLabel k n × Bool) → EdgeLabel k n → ℕ
  | none => w
  | some (e,true) => plusWeight (profileExponentBound k r) w e
  | some (e,false) => minusWeight (profileExponentBound k r) w e

/-- Every required numerator and denominator leading evaluation is nonzero. -/
def ProfileQueriesGood (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (y : EdgeLabel k n → ℤ) : Prop :=
  ∀ j : Option (EdgeLabel k n × Bool),
    let z := profileQueryWeight P.size w j
    leadingBlock (profileDenominator G) z y (polynomialWeightOrder z (profileDenominator G)) ≠ 0 ∧
      leadingBlock (profilePolynomial G P) z y (polynomialWeightOrder z (profilePolynomial G P)) ≠ 0

private noncomputable def queryLeadingProduct (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (j : Option (EdgeLabel k n × Bool)) :
    MvPolynomial (EdgeLabel k n) ℤ :=
  let z := profileQueryWeight P.size w j
  leadingPolynomial (profileDenominator G) z (polynomialWeightOrder z (profileDenominator G)) *
    leadingPolynomial (profilePolynomial G P) z (polynomialWeightOrder z (profilePolynomial G P))

private theorem orderLeading_ne_zero (Q : MvPolynomial (EdgeLabel k n) ℤ)
    (hQ : Q ≠ 0) (w : EdgeLabel k n → ℕ) :
    leadingPolynomial Q w (polynomialWeightOrder w Q) ≠ 0 := by
  obtain ⟨a,ha,hm⟩ := (polynomialWeightOrder_spec w Q hQ).1
  rw [exponentWeight_eq_monomialWeight] at hm
  exact leadingPolynomial_ne_zero Q w _ a (MvPolynomial.mem_support_iff.mpr ha) hm

private noncomputable def allQueryProduct (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) : MvPolynomial (EdgeLabel k n) ℤ :=
  ∏ j : Option (EdgeLabel k n × Bool), queryLeadingProduct G P w j

private theorem allQueryProduct_ne_zero (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0) :
    allQueryProduct G P w ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact mul_ne_zero (orderLeading_ne_zero _ hD _) (orderLeading_ne_zero _ hP _)

private theorem allQueryProduct_degree (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) :
    (allQueryProduct G P w).totalDegree ≤
      (1+2*Fintype.card (EdgeLabel k n))*(n+P.size*(2*n+1)) := by
  classical
  unfold allQueryProduct
  calc
    _ ≤ ∑ j : Option (EdgeLabel k n × Bool), (queryLeadingProduct G P w j).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Option (EdgeLabel k n × Bool), (n+P.size*(2*n+1)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold queryLeadingProduct
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((leadingPolynomial_degree _ _ _).trans (signedDet_bounds _).1)
          ((leadingPolynomial_degree _ _ _).trans (profilePolynomial_degree G P)))
    _ = _ := by simp [Nat.add_comm,Nat.mul_comm]

private theorem allQueryProduct_good (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (y : EdgeLabel k n → ℤ)
    (h : MvPolynomial.eval y (allQueryProduct G P w) ≠ 0) : ProfileQueriesGood G P w y := by
  classical
  unfold allQueryProduct at h
  rw [map_prod] at h
  intro j
  have hj : MvPolynomial.eval y (queryLeadingProduct G P w j) ≠ 0 := by
    intro hz
    exact h (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  unfold queryLeadingProduct at hj
  rw [map_mul,leadingPolynomial_eval,leadingPolynomial_eval] at hj
  exact ⟨left_ne_zero_of_mul hj,right_ne_zero_of_mul hj⟩

noncomputable def queryFailureDraws (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (width : ℕ) : Finset (Seed (((k+n)*(k+n))*width)) := by
  classical
  exact Finset.univ.filter fun tape => ¬ ProfileQueriesGood G P w (drawEdges k n width tape)

/-- One draw protects all numerical weight queries for a fixed base weight.
The degree bound includes both leading polynomials at every perturbation. -/
theorem queryFailureDraws_bound (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : EdgeLabel k n → ℕ) (width : ℕ)
    (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0) :
    (queryFailureDraws G P w width).card * 2^width ≤
      ((1+2*Fintype.card (EdgeLabel k n))*(n+P.size*(2*n+1))) *
        Fintype.card (Seed (((k+n)*(k+n))*width)) := by
  classical
  let Q := allQueryProduct G P w
  let Z := Finset.univ.filter (fun tape : Seed (((k+n)*(k+n))*width) =>
    MvPolynomial.eval (drawEdges k n width tape) Q = 0)
  have hs : queryFailureDraws G P w width ⊆ Z := by
    intro tape ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    exact (Finset.mem_filter.mp ht).2 (allQueryProduct_good G P w _ hn)
  have h := dyadic_indexed_bad_count (width := width) (edgeLabelIndex k n) Q
    (allQueryProduct_ne_zero G P w hD hP)
  change Z.card * 2^width ≤ _ at h
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
    (h.trans (Nat.mul_le_mul_right _ (allQueryProduct_degree G P w)))

/-- On the common good event, the actual integer queries give the order of
the cleared certificate. -/
theorem profileQueries_exact (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (w : EdgeLabel k n → ℕ) (y : EdgeLabel k n → ℤ)
    (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hQ : Q ≠ 0) (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0)
    (hid : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P)
    (hgood : ProfileQueriesGood G P w y) (j : Option (EdgeLabel k n × Bool)) :
    let z := profileQueryWeight P.size w j
    profileWeightQuery G P z y S = some (polynomialWeightOrder z Q) := by
  exact profileWeightQuery_correct G P Q _ y S hS hy hQ hD hP hid (hgood j).1 (hgood j).2

/-- A successful recovery, on the good multiplier event, supplies actual
symmetric graph weights and a support exponent of the selected certificate.
The recovered exponent may be used for the tight-cut argument. -/
theorem recoverProfile_spec (G : EdgeListGraph k n) (x : EdgeLabel k n → ℤ)
    (hG : Feasible G.toGraph ∅) (P : CertificateProfile G) (hP : selectCertificateProfile G x = some P)
    (w : EdgeLabel k n → ℕ) (hw : ∀ e, 0 < w e)
    (y : EdgeLabel k n → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hgood : ProfileQueriesGood G P w y) (f : EdgeLabel k n → ℕ)
    (hf : recoverProfile G P w y S = some f) :
    letI := vertexOrder k n
    ∃ Q : MvPolynomial (EdgeLabel k n) ℤ, ∃ a : EdgeLabel k n →₀ ℕ,
      Q ≠ 0 ∧ profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P ∧
      a ∈ Q.support ∧ (∀ e, f e = a e) ∧ CertificateWeights G P.size (exponentEdgeWeights f) := by
  classical
  letI := vertexOrder k n
  obtain ⟨Q,hQ,hid,hi,ht,hs⟩ := selectedCertificate_exists G x hG P hP
  have hp : profilePolynomial G P ≠ 0 := by
    intro hz
    exact selectCertificateProfile_nonzero G x P hP (by rw [hz,map_zero])
  have h := profileQueries_exact G P Q w y S hS hy hQ (profileDenominator_ne_zero G hG) hp hid hgood
  obtain ⟨a,ha,he⟩ := recoverExponent_sound Q hQ (fun z => profileWeightQuery G P z y S)
    (profileExponentBound k P.size) w hw (certificateLabels k n) mem_certificateLabels
    (h none) (fun e => h (some (e,true))) (fun e => h (some (e,false))) f hf
  have hfw : exponentEdgeWeights f = exponentEdgeWeights a := by
    funext u v
    exact he s(u,v)
  refine ⟨Q,a,hQ,hid,ha,he,?_⟩
  rw [hfw]
  exact certificateWeights_of_support G P Q a ha hi ht hs

/-- For the integral certificate selected by the numerical profile, the
isolation bound applies with the explicit incidence-based exponent cap.
This certificate and its support occur only in the proof. -/
theorem selectedCertificate_isolation (G : EdgeListGraph k n) (x : EdgeLabel k n → ℤ)
    (hG : Feasible G.toGraph ∅) (P : CertificateProfile G) (hP : selectCertificateProfile G x = some P)
    (q : ℕ) :
    ∃ Q : MvPolynomial (EdgeLabel k n) ℤ,
      Q ≠ 0 ∧ profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P ∧
      (∀ a ∈ Q.support, ∀ e, a e ≤ profileExponentBound k P.size) ∧
      (uniqueMinimumFailures Q.support (fun a e => a e) q).card*q ≤
        Fintype.card (EdgeLabel k n → Fin q)*(Fintype.card (EdgeLabel k n)*profileExponentBound k P.size) := by
  classical
  letI := vertexOrder k n
  obtain ⟨Q,hQ,hid,hi,ht,hs⟩ := selectedCertificate_exists G x hG P hP
  have hb (a : EdgeLabel k n →₀ ℕ) (ha : a ∈ Q.support) (e : EdgeLabel k n) :
      a e ≤ profileExponentBound k P.size :=
    support_exponent_le G P.size a (certificateWeights_of_support G P Q a ha hi ht hs) e
  exact ⟨Q,hQ,hid,hb,polynomial_isolation_bad_count Q q _ hQ hb⟩

/-- The good multiplier event and a unique minimum of the certificate
support suffice for successful execution of the recovery routine. -/
theorem recoverProfile_of_isolated (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (w : EdgeLabel k n → ℕ) (hw : ∀ e, 0 < w e)
    (y : EdgeLabel k n → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hQ : Q ≠ 0) (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0)
    (hid : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P)
    (hgood : ProfileQueriesGood G P w y)
    (a : EdgeLabel k n →₀ ℕ) (ha : a ∈ Q.support)
    (hu : ∀ b ∈ Q.support, b ≠ a → monomialWeight w a < monomialWeight w b)
    (hbound : ∀ b ∈ Q.support, ∀ e, b e ≤ profileExponentBound k P.size) :
    recoverProfile G P w y S = some (fun e => a e) := by
  have h := profileQueries_exact G P Q w y S hS hy hQ hD hP hid hgood
  exact recoverExponent_complete Q hQ (fun z => profileWeightQuery G P z y S)
    (profileExponentBound k P.size) w hw (certificateLabels k n) mem_certificateLabels
    a ha hu hbound (h none) (fun e => h (some (e,true))) (fun e => h (some (e,false)))

end MMN.RandomizedQuartic
