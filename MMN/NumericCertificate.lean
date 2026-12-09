/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CertifiedReduction
import MMN.RankProfile
import MMN.TutteCertificate

/-! # Evaluation of a selected Tutte certificate

The numerator matrix is evaluated by dual integer determinants. Its rank
can be determined without expanding the polynomial entries. The same row
and edge labels then specify the determinants used in weight queries.
-/

namespace MMN.RandomizedQuartic
open Matrix MvPolynomial EdgeListGraph
open scoped BigOperators

variable {k n : ℕ}

-- Match the entrywise map syntax used by the executable certificate.
private theorem certificate_det_map_entries {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    (A.map f).det = f A.det := (f.map_det A).symm

/-- The entry label uses the same vertex order as principal matching queries. -/
def edgeListSignedEntry (G : EdgeListGraph k n) (a b : Vertex k n) :
    VariableEntry (Sym2 (Vertex k n)) :=
  letI ord : LinearOrder (Vertex k n) := vertexOrder k n
  letI : LT (Vertex k n) := ord.toLT
  letI : DecidableLT (Vertex k n) := ord.toDecidableLT
  if G.adjacent a b = true then some (decide (a < b),s(a,b)) else none

def certificateInternal (G : EdgeListGraph k n) :
    Matrix (Fin n) (Fin n) (VariableEntry (Sym2 (Vertex k n))) :=
  fun i j => edgeListSignedEntry G (.inr i) (.inr j)

/-- The extra row and column may use different terminals. -/
def certificateBorder (G : EdgeListGraph k n) (q : UpperPair (Fin k)) :
    Matrix (Fin (n+1)) (Fin (n+1)) (VariableEntry (Sym2 (Vertex k n))) :=
  fun i j => edgeListSignedEntry G
    (Sum.elim Sum.inr (fun _ => Sum.inl q.val.1) ((borderEquiv n).symm i))
    (Sum.elim Sum.inr (fun _ => Sum.inl q.val.2) ((borderEquiv n).symm j))

private theorem signedEntry_polynomial (G : EdgeListGraph k n) {m : ℕ}
    (B : Matrix (Fin m) (Fin m) (VariableEntry (Sym2 (Vertex k n))))
    (i j : Fin m) (a b : Vertex k n) (h : B i j = edgeListSignedEntry G a b) :
    letI := vertexOrder k n
    signedVariableMatrix B i j = integerTutteMatrix G.toGraph a b := by
  classical
  letI ord : LinearOrder (Vertex k n) := vertexOrder k n
  letI : LT (Vertex k n) := ord.toLT
  by_cases ha : G.toGraph.Adj a b <;> by_cases hlt : a < b <;>
    simp [signedVariableMatrix,h,edgeListSignedEntry,integerTutteMatrix,ha,hlt,
      EdgeListGraph.adjacent_eq_true]

theorem certificateInternal_eq (G : EdgeListGraph k n) :
    letI := vertexOrder k n
    signedVariableMatrix (certificateInternal G) =
      (integerTutteMatrix G.toGraph).submatrix Sum.inr Sum.inr := by
  letI := vertexOrder k n
  ext1 i j
  rw [Matrix.submatrix_apply]
  exact signedEntry_polynomial G (certificateInternal G) i j (.inr i) (.inr j) rfl

private theorem integerTutte_skew {V : Type*} [LinearOrder V] (G : SimpleGraph V) (a b : V) :
    integerTutteMatrix G a b = -integerTutteMatrix G b a := by
  apply tutteIntegerPolynomialMap_injective V
  have hm := integerTutteMatrix_map G
  have h₁ := congrFun (congrFun hm a) b
  have h₂ := congrFun (congrFun hm b) a
  change tutteIntegerPolynomialMap V (integerTutteMatrix G a b) = _ at h₁
  change tutteIntegerPolynomialMap V (integerTutteMatrix G b a) = _ at h₂
  rw [map_neg,h₁,h₂]
  exact congrFun (congrFun (genericTutteMatrix_transpose G) b) a

theorem certificateBorder_det (G : EdgeListGraph k n) (q : UpperPair (Fin k)) :
    letI := vertexOrder k n
    let A := integerTutteMatrix G.toGraph
    (signedVariableMatrix (certificateBorder G q)).det =
      borderedNumerator (A.submatrix Sum.inr Sum.inr) (A.submatrix Sum.inr Sum.inl)
        (A.submatrix Sum.inl Sum.inl) q.val.1 q.val.2 := by
  letI := vertexOrder k n
  let A := integerTutteMatrix G.toGraph
  let J := A.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr
  let C := A.submatrix (Sum.inr : Fin n → Vertex k n) (Sum.inl : Fin k → Vertex k n)
  let D := A.submatrix (Sum.inl : Fin k → Vertex k n) Sum.inl
  have he : (signedVariableMatrix (certificateBorder G q)).submatrix (borderEquiv n) (borderEquiv n) =
      borderedMatrix J C D q.val.1 q.val.2 := by
    have hentry (i j : Fin n ⊕ Unit) :
        ((signedVariableMatrix (certificateBorder G q)).submatrix (borderEquiv n) (borderEquiv n)) i j =
          A (Sum.elim Sum.inr (fun _ => Sum.inl q.val.1) i)
            (Sum.elim Sum.inr (fun _ => Sum.inl q.val.2) j) := by
      simp only [A, Matrix.submatrix_apply]
      apply signedEntry_polynomial
      simp only [certificateBorder, Equiv.symm_apply_apply]
    ext1 i j
    rcases i with i|i <;> rcases j with j|j
    · exact hentry (.inl i) (.inl j)
    · exact hentry (.inl i) (.inr j)
    · exact (hentry (.inr i) (.inl j)).trans (integerTutte_skew G.toGraph _ _)
    · exact hentry (.inr i) (.inr j)
  change _ = (borderedMatrix J C D q.val.1 q.val.2).det
  rw [← he,Matrix.det_submatrix_equiv_self]

/-- Only actual, positively oriented edges are used as derivative directions. -/
def orientedEdgeTest (G : EdgeListGraph k n) (e : Vertex k n × Vertex k n) : Bool :=
  letI ord : LinearOrder (Vertex k n) := vertexOrder k n
  letI : LT (Vertex k n) := ord.toLT
  letI : DecidableLT (Vertex k n) := ord.toDecidableLT
  G.adjacent e.1 e.2 && decide (e.1 < e.2)

abbrev OrientedEdge (G : EdgeListGraph k n) :=
  {e : Vertex k n × Vertex k n // orientedEdgeTest G e = true}

def orientedEdgeLabel {G : EdgeListGraph k n} (e : OrientedEdge G) : Sym2 (Vertex k n) :=
  s(e.val.1,e.val.2)

theorem orientedEdge_adj {G : EdgeListGraph k n} (e : OrientedEdge G) :
    G.toGraph.Adj e.val.1 e.val.2 := by
  letI := vertexOrder k n
  have h := e.property
  simp only [orientedEdgeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (EdgeListGraph.adjacent_eq_true G _ _).mp h.1

theorem orientedEdge_lt {G : EdgeListGraph k n} (e : OrientedEdge G) :
    letI ord : LinearOrder (Vertex k n) := vertexOrder k n
    letI : LT (Vertex k n) := ord.toLT
    e.val.1 < e.val.2 := by
  letI ord : LinearOrder (Vertex k n) := vertexOrder k n
  letI : LT (Vertex k n) := ord.toLT
  have h := e.property
  simp only [orientedEdgeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

private def orientedEdgeOrder (G : EdgeListGraph k n) : LinearOrder (OrientedEdge G) :=
  LinearOrder.lift' (fun e : OrientedEdge G =>
    finProdFinEquiv ((finSumFinEquiv : Vertex k n ≃ Fin (k+n)) e.val.1,
      (finSumFinEquiv : Vertex k n ≃ Fin (k+n)) e.val.2)) (by
    intro a b h
    have he := finProdFinEquiv.injective h
    exact Subtype.ext (Prod.ext (finSumFinEquiv.injective (congrArg Prod.fst he))
      (finSumFinEquiv.injective (congrArg Prod.snd he))))

def orientedEdgeList (G : EdgeListGraph k n) : List (OrientedEdge G) :=
  letI ord : LinearOrder (OrientedEdge G) := orientedEdgeOrder G
  letI : LE (OrientedEdge G) := ord.toLE
  (Finset.univ : Finset (OrientedEdge G)).sort (fun a b => a ≤ b)

theorem mem_orientedEdgeList (G : EdgeListGraph k n) (e : OrientedEdge G) :
    e ∈ orientedEdgeList G := by
  letI := orientedEdgeOrder G
  simp [orientedEdgeList]

/-- Polynomial specification of the cleared Jacobian entries. -/
noncomputable def certificateMatrix (G : EdgeListGraph k n) :
    Matrix (UpperPair (Fin k)) (OrientedEdge G) (MvPolynomial (Sym2 (Vertex k n)) ℤ) :=
  fun q e =>
    let d := (signedVariableMatrix (certificateInternal G)).det
    let h := (signedVariableMatrix (certificateBorder G q)).det
    d * logPolynomialDerivative (orientedEdgeLabel e) h -
      h * logPolynomialDerivative (orientedEdgeLabel e) d

/-- The polynomial matrix is never constructed by the executable path. -/
def evaluateCertificateMatrix (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    Matrix (UpperPair (Fin k)) (OrientedEdge G) ℤ :=
  fun q e => evaluatedNumeratorEntry
    (evaluatedDerivativeDet x (orientedEdgeLabel e) (certificateInternal G))
    (evaluatedDerivativeDet x (orientedEdgeLabel e) (certificateBorder G q))

theorem evaluateCertificateMatrix_eq (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    evaluateCertificateMatrix G x = (certificateMatrix G).map (MvPolynomial.eval x) := by
  ext q e
  change evaluatedNumeratorEntry _ _ = _
  rw [evaluatedDerivativeDet_eq,evaluatedDerivativeDet_eq]
  exact evaluatedNumeratorEntry_spec x (orientedEdgeLabel e) _ _

abbrev CertificateProfile (G : EdgeListGraph k n) := RankProfile (UpperPair (Fin k)) (OrientedEdge G)

noncomputable def profilePolynomial (G : EdgeListGraph k n) (P : CertificateProfile G) :
    MvPolynomial (Sym2 (Vertex k n)) ℤ := (P.minor (certificateMatrix G)).det

theorem profilePolynomial_eq (G : EdgeListGraph k n) (P : CertificateProfile G) :
    profilePolynomial G P = numeratorFromBorders (certificateInternal G)
      (certificateBorder G ∘ P.rows) (orientedEdgeLabel ∘ P.cols) := rfl

theorem profilePolynomial_degree (G : EdgeListGraph k n) (P : CertificateProfile G) :
    (profilePolynomial G P).totalDegree ≤ P.size*(2*n+1) := by
  rw [profilePolynomial_eq]
  exact (numeratorFromBorders_bounds _ _ _).1

/-- The chosen minor provides exactly the labels for the isolation queries. -/
def profileWeightQuery (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : Sym2 (Vertex k n) → ℕ) (y : Sym2 (Vertex k n) → ℤ) (S : ℕ) : Option ℕ :=
  queryCertificateWeight (certificateInternal G) (certificateBorder G ∘ P.rows)
    (orientedEdgeLabel ∘ P.cols) (k-1) w y S

theorem profileMinor_eval (G : EdgeListGraph k n) (P : CertificateProfile G)
    (x : Sym2 (Vertex k n) → ℤ) :
    (P.minor (evaluateCertificateMatrix G x)).det = MvPolynomial.eval x (profilePolynomial G P) := by
  rw [evaluateCertificateMatrix_eq,profilePolynomial,RankProfile.minor_map, certificate_det_map_entries]

/-- The actual finite rank search uses only a polynomial number of one-step
minor tests, with the dimension of the skew coordinate space as its fuel. -/
def selectCertificateProfile (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    Option (CertificateProfile G) :=
  RankProfile.search (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G)
    (Fintype.card (UpperPair (Fin k))) RankProfile.empty

theorem selectCertificateProfile_exists (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    ∃ P, selectCertificateProfile G x = some P := by
  let M := evaluateCertificateMatrix G x
  unfold selectCertificateProfile
  apply RankProfile.search_exists M _ _ (Fintype.card (UpperPair (Fin k))) _ _
  · simp [RankProfile.empty,RankProfile.minor]
  · intro P hn
    have h := Matrix.rank_submatrix_le M P.rows P.cols
    change (P.minor M).rank ≤ M.rank at h
    rw [Matrix.rank_of_det_ne_zero hn] at h
    exact (by simpa using h : P.size ≤ M.rank).trans (Matrix.rank_le_card_height M)
  · simp [RankProfile.empty]

theorem selectCertificateProfile_nonzero (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ)
    (P : CertificateProfile G) (h : selectCertificateProfile G x = some P) :
    MvPolynomial.eval x (profilePolynomial G P) ≠ 0 := by
  rw [← profileMinor_eval]
  exact (RankProfile.search_spec _ _ _ _ _ P (by simp [RankProfile.empty,RankProfile.minor]) h).1

/-- The selected minor is maximal in the evaluated matrix over the rationals. -/
theorem selectCertificateProfile_rank (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ)
    (P : CertificateProfile G) (h : selectCertificateProfile G x = some P) :
    ((evaluateCertificateMatrix G x).map (Int.castRingHom ℚ)).rank = P.size := by
  let M := evaluateCertificateMatrix G x
  let f := Int.castRingHom ℚ
  have hs := RankProfile.search_spec M (upperPairList k) (orientedEdgeList G) _
    RankProfile.empty P (by simp [RankProfile.empty,RankProfile.minor]) h
  apply RankProfile.maximal_rank
  · rw [RankProfile.minor_map,certificate_det_map_entries]
    exact fun hz => hs.1 (Int.cast_injective (hz.trans (map_zero f).symm))
  · intro a b
    rw [RankProfile.minor_map,certificate_det_map_entries]
    have ha : a ∈ upperPairList k := by exact mem_upperPairList _
    rw [RankProfile.next_none M _ _ P hs.2 a b ha (mem_orientedEdgeList G b),map_zero]

noncomputable def genericCertificateMatrix (G : EdgeListGraph k n) :
    Matrix (UpperPair (Fin k)) (OrientedEdge G) (TutteField (Vertex k n)) :=
  (certificateMatrix G).map (tutteIntegerPolynomialMap _)

theorem genericProfileMinor (G : EdgeListGraph k n) (P : CertificateProfile G) :
    (P.minor (genericCertificateMatrix G)).det =
      tutteIntegerPolynomialMap _ (profilePolynomial G P) := by
  rw [genericCertificateMatrix,RankProfile.minor_map,profilePolynomial,
    certificate_det_map_entries]

/-- The generic full minor supplies the rank analysis, while the algorithm
selects its certificate using integer evaluations. -/
theorem exists_genericProfile (G : EdgeListGraph k n) :
    ∃ P : CertificateProfile G, profilePolynomial G P ≠ 0 ∧
      (genericCertificateMatrix G).rank = P.size := by
  classical
  let M := genericCertificateMatrix G
  let cap := Fintype.card (UpperPair (Fin k))
  have he : (RankProfile.empty.minor M).det ≠ 0 := by
    simp [RankProfile.empty,RankProfile.minor]
  have hc (P : CertificateProfile G) (hn : (P.minor M).det ≠ 0) : P.size ≤ cap := by
    have h := Matrix.rank_submatrix_le M P.rows P.cols
    change (P.minor M).rank ≤ M.rank at h
    rw [Matrix.rank_of_det_ne_zero hn] at h
    exact (by simpa using h : P.size ≤ M.rank).trans (Matrix.rank_le_card_height M)
  obtain ⟨P,hP⟩ := RankProfile.search_exists M (upperPairList k) (orientedEdgeList G)
    cap cap RankProfile.empty he hc (by simp [RankProfile.empty])
  have hs := RankProfile.search_spec M (upperPairList k) (orientedEdgeList G) cap
    RankProfile.empty P he hP
  refine ⟨P,?_,RankProfile.maximal_rank M P hs.1 ?_⟩
  · intro hz
    apply hs.1
    change (P.minor (genericCertificateMatrix G)).det = 0
    rw [genericProfileMinor,hz,map_zero]
  · intro a b
    exact RankProfile.next_none M _ _ P hs.2 a b (by exact mem_upperPairList _)
      (mem_orientedEdgeList G b)

/-- If one generic maximal minor survives, every successful numerical rank
profile has the generic rank. Numerical nonvanishing never overestimates it. -/
theorem selectCertificateProfile_preserves_rank (G : EdgeListGraph k n)
    (x : Sym2 (Vertex k n) → ℤ) (P Q : CertificateProfile G)
    (hP : (genericCertificateMatrix G).rank = P.size)
    (hx : MvPolynomial.eval x (profilePolynomial G P) ≠ 0)
    (hQ : selectCertificateProfile G x = some Q) :
    (genericCertificateMatrix G).rank = Q.size := by
  let M := (evaluateCertificateMatrix G x).map (Int.castRingHom ℚ)
  have hQr : M.rank = Q.size := selectCertificateProfile_rank G x Q hQ
  have hpn : (P.minor M).det ≠ 0 := by
    change (P.minor ((evaluateCertificateMatrix G x).map (Int.castRingHom ℚ))).det ≠ 0
    rw [RankProfile.minor_map,certificate_det_map_entries,profileMinor_eval]
    exact fun hz => hx (Int.cast_injective (hz.trans (map_zero (Int.castRingHom ℚ)).symm))
  have hl := Matrix.rank_submatrix_le M P.rows P.cols
  change (P.minor M).rank ≤ M.rank at hl
  rw [Matrix.rank_of_det_ne_zero hpn,hQr] at hl
  have hqn : profilePolynomial G Q ≠ 0 := by
    intro hz
    exact selectCertificateProfile_nonzero G x Q hQ (by rw [hz,map_zero])
  have hqg : (Q.minor (genericCertificateMatrix G)).det ≠ 0 := by
    rw [genericProfileMinor]
    exact fun hz => hqn (tutteIntegerPolynomialMap_injective _
      (hz.trans (map_zero (tutteIntegerPolynomialMap _)).symm))
  have hu := Matrix.rank_submatrix_le (genericCertificateMatrix G) Q.rows Q.cols
  change (Q.minor (genericCertificateMatrix G)).rank ≤ _ at hu
  rw [Matrix.rank_of_det_ne_zero hqg,hP] at hu
  rw [hP]
  exact le_antisymm (by simpa using hl) (by simpa using hu)

noncomputable def rankFailureDraws (G : EdgeListGraph k n) (width : ℕ) :
    Finset (Seed (((k+n)*(k+n))*width)) := by
  classical
  exact Finset.univ.filter (fun tape => ¬ ∃ P : CertificateProfile G,
    selectCertificateProfile G (drawEdges k n width tape) = some P ∧
      (genericCertificateMatrix G).rank = P.size)

/-- A single generic maximal minor bounds failure of the numerical rank
search. Its degree is polynomial in the input order and terminal count. -/
theorem rankFailureDraws_bound (G : EdgeListGraph k n) (width : ℕ) :
    (rankFailureDraws G width).card * 2^width ≤
      (k.choose 2*(2*n+1)) * Fintype.card (Seed (((k+n)*(k+n))*width)) := by
  classical
  obtain ⟨P,hn,hr⟩ := exists_genericProfile G
  let Z := Finset.univ.filter (fun tape : Seed (((k+n)*(k+n))*width) =>
    MvPolynomial.eval (drawEdges k n width tape) (profilePolynomial G P) = 0)
  have hs : rankFailureDraws G width ⊆ Z := by
    intro tape ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hx
    obtain ⟨Q,hQ⟩ := selectCertificateProfile_exists G (drawEdges k n width tape)
    exact (Finset.mem_filter.mp ht).2 ⟨Q,hQ,
      selectCertificateProfile_preserves_rank G _ P Q hr hx hQ⟩
  have h := dyadic_indexed_bad_count (width := width) (edgeLabelIndex k n)
    (profilePolynomial G P) hn
  change Z.card * 2^width ≤ _ at h
  have hc : P.size ≤ k.choose 2 := by
    rw [← hr]
    exact (Matrix.rank_le_card_height _).trans (by simpa using card_upperPair_le (Fin k))
  have hd := (profilePolynomial_degree G P).trans (Nat.mul_le_mul_right (2*n+1) hc)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
    (h.trans (Nat.mul_le_mul_right _ hd))

/-- Correctness of the concrete valuation query once a cleared polynomial
for the selected profile has been obtained. -/
theorem profileWeightQuery_correct (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (Sym2 (Vertex k n)) ℤ) (w : Sym2 (Vertex k n) → ℕ)
    (y : Sym2 (Vertex k n) → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hQ : Q ≠ 0) (hD : (signedVariableMatrix (certificateInternal G)).det ≠ 0)
    (hP : profilePolynomial G P ≠ 0)
    (hid : (signedVariableMatrix (certificateInternal G)).det^(2*P.size)*Q =
      (signedVariableMatrix (certificateInternal G)).det^(k-1)*profilePolynomial G P)
    (hlD : leadingBlock (signedVariableMatrix (certificateInternal G)).det w y
      (polynomialWeightOrder w (signedVariableMatrix (certificateInternal G)).det) ≠ 0)
    (hlP : leadingBlock (profilePolynomial G P) w y
      (polynomialWeightOrder w (profilePolynomial G P)) ≠ 0) :
    profileWeightQuery G P w y S = some (polynomialWeightOrder w Q) := by
  rw [profilePolynomial_eq] at hP hid hlP
  exact queryCertificateWeight_correct (certificateInternal G) (certificateBorder G ∘ P.rows)
    (orientedEdgeLabel ∘ P.cols) (k-1) Q w y S hS hy hQ hD hP hid hlD hlP

/-- The selected row indices are distinct, since a repeated row would make
its evaluated determinant zero. -/
theorem selectedRows_injective (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ)
    (P : CertificateProfile G) (h : selectCertificateProfile G x = some P) :
    Function.Injective P.rows := by
  have hn := selectCertificateProfile_nonzero G x P h
  rw [← profileMinor_eval] at hn
  intro a b hab
  by_contra hne
  apply hn
  apply Matrix.det_zero_of_row_eq hne
  funext c
  change evaluateCertificateMatrix G x (P.rows a) (P.cols c) =
    evaluateCertificateMatrix G x (P.rows b) (P.cols c)
  rw [hab]

/-- The normalized mandatory block is nonsingular over the Tutte field. -/
theorem genericInternal_ne_zero (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    letI := vertexOrder k n
    ((genericTutteMatrix G.toGraph).submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det ≠ 0 := by
  letI := vertexOrder k n
  let e : Fin n ↪ Vertex k n := ⟨Sum.inr,Sum.inr_injective⟩
  have he : Set.range e = retained (∅ : Finset (Fin k)) := by
    ext v
    cases v <;> simp [e,retained]
  change ((genericTutteMatrix G.toGraph).submatrix e e).det ≠ 0
  apply (genericTutte_range_iff G.toGraph e).mpr
  rw [he]
  exact (feasible_iff_matchingOn G.toGraph ∅).mp hG

/-- The actual row and edge labels specify the polynomial Jacobian numerator
of the generic response, without any change of orientation. -/
theorem profilePolynomial_eq_jacobian (G : EdgeListGraph k n) (P : CertificateProfile G) :
    letI := vertexOrder k n
    let A := integerTutteMatrix G.toGraph
    profilePolynomial G P = integerJacobianNumerator
      (A.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr)
      (A.submatrix Sum.inr (Sum.inl : Fin k → Vertex k n))
      (A.submatrix Sum.inl Sum.inl)
      (fun a => (P.rows a).val.1) (fun a => (P.rows a).val.2)
      (orientedEdgeLabel ∘ P.cols) := by
  letI := vertexOrder k n
  rw [profilePolynomial_eq]
  apply numeratorFromBorders_eq_jacobian
  · rw [certificateInternal_eq]
  · intro a
    exact certificateBorder_det G (P.rows a)

/-- The evaluated minor selects an actual integral certificate. Its support
contains only graph edges and has the prescribed incidence degrees. -/
theorem selectedCertificate_exists (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ)
    (hG : Feasible G.toGraph ∅) (P : CertificateProfile G)
    (h : selectCertificateProfile G x = some P) :
    letI := vertexOrder k n
    ∃ Q : MvPolynomial (Sym2 (Vertex k n)) ℤ,
      Q ≠ 0 ∧
      (signedVariableMatrix (certificateInternal G)).det^(2*P.size)*Q =
        (signedVariableMatrix (certificateInternal G)).det^(k-1)*profilePolynomial G P ∧
      (∀ a : Fin n, Q.IsWeightedHomogeneous (incidenceWeight (.inr a)) (2*(k-1))) ∧
      (∀ t : Fin k, Q.IsWeightedHomogeneous (incidenceWeight (.inl t))
        (∑ i : Fin P.size, ((if (P.rows i).val.1 = t then 1 else 0) +
          (if (P.rows i).val.2 = t then 1 else 0)))) ∧
      (∀ a b : Vertex k n, ¬ G.toGraph.Adj a b → ∀ β ∈ Q.support, β s(a,b) = 0) := by
  classical
  letI ord : LinearOrder (Vertex k n) := vertexOrder k n
  letI : LT (Vertex k n) := ord.toLT
  let S := Set.range P.rows
  letI : Fintype (Sᶜ : Set (UpperPair (Fin k))) := Fintype.ofFinite _
  let rows : Fin P.size ⊕ (Sᶜ : Set (UpperPair (Fin k))) ≃ UpperPair (Fin k) :=
    (Equiv.sumCongr (Equiv.ofInjective P.rows (selectedRows_injective G x P h))
      (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  have hrows (i : Fin P.size) : rows (.inl i) = P.rows i := by
    rfl
  let v : Fin n ⊕ Fin k → Vertex k n := Sum.elim Sum.inr Sum.inl
  let a (q : Fin P.size) : Fin n ⊕ Fin k := (P.cols q).val.1.swap
  let b (q : Fin P.size) : Fin n ⊕ Fin k := (P.cols q).val.2.swap
  have hv : Function.Injective v := by
    rintro (i|i) (j|j) hh <;> simpa [v] using hh
  have ha (q : Fin P.size) : v (a q) = (P.cols q).val.1 := by
    cases hh : (P.cols q).val.1 <;> simp [v,a,hh]
  have hb (q : Fin P.size) : v (b q) = (P.cols q).val.2 := by
    cases hh : (P.cols q).val.2 <;> simp [v,b,hh]
  have hadj (q : Fin P.size) : G.toGraph.Adj (v (a q)) (v (b q)) := by
    rw [ha,hb]
    exact orientedEdge_adj (P.cols q)
  have hlt (q : Fin P.size) : v (a q) < v (b q) := by
    rw [ha,hb]
    exact orientedEdge_lt (P.cols q)
  have hJ := genericInternal_ne_zero G hG
  obtain ⟨Q,hmap,hident,hdeg,hsupp⟩ := tutte_certificate_incidence G.toGraph
    (Sum.inr : Fin n → Vertex k n) (Sum.inl : Fin k → Vertex k n) hv rows a b hadj hlt hJ
  have hD : (signedVariableMatrix (certificateInternal G)).det ≠ 0 := by
    intro hz
    have he := congrArg (tutteIntegerPolynomialMap (Vertex k n)) hz
    rw [map_zero, ← certificate_det_map_entries,certificateInternal_eq] at he
    have hm : (((integerTutteMatrix G.toGraph).submatrix (Sum.inr : Fin n → Vertex k n)
        Sum.inr).map (tutteIntegerPolynomialMap _)) =
        (genericTutteMatrix G.toGraph).submatrix Sum.inr Sum.inr := by
      ext1 i j
      exact congrFun (congrFun (integerTutteMatrix_map G.toGraph) (.inr i)) (.inr j)
    rw [hm] at he
    exact hJ he
  have hP : profilePolynomial G P ≠ 0 := by
    intro hz
    exact selectCertificateProfile_nonzero G x P h (by rw [hz,map_zero])
  have hident' : (signedVariableMatrix (certificateInternal G)).det^(2*P.size)*Q =
      (signedVariableMatrix (certificateInternal G)).det^(k-1)*profilePolynomial G P := by
    rw [certificateInternal_eq,profilePolynomial_eq_jacobian]
    simpa [hrows, v,ha,hb,orientedEdgeLabel,Function.comp_def] using hident
  refine ⟨Q,?_,hident',?_,?_,hsupp⟩
  · intro hz
    rw [hz,mul_zero] at hident'
    exact mul_ne_zero (pow_ne_zero _ hD) hP hident'.symm
  · intro i
    have hh := hdeg (.inr i)
    simpa [hrows,mul_comm,Finset.sum_ite_eq'] using hh
  · intro t
    have hh := hdeg (.inl t)
    simpa [hrows] using hh

/-- The generic Jacobian, restricted to positively oriented graph edges. -/
noncomputable def graphJacobian (G : EdgeListGraph k n) :
    Matrix (UpperPair (Fin k)) (OrientedEdge G) (TutteField (Vertex k n)) :=
  letI := vertexOrder k n
  derivativeColumns (K := ℚ) (fun e => tutteLogDerivation (orientedEdgeLabel e))
    (principalSchur (genericTutteMatrix G.toGraph) (Sum.inr : Fin n → Vertex k n)
      (Sum.inl : Fin k → Vertex k n))

/-- The cleared integer matrix is obtained from the logarithmic Jacobian
by one common nonzero scalar. -/
theorem genericCertificate_eq_jacobian (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    letI := vertexOrder k n
    genericCertificateMatrix G =
      ((genericTutteMatrix G.toGraph).submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det^2 •
        graphJacobian G := by
  letI := vertexOrder k n
  let A := integerTutteMatrix G.toGraph
  let B := genericTutteMatrix G.toGraph
  let f := tutteIntegerPolynomialMap (Vertex k n)
  let J := A.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr
  let C := A.submatrix (Sum.inr : Fin n → Vertex k n) (Sum.inl : Fin k → Vertex k n)
  let D := A.submatrix (Sum.inl : Fin k → Vertex k n) Sum.inl
  have hmap (u v : Vertex k n) : f (A u v) = B u v :=
    congrFun (congrFun (integerTutteMatrix_map G.toGraph) u) v
  have hJ : J.map f = B.submatrix Sum.inr Sum.inr := by
    ext i j
    exact hmap _ _
  have hC : C.map f = B.submatrix Sum.inr Sum.inl := by
    ext i j
    exact hmap _ _
  have hD : D.map f = B.submatrix Sum.inl Sum.inl := by
    ext i j
    exact hmap _ _
  have hn := genericInternal_ne_zero G hG
  ext q e
  let H := borderedNumerator J C D q.val.1 q.val.2
  let δ := tutteLogDerivation (orientedEdgeLabel e)
  change f ((signedVariableMatrix (certificateInternal G)).det *
    logPolynomialDerivative (orientedEdgeLabel e) (signedVariableMatrix (certificateBorder G q)).det -
    (signedVariableMatrix (certificateBorder G q)).det *
    logPolynomialDerivative (orientedEdgeLabel e) (signedVariableMatrix (certificateInternal G)).det) = _
  rw [certificateInternal_eq,certificateBorder_det]
  change f (J.det * logPolynomialDerivative (orientedEdgeLabel e) H -
    H * logPolynomialDerivative (orientedEdgeLabel e) J.det) = _
  have hderiv (P : MvPolynomial (Sym2 (Vertex k n)) ℤ) :
      f (logPolynomialDerivative (orientedEdgeLabel e) P) = δ (f P) :=
    (tutteLogDerivation_apply_integerPolynomial _ P).symm
  have hdet : f J.det = (B.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det :=
    (certificate_det_map_entries f J).symm.trans (congrArg Matrix.det hJ)
  simp only [map_sub,map_mul,hderiv,hdet]
  have hH : f H = borderedNumerator (J.map f) (C.map f) (D.map f) q.val.1 q.val.2 :=
    borderedNumerator_map f J C D _ _
  rw [hH,hJ,hC,hD]
  change (B.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det *
      δ (borderedNumerator (B.submatrix Sum.inr Sum.inr) (B.submatrix Sum.inr Sum.inl)
        (B.submatrix Sum.inl Sum.inl) q.val.1 q.val.2) -
      borderedNumerator (B.submatrix Sum.inr Sum.inr) (B.submatrix Sum.inr Sum.inl)
        (B.submatrix Sum.inl Sum.inl) q.val.1 q.val.2 *
        δ (B.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det =
      (B.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det^2 *
        δ (skewSchur (B.submatrix Sum.inr Sum.inr) (B.submatrix Sum.inr Sum.inl)
          (B.submatrix Sum.inl Sum.inl) q.val.1 q.val.2)
  exact (response_derivative_numerator δ _ _ _ q.val.1 q.val.2 hn).symm

/-- The protected numerical rank is the rank of the actual edge Jacobian. -/
theorem genericCertificate_rank_eq (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    (genericCertificateMatrix G).rank = (graphJacobian G).rank := by
  letI := vertexOrder k n
  rw [genericCertificate_eq_jacobian G hG]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (genericInternal_ne_zero G hG)))

end MMN.RandomizedQuartic
