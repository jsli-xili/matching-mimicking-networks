/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ProfileCutGeometry
import MMN.FullJacobian

/-! # The cut of an integral certificate

The denominator has cut order two. Every bordered numerator is divisible
by the same cut parameter squared. Equality in the certificate's cut
bound preserves the full response algebra, and hence every feasible state.
-/

namespace MMN.RandomizedQuartic
open Matrix MvPolynomial
open scoped BigOperators

variable {k n p : ℕ}

private noncomputable def cutJ (G : EdgeListGraph k n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (EdgeLabel k n) ℤ) :=
  letI := vertexOrder k n
  (integerTutteMatrix G.toGraph).submatrix Sum.inr Sum.inr

private noncomputable def cutC (G : EdgeListGraph k n) :
    Matrix (Fin n) (Fin k) (MvPolynomial (EdgeLabel k n) ℤ) :=
  letI := vertexOrder k n
  (integerTutteMatrix G.toGraph).submatrix Sum.inr Sum.inl

private noncomputable def cutE (G : EdgeListGraph k n) :
    Matrix (Fin k) (Fin k) (MvPolynomial (EdgeLabel k n) ℤ) :=
  letI := vertexOrder k n
  (integerTutteMatrix G.toGraph).submatrix Sum.inl Sum.inl

private noncomputable def cutH (G : EdgeListGraph k n) :
    Matrix (Fin k) (Fin k) (MvPolynomial (EdgeLabel k n) ℤ) :=
  fun i j => borderedNumerator (cutJ G) (cutC G) (cutE G) i j

private theorem cutJ_det (G : EdgeListGraph k n) : (cutJ G).det = profileDenominator G := by
  letI := vertexOrder k n
  rw [profileDenominator,certificateInternal_eq]
  rfl

private theorem cutJ_ne_zero (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    (cutJ G).det ≠ 0 := by
  rw [cutJ_det G]
  exact profileDenominator_ne_zero G hG

private theorem cutBlock_det (G : EdgeListGraph k n) {U : Type*} [Fintype U] [DecidableEq U]
    (g : U → Fin k) (hg : Function.Injective g) (Y : Set (Vertex k n)) [Fintype Y]
    (hY : Set.range (Sum.elim (Sum.inr : Fin n → Vertex k n) (Sum.inl ∘ g)) = Y) :
    letI := vertexOrder k n
    (Matrix.fromBlocks (cutJ G) ((cutC G).submatrix id g)
      (-((cutC G).submatrix id g).transpose) ((cutE G).submatrix g g)).det =
      ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → Vertex k n) Subtype.val).det := by
  letI := vertexOrder k n
  let f : Fin n ⊕ U → Vertex k n := Sum.elim Sum.inr (Sum.inl ∘ g)
  have hf : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (hg (Sum.inl.inj h))
  have hb : Matrix.fromBlocks (cutJ G) ((cutC G).submatrix id g)
      (-((cutC G).submatrix id g).transpose) ((cutE G).submatrix g g) =
      (integerTutteMatrix G.toGraph).submatrix f f := integerPrincipalBlock G g
  rw [hb]
  exact principalDet_range _ f hf Y hY

/-- Transport a principal-determinant property across equivalent finite
enumeration and decidable-equality instances. -/
private theorem det_property_transport {I E : Type*}
    {d d' : DecidableEq I} {f f' : Fintype I}
    (P : MvPolynomial E ℤ → Prop) {M : Matrix I I (MvPolynomial E ℤ)}
    (h : P (@Matrix.det I d f (MvPolynomial E ℤ) _ M)) :
    P (@Matrix.det I d' f' (MvPolynomial E ℤ) _ M) := by
  have hd : d = d' := by
    funext a b
    exact Subsingleton.elim _ _
  have hf : f = f' := Subsingleton.elim _ _
  cases hd
  cases hf
  exact h

set_option maxHeartbeats 1500000 in
set_option diagnostics true in
private theorem cutDenominator_order (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (B : CutSearch.Vertex k p → Bool) (hB : CutSearch.Candidate B) :
    polynomialWeightOrder (cutIndicator (CutSearch.graphCutVertices pair B : Set _))
      (profileDenominator G) = 2 := by
  classical
  letI := vertexOrder k n
  let D := CutSearch.graphCutVertices pair B
  let Y : Set (Vertex k n) := retained ∅
  letI : Fintype Y := Fintype.ofFinite Y
  letI : Fintype (Sym2 Y) := Fintype.ofFinite _
  obtain ⟨hD,ho,_⟩ := CutSearch.candidate_graph_shape pair B hB
  have hY : Set.range (Sum.inr : Fin n → Vertex k n) = Y := by
    ext v
    cases v <;> simp [Y,retained]
  let A := integerTutteMatrix G.toGraph
  let M : Matrix Y Y (MvPolynomial (EdgeLabel k n) ℤ) :=
    A.submatrix (Subtype.val : Y → Vertex k n) (Subtype.val : Y → Vertex k n)
  have he : (A.submatrix (Sum.inr : Fin n → Vertex k n) Sum.inr).det = M.det :=
    principalDet_range A Sum.inr Sum.inr_injective Y hY
  have ho' : Odd (D : Set (Vertex k n)).ncard := by
    simpa only [Set.ncard_coe_finset] using ho
  have hd := cutDet_order_two_induced (G := G.toGraph) (D := (D : Set (Vertex k n))) (Y := Y)
    hD ho' (candidate_singleCrossing G pair hedge B hB)
  have hd' : polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) M.det = 2 :=
    det_property_transport (I := Y) (E := EdgeLabel k n)
      (fun z => polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) z = 2)
      (M := M) hd.2
  calc
    polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) (profileDenominator G) =
        polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) (cutJ G).det :=
      congrArg (polynomialWeightOrder (cutIndicator (D : Set (Vertex k n)))) (cutJ_det G).symm
    _ = polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) M.det :=
      congrArg (polynomialWeightOrder (cutIndicator (D : Set (Vertex k n)))) he
    _ = 2 := hd'

private theorem cutH_ratio (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) (i j : Fin k) :
    letI := vertexOrder k n
    tutteIntegerPolynomialMap _ (cutH G i j) / tutteIntegerPolynomialMap _ (profileDenominator G) =
      principalSchur (genericTutteMatrix G.toGraph) (Sum.inr : Fin n → Vertex k n) Sum.inl i j := by
  letI := vertexOrder k n
  let f := tutteIntegerPolynomialMap (Vertex k n)
  let A := genericTutteMatrix G.toGraph
  have hm (u v : Vertex k n) : f (integerTutteMatrix G.toGraph u v) = A u v :=
    congrFun (congrFun (integerTutteMatrix_map G.toGraph) u) v
  have hj : (cutJ G).map f = A.submatrix Sum.inr Sum.inr := by
    ext a b; exact hm (.inr a) (.inr b)
  have hc : (cutC G).map f = A.submatrix Sum.inr Sum.inl := by
    ext a b; exact hm (.inr a) (.inl b)
  have hd : (cutE G).map f = A.submatrix Sum.inl Sum.inl := by
    ext a b; exact hm (.inl a) (.inl b)
  change f (borderedNumerator (cutJ G) (cutC G) (cutE G) i j) / f (profileDenominator G) = _
  rw [← cutJ_det G,borderedNumerator_map,f.map_det]
  change borderedNumerator ((cutJ G).map f) ((cutC G).map f) ((cutE G).map f) i j /
    ((cutJ G).map f).det = _
  rw [hj,hc,hd]
  exact (borderedNumerator_div _ _ _ i j (genericInternal_ne_zero G hG)).symm

private theorem cutH_skew (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    (cutH G).transpose = -cutH G := by
  letI := vertexOrder k n
  let f := tutteIntegerPolynomialMap (Vertex k n)
  have hn : f (profileDenominator G) ≠ 0 := fun h =>
    profileDenominator_ne_zero G hG (tutteIntegerPolynomialMap_injective _ (h.trans (map_zero f).symm))
  have hs := principalSchur_transpose (genericTutteMatrix G.toGraph)
    (Sum.inr : Fin n → Vertex k n) (Sum.inl : Fin k → Vertex k n)
    (genericTutteMatrix_transpose G.toGraph) (genericInternal_ne_zero G hG)
  ext1 i j
  change cutH G j i = -cutH G i j
  apply tutteIntegerPolynomialMap_injective _
  rw [map_neg]
  have he : f (cutH G j i) / f (profileDenominator G) =
      -(f (cutH G i j) / f (profileDenominator G)) := by
    rw [cutH_ratio G hG,cutH_ratio G hG]
    exact congrFun (congrFun hs i) j
  have hmul := congrArg (fun x : TutteField (Vertex k n) => x * f (profileDenominator G)) he
  change (f (cutH G j i) / f (profileDenominator G)) * f (profileDenominator G) =
    -(f (cutH G i j) / f (profileDenominator G)) * f (profileDenominator G) at hmul
  rw [div_mul_cancel₀ _ hn,neg_mul,div_mul_cancel₀ _ hn] at hmul
  exact hmul

set_option maxHeartbeats 1500000 in
set_option diagnostics true in
private theorem cutH_regular (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (D : Finset (Vertex k n)) (hD : (D : Set (Vertex k n)) ⊆ retained (n := n) (∅ : Finset (Fin k))) (ho : Odd D.card)
    (hDo : polynomialWeightOrder (cutIndicator (D : Set (Vertex k n))) (profileDenominator G) = 2) :
    ∀ i j, Polynomial.X ^ 2 ∣ weightLift (cutIndicator (D : Set (Vertex k n))) (cutH G i j) := by
  classical
  letI := vertexOrder k n
  let w := cutIndicator (D : Set (Vertex k n))
  have hdiv := weightLift_dvd_of_order w 2 (profileDenominator G) (Or.inr hDo.ge)
  intro i j
  by_cases hij : i = j
  · subst j
    have hs : cutH G i i = -cutH G i i := congrFun (congrFun (cutH_skew G hG) i) i
    have hz : cutH G i i = 0 := by
      have he : 2 * cutH G i i = 0 := by linear_combination hs
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    simp [hz]
  let g : Fin 2 → Fin k := ![i,j]
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  let Y : Set (Vertex k n) := Set.range (Sum.elim (Sum.inr : Fin n → Vertex k n) (Sum.inl ∘ g))
  letI : Fintype Y := Fintype.ofFinite Y
  letI : Fintype (Sym2 Y) := Fintype.ofFinite _
  have hDY : (D : Set (Vertex k n)) ⊆ Y := by
    intro a ha
    have hi := hD ha
    cases a with
    | inl t => simp [retained] at hi
    | inr t => exact ⟨Sum.inl t,rfl⟩
  let F := ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → Vertex k n) Subtype.val).det
  have ho' : Odd (D : Set (Vertex k n)).ncard := by
    simpa only [Set.ncard_coe_finset] using ho
  have hF' := cutDet_dvd_induced (G := G.toGraph) (D := (D : Set (Vertex k n))) (Y := Y) hDY ho'
  have hF : Polynomial.X ^ 2 ∣ weightLift w F :=
    det_property_transport (I := Y) (E := EdgeLabel k n)
      (fun z => Polynomial.X ^ 2 ∣ weightLift w z)
      (M := (integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → Vertex k n) Subtype.val) hF'
  have hj : (cutJ G).transpose = -cutJ G := by
    ext1 a b
    exact congrFun (congrFun (integerTutte_transpose G) (.inr a)) (.inr b)
  have he : (cutE G).transpose = -cutE G := by
    ext1 a b
    exact congrFun (congrFun (integerTutte_transpose G) (.inl a)) (.inl b)
  have hsq := bordered_square_principal_domain (cutJ G) (cutC G) (cutE G) g
    (cutJ_ne_zero G hG) hj he (by norm_num)
  rw [cutBlock_det G g hg Y rfl,cutJ_det G] at hsq
  apply cutNumerator_regular w (profileDenominator G) F _ hdiv hF
  simpa [cutH,g] using hsq

private theorem cutProfile_identity (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ)
    (h : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P) :
    profileDenominator G^(2*Fintype.card (Fin P.size))*Q = profileDenominator G^(k-1)*
      (cutDerivativeMatrix (profileDenominator G) (fun a => cutH G (P.rows a).val.1 (P.rows a).val.2)
        (orientedEdgeLabel ∘ P.cols)).det := by
  letI := vertexOrder k n
  have he : profilePolynomial G P = (cutDerivativeMatrix (profileDenominator G)
      (fun a => cutH G (P.rows a).val.1 (P.rows a).val.2) (orientedEdgeLabel ∘ P.cols)).det := by
    rw [profilePolynomial_eq_jacobian,← cutJ_det G]
    rfl
  simpa only [Fintype.card_fin,← he] using h

set_option maxHeartbeats 1500000 in
set_option diagnostics true in
/-- Every support exponent of a selected certificate has at least the
required weight across a candidate cut. -/
theorem profileCut_lower (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (hG : Feasible G.toGraph ∅) (P : CertificateProfile G) (Q : MvPolynomial (EdgeLabel k n) ℤ)
    (hQ : Q ≠ 0) (hident : profileDenominator G^(2*P.size)*Q =
      profileDenominator G^(k-1)*profilePolynomial G P)
    (a : EdgeLabel k n →₀ ℕ) (ha : a ∈ Q.support)
    (B : CutSearch.Vertex k p → Bool) (hB : CutSearch.Candidate B) :
    2*(k-1)+1 ≤ CutSearch.cutWeight (CutSearch.pairedCapacity pair (exponentEdgeWeights a)) B := by
  let D := CutSearch.graphCutVertices pair B
  let w := cutIndicator (D : Set (Vertex k n))
  obtain ⟨hD,ho,_⟩ := CutSearch.candidate_graph_shape pair B hB
  have hDo := cutDenominator_order G pair hedge B hB
  have hH := cutH_regular G hG D hD ho hDo
  have h := cutCertificate_order w (profileDenominator G) Q
    (fun i => cutH G (P.rows i).val.1 (P.rows i).val.2) (orientedEdgeLabel ∘ P.cols) (k-1)
    (profileDenominator_ne_zero G hG) hQ hDo (fun i => hH _ _) (cutProfile_identity G P Q hident)
  have ha' := (polynomialWeightOrder_spec w Q hQ).2 a (MvPolynomial.mem_support_iff.mp ha)
  rw [CutSearch.pairedCapacity_cutWeight pair _ B hB,← exponentWeight_cutIndicator D a]
  exact Nat.add_le_add_right (h.1.trans ha') 1

section Specialization

attribute [local instance] tutteIntegerAlgebra tutteIntegerFractionRing

/-- The logarithmic derivatives on the ambient variables have a diagonal,
nonzero basis matrix. -/
private theorem tutteLog_span (V : Type*) [Fintype (Sym2 V)] :
    Submodule.span (TutteField V) (Set.range (fun i j : Sym2 V => tutteLogDerivation j
      (algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) (X i)))) = ⊤ := by
  classical
  let z : Sym2 V → TutteField V := fun i => algebraMap (MvPolynomial (Sym2 V) ℚ) _ (X i)
  have hz (i : Sym2 V) : z i ≠ 0 := by
    exact fun h => X_ne_zero i (IsFractionRing.injective (MvPolynomial (Sym2 V) ℚ) (TutteField V)
      (h.trans (map_zero _).symm))
  have hm : Matrix.of (fun i j => tutteLogDerivation j (z i)) = Matrix.diagonal z := by
    ext i j
    by_cases h : i = j <;> simp [z,fractionLogDerivation_X,Matrix.diagonal,h]
  have hd : (Matrix.of (fun i j => tutteLogDerivation j (z i))).det ≠ 0 := by
    rw [hm,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hz i
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hd).span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card (TutteField V)).symm

set_option maxHeartbeats 2000000 in
set_option diagnostics true in
/-- Tightness of a support term of the maximal profile yields a degree-two
principal slice for every feasible state. -/
theorem profileCut_slices (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (hG : Feasible G.toGraph ∅) (P : CertificateProfile G)
    (hr : P.size = (genericCertificateMatrix G).rank)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (hQ : Q ≠ 0)
    (hident : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P)
    (a : EdgeLabel k n →₀ ℕ) (ha : a ∈ Q.support)
    (B : CutSearch.Vertex k p → Bool) (hB : CutSearch.Candidate B)
    (ht : CutSearch.cutWeight (CutSearch.pairedCapacity pair (exponentEdgeWeights a)) B = 2*(k-1)+1) :
    CutSlices G (CutSearch.graphCutVertices pair B) := by
  classical
  letI := vertexOrder k n
  let D := CutSearch.graphCutVertices pair B
  let w := cutIndicator (D : Set (Vertex k n))
  let V := Vertex k n
  let K := TutteField V
  let f := tutteIntegerPolynomialMap V
  obtain ⟨hD,ho,_⟩ := CutSearch.candidate_graph_shape pair B hB
  have hDo := cutDenominator_order G pair hedge B hB
  have hH := cutH_regular G hG D hD ho hDo
  have ht' : exponentWeight w a = 2*(k-1) := by
    rw [CutSearch.pairedCapacity_cutWeight pair _ B hB,← exponentWeight_cutIndicator D a] at ht
    exact Nat.add_right_cancel ht
  have hrank : (Matrix.of (fun (i : UpperPair (Fin k)) j => tutteLogDerivation j
      (algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K (cutH G i.val.1 i.val.2) /
        algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K (profileDenominator G)))).rank ≤ P.size := by
    have he : Matrix.of (fun (i : UpperPair (Fin k)) j => tutteLogDerivation j
        (algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K (cutH G i.val.1 i.val.2) /
          algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K (profileDenominator G))) = fullGraphJacobian G := by
      ext i j
      change tutteLogDerivation j (f (cutH G i.val.1 i.val.2) / f (profileDenominator G)) = _
      rw [cutH_ratio G hG]
      rfl
    rw [he,← genericCertificate_full_rank G hG]
    exact hr.ge
  intro X fX hX
  let Y : Set V := retained X
  letI : Fintype Y := fX
  letI : Fintype (Sym2 Y) := Fintype.ofFinite _
  let g : X → Fin k := fun i => i.val
  let F := ((integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → V) Subtype.val).det
  have hDY : (D : Set V) ⊆ Y := by
    intro v hv
    have hi := hD hv
    cases v with
    | inl t => simp [retained] at hi
    | inr t => trivial
  have hF : F ≠ 0 := by
    let e : Y ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have he : Set.range e = Y := by ext v; simp [e]
    have hg : ((genericTutteMatrix G.toGraph).submatrix e e).det ≠ 0 := by
      apply (genericTutte_range_iff G.toGraph e).mpr
      rw [he]
      exact (feasible_iff_matchingOn G.toGraph X).mp hX
    intro hz
    have hh := congrArg f hz
    rw [map_zero,f.map_det] at hh
    have hm : ((integerTutteMatrix G.toGraph).submatrix e e).map f =
        (genericTutteMatrix G.toGraph).submatrix e e := by
      ext1 i j
      exact congrFun (congrFun (integerTutteMatrix_map G.toGraph) (e i)) (e j)
    change (((integerTutteMatrix G.toGraph).submatrix e e).map f).det = 0 at hh
    rw [hm] at hh
    exact hg hh
  have hY : Set.range (Sum.elim (Sum.inr : Fin n → V) (Sum.inl ∘ g)) = Y := by
    ext v
    cases v with
    | inl t =>
      constructor
      · rintro ⟨u,hu⟩
        cases u with
        | inl a => cases hu
        | inr a => exact (Sum.inl.inj hu) ▸ a.property
      · intro ht
        exact ⟨Sum.inr ⟨t,ht⟩,rfl⟩
    | inr t => exact ⟨fun _ => trivial,fun _ => ⟨Sum.inl t,rfl⟩⟩
  have hstate := bordered_principal_identity_domain (cutJ G) (cutC G) (cutE G) g (cutJ_ne_zero G hG)
  rw [cutBlock_det G g Subtype.val_injective Y hY,cutJ_det G] at hstate
  have ho' : Odd (D : Set V).ncard := by
    simpa only [Set.ncard_coe_finset] using ho
  have hdivF' := cutDet_dvd_induced (G := G.toGraph) (D := (D : Set V)) (Y := Y) hDY ho'
  have hdivF : Polynomial.X ^ 2 ∣ weightLift w F :=
    det_property_transport (I := Y) (E := EdgeLabel k n)
      (fun z => Polynomial.X ^ 2 ∣ weightLift w z)
      (M := (integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → V) Subtype.val) hdivF'
  have hδ (e : EdgeLabel k n) (q : MvPolynomial (EdgeLabel k n) ℤ) :
      tutteLogDerivation e (algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K q) =
        algebraMap (MvPolynomial (EdgeLabel k n) ℤ) K (logPolynomialDerivative e q) :=
    tutteLogDerivation_apply_integerPolynomial e q
  have hslice : weightSlice w 2 F ≠ 0 :=
    cutPrincipalSlice_of_tight_certificate (K := K) w (profileDenominator G) Q F
      (cutH G) g P.rows (orientedEdgeLabel ∘ P.cols) (k-1) tutteLogDerivation hδ
      (fun e => algebraMap (MvPolynomial (EdgeLabel k n) ℚ) K (MvPolynomial.X e))
      (fraction_variables_transcendenceBasis (K := ℚ)) (tutteLog_span V)
      (profileDenominator_ne_zero G hG) hQ hF hDo (cutH_skew G hG) hdivF hH hstate
      (cutProfile_identity G P Q hident) a (MvPolynomial.mem_support_iff.mp ha) ht'
      (by simpa only [Fintype.card_fin] using hrank)
  exact det_property_transport (I := Y) (E := EdgeLabel k n)
    (fun z => weightSlice w 2 z ≠ 0)
    (M := (integerTutteMatrix G.toGraph).submatrix (Subtype.val : Y → V) Subtype.val) hslice

end Specialization

/-- A recovered coefficient discharges both cut hypotheses of the positive
profile reduction. -/
theorem reduceFromProfile_positive_complete (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hP : selectCertificateProfile G x = some P)
    (hr : P.size = (genericCertificateMatrix G).rank) (hz : P.size ≠ 0)
    (N : ℕ) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hx : edgeListPrincipalGood G x) (w : EdgeLabel k n → ℕ) (hw : ∀ e, 0 < w e)
    (y : EdgeLabel k n → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hgood : ProfileQueriesGood G P w y) (f : EdgeLabel k n → ℕ)
    (hf : recoverProfile G P w y S = some f)
    (z : Sym2 (CloneVertex k n p) → ℤ) (hz' : pairedCloneGood G pair z) :
    RoundSuccess N ⟨n,G⟩ (reduceFromProfile G pair P x w y S z) := by
  classical
  letI := vertexOrder k n
  obtain ⟨Q,a,hQ,hident,ha,he,_⟩ := recoverProfile_spec G x hG P hP w hw y S hS hy hgood f hf
  have hfw : exponentEdgeWeights f = exponentEdgeWeights a := by
    funext u v
    exact he s(u,v)
  have hlo : ∀ B, CutSearch.Candidate B → 2*(k-1)+1 ≤
      CutSearch.cutWeight (CutSearch.pairedCapacity pair (exponentEdgeWeights f)) B := by
    rw [hfw]
    exact profileCut_lower G pair hedge hG P Q hQ hident a ha
  have hslice : ∀ q B, CutSearch.findTightCut (CutSearch.pairedCapacity pair (exponentEdgeWeights f))
      (2*(k-1)+1) = some (some (q,B)) → CutSlices G (CutSearch.graphCutVertices pair B) := by
    intro q B h
    rw [hfw] at h
    rcases CutSearch.findTightCut_spec (CutSearch.pairedCapacity pair (exponentEdgeWeights a))
      (2*(k-1)+1) (profileCut_lower G pair hedge hG P Q hQ hident a ha) with hnone | hsome
    · rw [hnone.1] at h
      cases h
    · obtain ⟨q',B',hrun,hB,ht⟩ := hsome
      rw [h] at hrun
      have heq : (q,B) = (q',B') := Option.some.inj (Option.some.inj hrun)
      have hq : q' = q := (congrArg Prod.fst heq).symm
      have hb : B' = B := (congrArg Prod.snd heq).symm
      subst q'
      subst B'
      exact profileCut_slices G pair hedge hG P hr Q hQ hident a ha B hB ht
  exact reduceFromProfile_positive G pair hedge P x hG hP hr hz N hN hlarge hx w hw y S hS hy
    hgood f hf hlo hslice z hz'

end MMN.RandomizedQuartic
