/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib

/-!
# The generic Tutte matrix

The determinant criterion is established for every induced subgraph over a common
coefficient field.
-/

namespace MMN

open scoped BigOperators Matrix

section TutteMatrix

variable {V : Type*} [LinearOrder V]

/-- The unordered pair indexing an edge carries one indeterminate. The order on
vertices fixes its sign in each of the two matrix entries. -/
noncomputable def tutteMatrix (G : SimpleGraph V) : Matrix V V (MvPolynomial (Sym2 V) ℚ) := by
  classical
  exact fun v w =>
    if G.Adj v w then
      if v < w then MvPolynomial.X s(v, w) else -(MvPolynomial.X s(v, w))
    else 0

theorem tutteMatrix_apply_of_not_adj {G : SimpleGraph V} {v w : V} (h : ¬ G.Adj v w) :
    tutteMatrix G v w = 0 := by
  simp [tutteMatrix, h]

theorem tutteMatrix_transpose (G : SimpleGraph V) :
    (tutteMatrix G).transpose = -tutteMatrix G := by
  classical
  ext1 v w
  change tutteMatrix G w v = -tutteMatrix G v w
  by_cases h : G.Adj v w
  · by_cases hvw : v < w
    · simp [tutteMatrix, h, h.symm, hvw, not_lt_of_gt hvw,
        (Sym2.eq_swap : s(w, v) = s(v, w))]
    · have hwv : w < v := lt_of_le_of_ne (le_of_not_gt hvw) h.ne.symm
      simp [tutteMatrix, h, h.symm, hvw, hwv, (Sym2.eq_swap : s(w, v) = s(v, w))]
  · have hwv : ¬ G.Adj w v := fun ha => h ha.symm
    simp [tutteMatrix, h, hwv]

private noncomputable def matchingEvaluation {G : SimpleGraph V} (M : G.Subgraph) :
    MvPolynomial (Sym2 V) ℚ →+* ℚ := by
  classical
  exact MvPolynomial.eval fun e => if e ∈ M.edgeSet then 1 else 0

private theorem matchingEvaluation_tutteMatrix_ne_zero {G : SimpleGraph V}
    {M : G.Subgraph} {v w : V} (h : M.Adj v w) :
    matchingEvaluation M (tutteMatrix G v w) ≠ 0 := by
  classical
  by_cases hvw : v < w <;>
    simp [matchingEvaluation, tutteMatrix, h.adj_sub, hvw, SimpleGraph.Subgraph.mem_edgeSet, h]

private theorem matchingEvaluation_tutteMatrix_of_not_adj {G : SimpleGraph V}
    {M : G.Subgraph} {v w : V} (h : ¬ M.Adj v w) :
    matchingEvaluation M (tutteMatrix G v w) = 0 := by
  classical
  by_cases ha : G.Adj v w <;> by_cases hvw : v < w <;>
    simp [matchingEvaluation, tutteMatrix, ha, hvw, SimpleGraph.Subgraph.mem_edgeSet, h]

/-- A supported matrix is nonsingular when each column has a unique nonzero
entry and the rows containing those entries form a permutation. -/
theorem det_ne_zero_of_perm_support {R : Type*} [CommRing R] [IsDomain R]
    [Fintype V] (A : Matrix V V R) (p : Equiv.Perm V)
    (hne : ∀ v, A (p v) v ≠ 0) (hzero : ∀ v w, w ≠ p v → A w v = 0) :
    A.det ≠ 0 := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single p]
  · exact mul_ne_zero ((Equiv.Perm.sign p).isUnit.map (Int.castRingHom R)).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun v _ => hne v)
  · intro q _ hq
    obtain ⟨v, hv⟩ := not_forall.mp (mt Equiv.ext hq)
    have hz : (∏ i, A (q i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hzero v (q v) hv)
    rw [hz, mul_zero]
  · simp

/-- A perfect matching gives a specialization whose determinant is nonzero,
so the determinant of the generic Tutte matrix is a nonzero polynomial. -/
theorem tutteMatrix_det_ne_zero_of_perfectMatching [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : (tutteMatrix G).det ≠ 0 := by
  classical
  have hpartners := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let partner (v : V) := Classical.choose (hpartners v)
  have hadj (v : V) : M.Adj v (partner v) := (Classical.choose_spec (hpartners v)).1
  have unique (v w : V) (hw : M.Adj v w) : w = partner v :=
    (Classical.choose_spec (hpartners v)).2 w hw
  have hinv : Function.Involutive partner := fun v => (unique (partner v) v (hadj v).symm).symm
  let p := hinv.toPerm partner
  intro hz
  have d := congrArg (matchingEvaluation M) hz
  rw [(matchingEvaluation M).map_det, map_zero] at d
  refine det_ne_zero_of_perm_support _ p (fun v => ?_) (fun v w hw => ?_) d
  · exact matchingEvaluation_tutteMatrix_ne_zero (hadj v).symm
  · exact matchingEvaluation_tutteMatrix_of_not_adj fun ha => hw (unique v w ha.symm)

end TutteMatrix

section SupportedMatrix

variable {V F : Type*} [Fintype V] [DecidableEq V] [Field F]

/-- An odd skew-symmetric matrix is singular when two is nonzero. -/
theorem det_eq_zero_of_odd_skew (A : Matrix V V F) (h2 : (2 : F) ≠ 0)
    (hodd : Odd (Fintype.card V)) (hskew : A.transpose = -A) : A.det = 0 := by
  have h := A.det_transpose
  rw [hskew, Matrix.det_neg, hodd.neg_one_pow, neg_one_mul] at h
  have hz : 2 * A.det = 0 := calc
    _ = A.det + A.det := two_mul _
    _ = -A.det + A.det := congrArg (· + A.det) h.symm
    _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left h2

private theorem mulVec_injective_of_distinguished_entries {ι : Type*} [Fintype ι]
    (P : Matrix V ι F) (p : ι → V) (hp : ∀ i, P (p i) i ≠ 0)
    (hoff : ∀ i j, j ≠ i → P (p i) j = 0) : Function.Injective P.mulVec := by
  classical
  have eval (x : ι → F) (i : ι) : (P *ᵥ x) (p i) = P (p i) i * x i := by
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ i)).elim)
    exact mul_eq_zero.mpr (Or.inl (hoff i j hj))
  intro x y h
  funext i
  exact mul_left_cancel₀ (hp i) (by simpa only [eval] using congrFun h (p i))

private theorem det_eq_zero_of_many_kernel_columns {ι : Type*} [Fintype ι]
    (A : Matrix V V F) (B : Set V) (P : Matrix V ι F) (hinj : Function.Injective P.mulVec)
    (hvanish : ∀ v ∉ B, ∀ i, (A * P) v i = 0)
    (hcard : B.ncard < Fintype.card ι) : A.det = 0 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let R : Matrix B ι F := (A * P).submatrix Subtype.val id
  have hnot : ¬Function.Injective R.mulVec := by
    intro hr
    have hdim := LinearMap.finrank_le_finrank_of_injective (f := R.mulVecLin) hr
    simp only [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hdim
    have hdim' : Fintype.card ι ≤ B.ncard := by simpa [Nat.card_eq_fintype_card] using hdim
    exact (not_le_of_gt hcard) hdim'
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnot
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨P *ᵥ (x - y), ?_, ?_⟩
  · intro hz
    apply hne
    apply sub_eq_zero.mp
    exact hinj (hz.trans (Matrix.mulVec_zero P).symm)
  · rw [Matrix.mulVec_mulVec]
    funext v
    by_cases hv : v ∈ B
    · have hz : R *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      exact congrFun hz ⟨v, hv⟩
    · simp [Matrix.mulVec, dotProduct, hvanish v hv]

omit [DecidableEq V] in
theorem mulVec_extend {U : Type*} [Fintype U] (e : U ↪ V)
    (A : Matrix V V F) (x : U → F) (v : V) :
    (A *ᵥ Function.extend e x 0) v = ∑ u, A v (e u) * x u := by
  classical
  unfold Matrix.mulVec dotProduct
  calc
    _ = ∑ j ∈ Finset.univ.map e, A v j * Function.extend e x 0 j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : ¬∃ u, e u = j := by simpa [Finset.mem_map] using hj
      rw [Function.extend_apply' _ _ _ hn]
      simp
    _ = _ := by simp [Finset.sum_map, e.injective.extend_apply]

/-- A Tutte violator forces every supported skew matrix to be singular. The
kernel directions from the odd components outnumber the barrier coordinates. -/
theorem supported_det_eq_zero_of_violator {G : SimpleGraph V} {B : Set V}
    (A : Matrix V V F) (h2 : (2 : F) ≠ 0) (hskew : A.transpose = -A)
    (hsupport : ∀ v w, ¬ G.Adj v w → A v w = 0) (hB : G.IsTutteViolator B) :
    A.det = 0 := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts B
  let odd := H.coe.oddComponents
  let _ : Fintype H.verts := Fintype.ofFinite _
  let _ : Fintype odd := Fintype.ofFinite _
  let _ (c : odd) : Fintype c.val.supp := Fintype.ofFinite _
  let emb (c : odd) : c.val.supp ↪ V :=
    (Function.Embedding.subtype (· ∈ c.val.supp)).trans
      (Function.Embedding.subtype (· ∈ H.verts))
  let block (c : odd) := A.submatrix (emb c) (emb c)
  have hker (c : odd) : ∃ y : c.val.supp → F, y ≠ 0 ∧ block c *ᵥ y = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mpr
    apply det_eq_zero_of_odd_skew _ h2
    · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact c.prop
    · change (A.submatrix (emb c) (emb c)).transpose = -A.submatrix (emb c) (emb c)
      rw [Matrix.transpose_submatrix, hskew]
      rfl
  choose y hyNonzero hyZero using hker
  have hcoordinate (c : odd) : ∃ u, y c u ≠ 0 := by
    by_contra! h
    exact hyNonzero c (funext h)
  choose u hu using hcoordinate
  let P : Matrix V odd F := fun v c => Function.extend (emb c) (y c) 0 v
  have hp : ∀ c, P (emb c (u c)) c ≠ 0 := by
    intro c
    change Function.extend (emb c) (y c) 0 (emb c (u c)) ≠ 0
    rw [(emb c).injective.extend_apply]
    exact hu c
  have hoff : ∀ c d, d ≠ c → P (emb c (u c)) d = 0 := by
    intro c d hdc
    change Function.extend (emb d) (y d) 0 (emb c (u c)) = 0
    apply Function.extend_apply'
    rintro ⟨w, hw⟩
    have hval : w.val = (u c).val := Subtype.ext hw
    exact hdc (Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      (hval ▸ w.prop) (u c).prop))
  have hvanish (v : V) (hv : v ∉ B) (c : odd) : (A * P) v c = 0 := by
    change (A *ᵥ Function.extend (emb c) (y c) 0) v = 0
    rw [mulVec_extend]
    let v' : H.verts := ⟨v, Set.mem_univ _, hv⟩
    by_cases hvc : v' ∈ c.val.supp
    · exact congrFun (hyZero c) ⟨v', hvc⟩
    · apply Finset.sum_eq_zero
      intro w _
      have hna : ¬ G.Adj v (emb c w) := by
        intro ha
        have hadj : H.coe.Adj v' w.val :=
          SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨Set.mem_univ _, hv, Set.mem_univ _, w.val.prop.2, ha⟩
        exact hvc ((c.val.mem_supp_congr_adj hadj).mpr w.prop)
      rw [hsupport v (emb c w) hna, zero_mul]
  apply det_eq_zero_of_many_kernel_columns A B P
    (mulVec_injective_of_distinguished_entries P (fun c => emb c (u c)) hp hoff) hvanish
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact hB

/-- Nonzero determinant of a supported skew matrix over a field forces a
perfect matching in its supporting graph. -/
theorem exists_perfectMatching_of_supported_det_ne_zero (G : SimpleGraph V)
    (A : Matrix V V F) (h2 : (2 : F) ≠ 0) (hskew : A.transpose = -A)
    (hsupport : ∀ v w, ¬ G.Adj v w → A v w = 0) (hdet : A.det ≠ 0) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro B hB
  exact hdet (supported_det_eq_zero_of_violator A h2 hskew hsupport hB)

end SupportedMatrix

section GenericMatrix

variable {V : Type*} [LinearOrder V]

-- The entrywise `Matrix.map` form matches the determinant homomorphism lemmas.
private theorem det_map_entries {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    (A.map f).det = f A.det := (f.map_det A).symm

private theorem det_map_alg_entries {ι R S T : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (A : Matrix ι ι S) :
    (A.map f).det = f A.det := (f.map_det A).symm

/-- A common coefficient field for every principal restriction of a graph's
Tutte matrix. -/
abbrev TutteField (V : Type*) := FractionRing (MvPolynomial (Sym2 V) ℚ)

noncomputable def genericTutteMatrix (G : SimpleGraph V) : Matrix V V (TutteField V) :=
  (tutteMatrix G).map (algebraMap _ _)

theorem genericTutteMatrix_transpose (G : SimpleGraph V) :
    (genericTutteMatrix G).transpose = -genericTutteMatrix G := by
  ext1 v w
  let f := algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V)
  change f (tutteMatrix G w v) = -f (tutteMatrix G v w)
  rw [← map_neg]
  exact congrArg (fun A : Matrix V V (MvPolynomial (Sym2 V) ℚ) => f (A v w))
    (tutteMatrix_transpose G)

theorem genericTutteMatrix_apply_of_not_adj {G : SimpleGraph V} {v w : V}
    (h : ¬ G.Adj v w) : genericTutteMatrix G v w = 0 := by
  change algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V) (tutteMatrix G v w) = 0
  rw [tutteMatrix_apply_of_not_adj h, map_zero]

theorem genericTutteMatrix_det_ne_zero_iff [Fintype V] (G : SimpleGraph V) :
    (genericTutteMatrix G).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · exact exists_perfectMatching_of_supported_det_ne_zero G _ (by norm_num)
      (genericTutteMatrix_transpose G) (fun _ _ => genericTutteMatrix_apply_of_not_adj)
  · rintro ⟨M, hM⟩
    rw [genericTutteMatrix, det_map_entries]
    exact fun h => tutteMatrix_det_ne_zero_of_perfectMatching hM
      (IsFractionRing.to_map_eq_zero_iff.mp h)

theorem tutteMatrix_det_ne_zero_iff [Fintype V] (G : SimpleGraph V) :
    (tutteMatrix G).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [← genericTutteMatrix_det_ne_zero_iff, genericTutteMatrix, det_map_entries]
  exact (not_congr IsFractionRing.to_map_eq_zero_iff).symm

/-- Restriction preserves the orientation of each edge and renames the variables
by the ambient endpoints. -/
theorem tutteMatrix_submatrix {W : Type*} [LinearOrder W]
    (G : SimpleGraph V) (e : W ↪o V) :
    (tutteMatrix G).submatrix e e =
      (tutteMatrix (G.comap e)).map (MvPolynomial.rename (R := ℚ) (Sym2.map e)) := by
  classical
  ext1 i j
  change tutteMatrix G (e i) (e j) =
    MvPolynomial.rename (Sym2.map e) (tutteMatrix (G.comap e) i j)
  by_cases hA : G.Adj (e i) (e j) <;> by_cases hlt : i < j <;>
    simp [tutteMatrix, hA, hlt, Sym2.map_mk]

/-- The generic determinant detects matchings on every induced subgraph using
the same ambient field. -/
theorem genericTutteMatrix_submatrix_det_ne_zero_iff {W : Type*}
    [LinearOrder W] [Fintype W] (G : SimpleGraph V) (e : W ↪o V) :
    ((genericTutteMatrix G).submatrix e e).det ≠ 0 ↔
      ∃ M : (G.comap e).Subgraph, M.IsPerfectMatching := by
  change (((tutteMatrix G).submatrix e e).map
    (algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V))).det ≠ 0 ↔ _
  rw [det_map_entries, tutteMatrix_submatrix G e, det_map_alg_entries]
  exact (not_congr IsFractionRing.to_map_eq_zero_iff).trans
    ((not_congr (MvPolynomial.rename_eq_zero_iff_of_injective _
      (Sym2.map.injective e.injective))).trans (tutteMatrix_det_ne_zero_iff _))

end GenericMatrix

end MMN
