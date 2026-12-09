/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.NumericCertificate
import MMN.CertifiedReduction

/-! # Numerical clone responses

One assignment of the clone graph's edge variables is used for all repair
columns. Bordered determinants compute the common Schur response over the
rationals without a separate matrix inversion algorithm.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators

section Evaluation
variable {V : Type*} [LinearOrder V] [Fintype V] [Fintype (Sym2 V)]

/-- The integer Tutte matrix at a concrete edge assignment. -/
def evaluatedTutte (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℤ) : Matrix V V ℤ := fun a b =>
  if G.Adj a b then if a < b then x s(a,b) else -x s(a,b) else 0

theorem evaluatedTutte_skew (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℤ) : (evaluatedTutte G x).transpose = -evaluatedTutte G x := by
  ext a b
  change evaluatedTutte G x b a = -evaluatedTutte G x a b
  by_cases h : G.Adj a b
  · rcases lt_or_gt_of_ne h.ne with hab | hba
    · simp [evaluatedTutte,h,h.symm,hab,not_lt_of_gt hab,Sym2.eq_swap]
    · simp [evaluatedTutte,h,h.symm,hba,not_lt_of_gt hba,Sym2.eq_swap]
  · have h' : ¬ G.Adj b a := fun hh => h hh.symm
    simp [evaluatedTutte,h,h']

/-- The protected principal determinant criterion is invariant under every
injective enumeration of the vertex set. -/
theorem evaluatedTutte_matching {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (hx : principalGood G x) (e : W ↪ V) :
    ((evaluatedTutte G x).submatrix e e).det ≠ 0 ↔ MatchingOn G (Set.range e) := by
  classical
  let S : Finset V := Finset.univ.map e
  have hS : (S : Set V) = Set.range e := by
    ext v
    simp [S]
  let f : W ≃ Fin S.card := Equiv.ofBijective
    (fun w => (S.orderIsoOfFin rfl).symm ⟨e w, by simp [S]⟩) (by
      constructor
      · intro a b h
        apply e.injective
        exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective h)
      · intro i
        have hi := ((S.orderIsoOfFin rfl) i).property
        obtain ⟨w,_,hw⟩ := Finset.mem_map.mp hi
        refine ⟨w,?_⟩
        apply (S.orderIsoOfFin rfl).injective
        rw [OrderIso.apply_symm_apply]
        exact Subtype.ext hw)
  have he (w : W) : activeEmbedding S (f w) = e w := by
    change ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm
      ⟨e w,by simp [S]⟩)).val = e w
    simp
  have hm : (evaluatedTutte G x).submatrix e e =
      ((evaluatedTutte G x).submatrix (activeEmbedding S) (activeEmbedding S)).submatrix f f := by
    ext a b
    simp only [Matrix.submatrix_apply,he]
  have hp : (evaluatedTutte G x).submatrix (activeEmbedding S) (activeEmbedding S) =
      (signedVariableMatrix (principalSignedLabels G S)).map (MvPolynomial.eval x) := by
    ext i j
    by_cases h : G.Adj (activeEmbedding S i) (activeEmbedding S j) <;>
      by_cases h' : activeEmbedding S i < activeEmbedding S j <;>
      simp [evaluatedTutte,principalSignedLabels,signedVariableMatrix,h,h']
  rw [hm,Matrix.det_submatrix_equiv_self,hp]
  change ((MvPolynomial.eval x).mapMatrix (signedVariableMatrix (principalSignedLabels G S))).det ≠ 0 ↔ _
  rw [← (MvPolynomial.eval x).map_det]
  change MvPolynomial.eval x (principalIntegerDet G S) ≠ 0 ↔ _
  rw [← hS]
  constructor
  · intro hn
    apply (principalIntegerDet_nonzero_iff G S).mp
    intro hz
    exact hn (by rw [hz,map_zero])
  · intro h
    exact hx S ((principalIntegerDet_nonzero_iff G S).mpr h)

/-- Casting the evaluated integer matrix to the rationals preserves every
principal nonvanishing test. -/
theorem rationalTutte_matching {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (hx : principalGood G x) (e : W ↪ V) :
    (((evaluatedTutte G x).map (Int.castRingHom ℚ)).submatrix e e).det ≠ 0 ↔
      MatchingOn G (Set.range e) := by
  have h : ((evaluatedTutte G x).map (Int.castRingHom ℚ)).submatrix e e =
      ((evaluatedTutte G x).submatrix e e).map (Int.castRingHom ℚ) := rfl
  rw [h]
  change ((Int.castRingHom ℚ).mapMatrix ((evaluatedTutte G x).submatrix e e)).det ≠ 0 ↔ _
  rw [← (Int.castRingHom ℚ).map_det]
  change (((evaluatedTutte G x).submatrix e e).det : ℚ) ≠ 0 ↔ _
  rw [Int.cast_ne_zero]
  exact evaluatedTutte_matching G x hx e

end Evaluation

section Bordered
variable {h : ℕ} {W : Type*}

/-- Each response entry needs one bordered determinant and the common
internal determinant. Both are evaluated by the tabulated Bird recurrence. -/
def evaluateResponse (J : Matrix (Fin h) (Fin h) ℤ) (C : Matrix (Fin h) W ℤ)
    (D : Matrix W W ℤ) : Matrix W W ℚ :=
  let d := tabulatedDet J
  fun i j => ((tabulatedDet ((borderedMatrix J C D i j).submatrix
    (borderEquiv h).symm (borderEquiv h).symm) : ℤ) : ℚ) / (d : ℚ)

theorem evaluateResponse_eq (J : Matrix (Fin h) (Fin h) ℤ) (C : Matrix (Fin h) W ℤ)
    (D : Matrix W W ℤ) (hn : (J.map (Int.castRingHom ℚ)).det ≠ 0) :
    evaluateResponse J C D = skewSchur (J.map (Int.castRingHom ℚ))
      (C.map (Int.castRingHom ℚ)) (D.map (Int.castRingHom ℚ)) := by
  ext i j
  change (Int.castRingHom ℚ) (tabulatedDet ((borderedMatrix J C D i j).submatrix
    (borderEquiv h).symm (borderEquiv h).symm)) /
      (Int.castRingHom ℚ) (tabulatedDet J) = _
  rw [tabulatedDet_eq_det,tabulatedDet_eq_det,Matrix.det_submatrix_equiv_self]
  change (Int.castRingHom ℚ) (borderedNumerator J C D i j) /
      (Int.castRingHom ℚ) J.det = _
  rw [borderedNumerator_map,(Int.castRingHom ℚ).map_det]
  change borderedNumerator (J.map (Int.castRingHom ℚ)) (C.map (Int.castRingHom ℚ))
    (D.map (Int.castRingHom ℚ)) i j / (J.map (Int.castRingHom ℚ)).det = _
  exact (borderedNumerator_div _ _ _ i j hn).symm

end Bordered

section RepairRows
variable {W P : Type*} [Fintype W] [LinearOrder W]

/-- The column of a clone pair is the upper triangle of the wedge of its
two terminal response vectors. -/
def responseColumn (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) ℚ)
    (p : P) : UpperPair W → ℚ :=
  upperCoordinates (wedgeRow (fun i => A (.inl i) (.inr (p,false)))
    (fun i => A (.inl i) (.inr (p,true))))

/-- The common denominator and integer repair columns are computed over
`ℤ`; a singular sample gives zero columns. -/
def clearedResponseColumns {h : ℕ} (J : Matrix (Fin h) (Fin h) ℤ)
    (C : Matrix (Fin h) (W ⊕ (P × Bool)) ℤ) (D : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) ℤ) :
    ℤ × (P → UpperPair W → ℤ) :=
  let d := tabulatedDet J
  if d = 0 then (1, fun _ _ => 0) else
    let B i j := tabulatedDet ((borderedMatrix J C D i j).submatrix
      (borderEquiv h).symm (borderEquiv h).symm)
    (d*d, fun p q => B (.inl q.val.1) (.inr (p,false)) * B (.inl q.val.2) (.inr (p,true)) -
      B (.inl q.val.1) (.inr (p,true)) * B (.inl q.val.2) (.inr (p,false)))

theorem clearedResponseColumns_nonzero {h : ℕ} (J : Matrix (Fin h) (Fin h) ℤ)
    (C : Matrix (Fin h) (W ⊕ (P × Bool)) ℤ) (D : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) ℤ) :
    (clearedResponseColumns J C D).1 ≠ 0 := by
  by_cases hd : tabulatedDet J = 0 <;> simp [clearedResponseColumns, hd]

theorem clearedResponseColumns_eq {h : ℕ} (J : Matrix (Fin h) (Fin h) ℤ)
    (C : Matrix (Fin h) (W ⊕ (P × Bool)) ℤ) (D : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) ℤ)
    (p : P) (q : UpperPair W) :
    responseColumn (evaluateResponse J C D) p q =
      ((clearedResponseColumns J C D).2 p q : ℚ) / ((clearedResponseColumns J C D).1 : ℚ) := by
  by_cases hd : tabulatedDet J = 0
  · simp [clearedResponseColumns, hd, responseColumn, evaluateResponse, wedgeRow, upperCoordinates]
  · simp only [clearedResponseColumns, hd, if_false, responseColumn, evaluateResponse,
      wedgeRow, upperCoordinates, Int.cast_sub, Int.cast_mul, div_mul_div_comm, ← sub_div] <;> ring

private noncomputable def matrixPairing (R : Matrix W W ℚ) : Matrix W W ℚ →ₗ[ℚ] ℚ where
  toFun A := ∑ i, ∑ j, R i j * A i j
  map_add' := by
    intro A B
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a A
    simp [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

private theorem matrixPairing_wedge (R : Matrix W W ℚ) (hR : R.transpose = -R)
    (a b : W → ℚ) : matrixPairing R (wedgeRow a b) = 2 * pairEval a b R := by
  have hs (i j : W) : R j i = -R i j := congrFun (congrFun hR i) j
  have hswap : (∑ i, ∑ j, R i j * b i * a j) = -(∑ i, ∑ j, R i j * a i * b j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs i j]
    ring
  change (∑ i, ∑ j, R i j * (a i*b j-b i*a j)) =
    2 * (∑ i, ∑ j, R i j*a i*b j)
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib]
  rw [hswap]
  ring

/-- Convert the common repair matrices to linear functionals of the actual
column coordinates. Odd terminal states have no nonsingular clone border. -/
theorem responseColumn_representation [Fintype P]
    (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) ℚ)
    (hA : A.transpose = -A) (bad : Finset W → Prop)
    (hbad : ∀ X, bad X → (A.submatrix (terminalIndex X) (terminalIndex X)).det = 0) :
    ∃ row : Finset W → (UpperPair W → ℚ) →ₗ[ℚ] ℚ,
      ∀ X p, bad X → ((A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0 ↔
        row X (responseColumn A p) ≠ 0) := by
  classical
  let b (X : Finset W) := bad X ∧ Even X.card
  obtain ⟨R,hR,hr⟩ := uniform_repair_representation A hA (by norm_num : (2:ℚ) ≠ 0)
    b (fun X h => hbad X h.1) (fun X h i => odd_state_delete X h.2 i)
  let row (X : Finset W) := (matrixPairing (R X)).comp
    (skewFromUpperLinear (F := ℚ) (W := W))
  refine ⟨row,fun X p hX => ?_⟩
  let a (i : W) := A (.inl i) (.inr (p,false))
  let c (i : W) := A (.inl i) (.inr (p,true))
  have he : row X (responseColumn A p) = 2 * pairEval a c (R X) := by
    change matrixPairing (R X) (skewFromUpper (upperCoordinates (wedgeRow a c))) = _
    rw [skewFromUpper_upperCoordinates _ (by norm_num : (2:ℚ) ≠ 0) (wedgeRow_skew a c)]
    exact matrixPairing_wedge _ (hR X) a c
  rw [he]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hh := hr X p
  change pairEval a c (R X) ≠ 0 ↔ b X ∧ _ at hh
  constructor
  · intro hn
    exact mul_ne_zero h2
      (hh.mpr ⟨⟨hX,even_state_of_border A hA h2 X p hn⟩,hn⟩)
  · intro hn
    have hp : pairEval a c (R X) ≠ 0 := by
      intro hz
      exact hn (by rw [hz,mul_zero])
    exact (hh.mp hp).2

end RepairRows

section CloneGraph
variable {k n p : ℕ}

abbrev CloneVertex (k n p : ℕ) := CloneAmbient k n (Fin p)

/-- The extra labels occupy a contiguous block following the original graph. -/
def cloneLabelEquiv (k n p : ℕ) : CloneVertex k n p ≃ Fin ((k+n)+p*2) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.prodCongr (Equiv.refl (Fin p)) finTwoEquiv.symm).trans finProdFinEquiv)).trans
      finSumFinEquiv

def cloneLabelOrder (k n p : ℕ) : LinearOrder (CloneVertex k n p) :=
  LinearOrder.lift' (cloneLabelEquiv k n p) (cloneLabelEquiv k n p).injective

def pairedCloneGraph (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n) :
    SimpleGraph (CloneVertex k n p) :=
  cloneAll G.toGraph (fun j => .inr (pair (j,false))) (fun j => .inr (pair (j,true)))

def pairedCloneDecidable (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n) :
    DecidableRel (pairedCloneGraph G pair).Adj := by
  letI := edgeListAdjDecidable G
  intro a b
  rcases a with a | ⟨i,c⟩ <;> rcases b with b | ⟨j,d⟩
  · exact inferInstanceAs (Decidable (G.toGraph.Adj a b))
  · change Decidable ((a ≠ Sum.inr (pair (j,false)) ∧ a ≠ Sum.inr (pair (j,true))) ∧
      G.toGraph.Adj a (if d then .inr (pair (j,true)) else .inr (pair (j,false))))
    infer_instance
  · change Decidable ((b ≠ Sum.inr (pair (i,false)) ∧ b ≠ Sum.inr (pair (i,true))) ∧
      G.toGraph.Adj b (if c then .inr (pair (i,true)) else .inr (pair (i,false))))
    infer_instance
  · exact inferInstanceAs (Decidable (i = j ∧ c ≠ d))

/-- Integer labels for all clone edges, independent of the original draw. -/
def drawCloneEdges (k n p width : ℕ)
    (tape : Seed ((((k+n)+p*2)*((k+n)+p*2))*width)) : Sym2 (CloneVertex k n p) → ℤ :=
  drawIndexed (unorderedIndex (cloneLabelEquiv k n p).toEmbedding) tape

def pairedCloneGood (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) : Prop :=
  letI := cloneLabelOrder k n p
  letI := pairedCloneDecidable G pair
  principalGood (pairedCloneGraph G pair) x

/-- The full family of principal minors is a convenient larger protection
family. Its product is never evaluated by the executable construction. -/
noncomputable def cloneFailureDraws (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (width : ℕ) : Finset (Seed ((((k+n)+p*2)*((k+n)+p*2))*width)) := by
  classical
  exact Finset.univ.filter (fun tape => ¬ pairedCloneGood G pair (drawCloneEdges k n p width tape))

theorem cloneFailureDraws_bound (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (width : ℕ) :
    (cloneFailureDraws G pair width).card * 2^width ≤
      (((k+n)+p*2)*2^((k+n)+p*2)) *
        Fintype.card (Seed ((((k+n)+p*2)*((k+n)+p*2))*width)) := by
  classical
  letI := cloneLabelOrder k n p
  letI := pairedCloneDecidable G pair
  let H := pairedCloneGraph G pair
  let P := principalProduct H
  let Z := Finset.univ.filter (fun tape : Seed ((((k+n)+p*2)*((k+n)+p*2))*width) =>
    MvPolynomial.eval (drawCloneEdges k n p width tape) P = 0)
  have hs : cloneFailureDraws G pair width ⊆ Z := by
    intro tape ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    exact (Finset.mem_filter.mp ht).2 (principalProduct_good H _ hn)
  have hz := dyadic_indexed_bad_count (width := width)
    (unorderedIndex (cloneLabelEquiv k n p).toEmbedding) P (principalProduct_ne_zero H)
  change Z.card * 2^width ≤ _ at hz
  have hc : Fintype.card (CloneVertex k n p) = (k+n)+p*2 := by
    simpa using Fintype.card_congr (cloneLabelEquiv k n p)
  have hd : P.totalDegree ≤ ((k+n)+p*2)*2^((k+n)+p*2) := by
    simpa only [hc] using principalProduct_degree H
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
    (hz.trans (Nat.mul_le_mul_right _ hd))

/-- Compute the common numerical response. Only entries requested by the
column evaluator need to be evaluated. -/
def evaluatedCloneResponse (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) :
    Matrix (Fin k ⊕ (Fin p × Bool)) (Fin k ⊕ (Fin p × Bool)) ℚ :=
  letI := cloneLabelOrder k n p
  letI := pairedCloneDecidable G pair
  let A := evaluatedTutte (pairedCloneGraph G pair) x
  evaluateResponse (A.submatrix oldInternalIndex oldInternalIndex)
    (A.submatrix oldInternalIndex optionalIndex) (A.submatrix optionalIndex optionalIndex)

def evaluatedCloneColumns (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) : Fin p → UpperPair (Fin k) → ℚ :=
  responseColumn (evaluatedCloneResponse G pair x)

/-- Clear the common denominator before invoking the rank search. -/
def evaluatedIntegralCloneColumns (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) : ℤ × (Fin p → UpperPair (Fin k) → ℤ) :=
  letI := cloneLabelOrder k n p
  letI := pairedCloneDecidable G pair
  let A := evaluatedTutte (pairedCloneGraph G pair) x
  clearedResponseColumns (A.submatrix oldInternalIndex oldInternalIndex)
    (A.submatrix oldInternalIndex optionalIndex) (A.submatrix optionalIndex optionalIndex)

theorem evaluatedIntegralCloneColumns_nonzero (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) : (evaluatedIntegralCloneColumns G pair x).1 ≠ 0 := by
  unfold evaluatedIntegralCloneColumns
  exact clearedResponseColumns_nonzero _ _ _

theorem evaluatedIntegralCloneColumns_eq (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) :
    evaluatedCloneColumns G pair x = fun p q =>
      ((evaluatedIntegralCloneColumns G pair x).2 p q : ℚ) /
      ((evaluatedIntegralCloneColumns G pair x).1 : ℚ) := by
  funext p q
  unfold evaluatedCloneColumns evaluatedCloneResponse evaluatedIntegralCloneColumns
  exact clearedResponseColumns_eq _ _ _ p q

private theorem oldState_range (X : Finset (Fin k)) :
    Set.range (oldStateIndex (n := n) (P := Fin p) X) =
      (Sum.inl : Vertex k n → CloneVertex k n p) '' retained X := by
  ext z
  constructor
  · rintro ⟨(i | t),rfl⟩
    · exact ⟨.inr i,trivial,rfl⟩
    · exact ⟨.inl t.val,t.property,rfl⟩
  · rintro ⟨(t | i),ht,rfl⟩
    · exact ⟨.inr ⟨t,ht⟩,rfl⟩
    · exact ⟨.inl i,rfl⟩

private theorem copyState_range (X : Finset (Fin k)) (j : Fin p) :
    Set.range (copyStateIndex (n := n) X j) =
      oneCloneEmbedding j '' cloneState (retained (n := n) X) := by
  ext z
  constructor
  · rintro ⟨(i | (t | c)),rfl⟩
    · exact ⟨.inl (.inr i),trivial,rfl⟩
    · exact ⟨.inl (.inl t.val),t.property,rfl⟩
    · exact ⟨.inr c,trivial,rfl⟩
  · rintro ⟨((t | i) | c),hc,rfl⟩
    · exact ⟨.inr (.inl ⟨t,hc⟩),rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inr c),rfl⟩

/-- The evaluated response detects precisely the old and one-clone states
on a good draw. All statements use the same common internal block. -/
theorem evaluatedCloneResponse_spec (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) (hx : pairedCloneGood G pair x)
    (hG : Feasible G.toGraph ∅) :
    (evaluatedCloneResponse G pair x).transpose = -evaluatedCloneResponse G pair x ∧
    (∀ X : Finset (Fin k),
      ((evaluatedCloneResponse G pair x).submatrix (terminalIndex X) (terminalIndex X)).det ≠ 0 ↔
        Feasible G.toGraph X) ∧
    (∀ (X : Finset (Fin k)) (j : Fin p),
      ((evaluatedCloneResponse G pair x).submatrix (borderIndex X j) (borderIndex X j)).det ≠ 0 ↔
        MatchingOn (clonePair G.toGraph (.inr (pair (j,false))) (.inr (pair (j,true))))
          (cloneState (retained (n := n) X))) := by
  classical
  letI := cloneLabelOrder k n p
  letI := pairedCloneDecidable G pair
  let H := pairedCloneGraph G pair
  let A := evaluatedTutte H x
  let B := A.map (Int.castRingHom ℚ)
  let e : Vertex k n ↪ CloneVertex k n p := ⟨Sum.inl,Sum.inl_injective⟩
  have hOld (X : Finset (Fin k)) : MatchingOn H (e '' retained (n := n) X) ↔
      Feasible G.toGraph X := by
    have he : H.comap e = G.toGraph := by ext a b; rfl
    have hr := matchingOn_comap_embedding e H (e '' retained (n := n) X)
      (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    rw [Set.preimage_image_eq _ e.injective,he] at hr
    exact hr.symm.trans (feasible_iff_matchingOn G.toGraph X).symm
  have hInt : Set.range (oldInternalIndex (k := k) (n := n) (P := Fin p)) = e '' retained ∅ := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨.inr i,trivial,rfl⟩
    · rintro ⟨(t | i),ht,rfl⟩
      · change t ∈ (∅ : Finset (Fin k)) at ht
        exact False.elim (by simpa using ht)
      · exact ⟨i,rfl⟩
  have hJ : (B.submatrix oldInternalIndex oldInternalIndex).det ≠ 0 := by
    apply (rationalTutte_matching H x hx oldInternalIndex).mpr
    rw [hInt]
    exact (hOld ∅).mpr hG
  have hB : B.transpose = -B := by
    ext a b
    change (A b a : ℚ) = -(A a b : ℚ)
    exact_mod_cast congrFun (congrFun (evaluatedTutte_skew H x) a) b
  have hR : evaluatedCloneResponse G pair x = principalSchur B oldInternalIndex optionalIndex :=
    evaluateResponse_eq _ _ _ hJ
  rw [hR]
  refine ⟨principalSchur_transpose B oldInternalIndex optionalIndex hB hJ,?_,?_⟩
  · intro X
    rw [principalSchur_submatrix,← det_ne_zero_principalSchur_iff B oldInternalIndex _ hB hJ]
    change (B.submatrix (oldStateIndex X) (oldStateIndex X)).det ≠ 0 ↔ _
    rw [rationalTutte_matching H x hx (oldStateIndex X),oldState_range]
    exact hOld X
  · intro X j
    rw [principalSchur_submatrix,← det_ne_zero_principalSchur_iff B oldInternalIndex _ hB hJ]
    change (B.submatrix (copyStateIndex X j) (copyStateIndex X j)).det ≠ 0 ↔ _
    rw [rationalTutte_matching H x hx (copyStateIndex X j),copyState_range]
    let ep : Vertex k n ⊕ Bool ↪ CloneVertex k n p := oneCloneEmbedding j
    let S := cloneState (retained (n := n) X)
    have hr := matchingOn_comap_embedding ep H (ep '' S)
      (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩)
    have he : H.comap ep = clonePair G.toGraph (.inr (pair (j,false))) (.inr (pair (j,true))) :=
      cloneAll_comap_one G.toGraph _ _ j
    rw [Set.preimage_image_eq _ ep.injective,he] at hr
    exact hr.symm

/-- The evaluated columns represent clone-pair repair feasibility through
linear functionals on the terminal response space. -/
theorem evaluatedCloneColumns_spec (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (x : Sym2 (CloneVertex k n p) → ℤ) (hx : pairedCloneGood G pair x)
    (hG : Feasible G.toGraph ∅) :
    ∃ row : Finset (Fin k) → (UpperPair (Fin k) → ℚ) →ₗ[ℚ] ℚ,
      ∀ X j, ¬ Feasible G.toGraph X →
        (MatchingOn (clonePair G.toGraph (.inr (pair (j,false))) (.inr (pair (j,true))))
          (cloneState (retained (n := n) X)) ↔ row X (evaluatedCloneColumns G pair x j) ≠ 0) := by
  obtain ⟨hs,ho,hc⟩ := evaluatedCloneResponse_spec G pair x hx hG
  obtain ⟨row,hr⟩ := responseColumn_representation (evaluatedCloneResponse G pair x) hs
    (fun X => ¬ Feasible G.toGraph X) (fun X h => by
      by_contra hn
      exact h ((ho X).mp hn))
  exact ⟨row,fun X j h => (hc X j).symm.trans (hr X j h)⟩

/-- A reduction round uses independently sampled clone labels and the
corresponding integer column table. -/
def reduceWithCloneDraw (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (x : Sym2 (Vertex k n) → ℤ)
    (y : Sym2 (CloneVertex k n p) → ℤ) : Option (GraphWithSize k) :=
  let cols := evaluatedIntegralCloneColumns G pair y
  reduceWithIntegralWeights G pair w r x cols.2

theorem reduceWithCloneDraw_eq (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (r : ℕ) (x : Sym2 (Vertex k n) → ℤ)
    (y : Sym2 (CloneVertex k n p) → ℤ) :
    reduceWithCloneDraw G pair w r x y = reduceWithWeights G pair w r x (evaluatedCloneColumns G pair y) := by
  unfold reduceWithCloneDraw
  dsimp only
  rw [reduceWithIntegralWeights_eq _ _ _ _ _ _ _ (evaluatedIntegralCloneColumns_nonzero G pair y),
    ← evaluatedIntegralCloneColumns_eq G pair y]

theorem reduceWithCloneDraw_spec (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (w : Vertex k n → Vertex k n → ℕ) (r N : ℕ) (hk : 2 ≤ k) (hr : r ≤ k.choose 2)
    (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hsym : ∀ a b, w a b = w b a)
    (hsupp : ∀ a b, ¬ G.toGraph.Adj a b → w a b = 0)
    (hdeg : ∀ a ∈ retained (k := k) (n := n) ∅, weightedDegree w a = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hlower : ∀ B, CutSearch.Candidate B → 2*(k-1)+1 ≤
      CutSearch.cutWeight (CutSearch.pairedCapacity pair w) B)
    (x : Sym2 (Vertex k n) → ℤ) (hx : edgeListPrincipalGood G x)
    (hs : ∀ q B, CutSearch.findTightCut (CutSearch.pairedCapacity pair w) (2*(k-1)+1) =
      some (some (q,B)) → CutSlices G (CutSearch.graphCutVertices pair B))
    (y : Sym2 (CloneVertex k n p) → ℤ) (hy : pairedCloneGood G pair y)
    (hG : Feasible G.toGraph ∅) :
    RoundSuccess N ⟨n,G⟩ (reduceWithCloneDraw G pair w r x y) := by
  rw [reduceWithCloneDraw_eq]
  obtain ⟨row,hrep⟩ := evaluatedCloneColumns_spec G pair y hy hG
  exact reduceWithWeights_spec G pair hedge w r N hk hr hN hlarge hsym hsupp hdeg hterm
    hlower x hx hs (evaluatedCloneColumns G pair y) row hrep

end CloneGraph
end MMN.RandomizedQuartic
