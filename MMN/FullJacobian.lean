/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.NumericCertificate

/-! # The complete logarithmic Jacobian

The numerical rank computation uses only graph edges. The omitted ambient
variables have zero derivative on the response and do not change its rank.
-/

namespace MMN.RandomizedQuartic
open Matrix

variable {k n : ℕ}

noncomputable def fullGraphJacobian (G : EdgeListGraph k n) :
    Matrix (UpperPair (Fin k)) (Sym2 (Vertex k n)) (TutteField (Vertex k n)) :=
  letI := vertexOrder k n
  derivativeColumns (K := ℚ) tutteLogDerivation
    (principalSchur (genericTutteMatrix G.toGraph) (Sum.inr : Fin n → Vertex k n)
      (Sum.inl : Fin k → Vertex k n))

private theorem matrixDiff_nonedge {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) (a b : V) (h : ¬ G.Adj a b) :
    matrixDiff (K := ℚ) (tutteLogDerivation s(a,b)) (genericTutteMatrix G) = 0 := by
  classical
  ext i j
  by_cases hij : G.Adj i j
  · have hn : s(i,j) ≠ s(a,b) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · subst i; subst j; exact h hij
      · subst i; subst j; exact h hij.symm
    by_cases hlt : i < j <;>
      simp [matrixDiff,genericTutteMatrix,tutteMatrix,hij,hlt,fractionLogDerivation_X,hn]
  · simp [matrixDiff,genericTutteMatrix,tutteMatrix,hij]

/-- A nonedge variable gives an identically zero response column. -/
theorem fullGraphJacobian_nonedge (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (a b : Vertex k n) (hab : ¬ G.toGraph.Adj a b) :
    (fullGraphJacobian G).col s(a,b) = 0 := by
  classical
  letI := vertexOrder k n
  let A := genericTutteMatrix G.toGraph
  let f : Fin n → Vertex k n := Sum.inr
  let g : Fin k → Vertex k n := Sum.inl
  let J := A.submatrix f f
  let C := A.submatrix f g
  let D := A.submatrix g g
  let δ := tutteLogDerivation s(a,b)
  have hs := genericTutteMatrix_transpose G.toGraph
  have hJ : J.transpose = -J := by
    ext i j
    exact congrFun (congrFun hs (f i)) (f j)
  have hD : D.transpose = -D := by
    ext i j
    exact congrFun (congrFun hs (g i)) (g j)
  have hb : Matrix.fromBlocks J C (-C.transpose) D = A.submatrix (Sum.elim f g) (Sum.elim f g) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact (congrFun (congrFun hs (f j)) (g i)).symm
    · rfl
  have hz : matrixDiff δ (Matrix.fromBlocks J C (-C.transpose) D) = 0 := by
    rw [hb]
    ext i j
    exact congrFun (congrFun (matrixDiff_nonedge G.toGraph a b hab) (Sum.elim f g i))
      (Sum.elim f g j)
  have hd := schur_differential δ J C D (genericInternal_ne_zero G hG) hJ hD
  rw [hz] at hd
  simp only [Matrix.zero_mul, Matrix.mul_zero] at hd
  funext q
  change upperCoordinates (matrixDiff δ (skewSchur J C D)) q = 0
  rw [hd] <;> rfl

/-- Restricting to oriented edges does not lose any column-space direction. -/
theorem fullGraphJacobian_rank (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    (fullGraphJacobian G).rank = (graphJacobian G).rank := by
  classical
  letI := vertexOrder k n
  let A := fullGraphJacobian G
  let B := graphJacobian G
  have hcol (e : OrientedEdge G) : B.col e = A.col (orientedEdgeLabel e) := rfl
  have hspan : Submodule.span (TutteField (Vertex k n)) (Set.range A.col) =
      Submodule.span (TutteField (Vertex k n)) (Set.range B.col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      induction e using Sym2.ind with
      | h a b =>
        by_cases hab : G.toGraph.Adj a b
        · rcases lt_or_gt_of_ne hab.ne with hlt | hlt
          · let c : OrientedEdge G := ⟨(a,b),by
                simp [orientedEdgeTest,EdgeListGraph.adjacent_eq_true,hab,hlt]⟩
            apply Submodule.subset_span
            exact ⟨c,hcol c⟩
          · let c : OrientedEdge G := ⟨(b,a),by
                simp [orientedEdgeTest,EdgeListGraph.adjacent_eq_true,hab.symm,hlt]⟩
            apply Submodule.subset_span
            exact ⟨c,(hcol c).trans (congrArg A.col (Sym2.eq_swap : s(b,a) = s(a,b)))⟩
        · rw [show A.col s(a,b) = 0 from fullGraphJacobian_nonedge G hG a b hab]
          exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨e,rfl⟩
      exact ⟨orientedEdgeLabel e,(hcol e).symm⟩
  change A.rank = B.rank
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,hspan]

/-- On the protected rank event, the selected numerical minor attains the
full generic rank of the graph Jacobian. -/
theorem genericCertificate_full_rank (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅) :
    (genericCertificateMatrix G).rank = (fullGraphJacobian G).rank :=
  (genericCertificate_rank_eq G hG).trans (fullGraphJacobian_rank G hG).symm

end MMN.RandomizedQuartic
