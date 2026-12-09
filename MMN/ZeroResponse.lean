/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.FullJacobian
import MMN.RandomizedConstruction

/-! # The zero-rank response

The Schur response is homogeneous of degree one under simultaneous scaling
of the edge variables. The Euler derivative therefore gives the response
itself. Vanishing logarithmic derivatives force every response entry to
vanish, so the normalized family contains just the empty state.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators

private theorem matrix_zero_of_rank_zero {I J F : Type*} [Fintype I] [Fintype J]
    [Field F] (A : Matrix I J F) (h : A.rank = 0) : A = 0 := by
  classical
  ext i j
  change A i j = 0
  by_contra hn
  let B : Matrix (Fin 1) (Fin 1) F := A.submatrix (fun _ => i) (fun _ => j)
  have hd : B.det ≠ 0 := by simpa [B,Matrix.det_fin_one] using hn
  have hr := Matrix.rank_of_det_ne_zero hd
  have hl : B.rank ≤ A.rank := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  rw [hr,h] at hl
  simp at hl

private theorem genericTutte_euler {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (i j : V) :
    tutteEulerDerivation Finset.univ (genericTutteMatrix G i j) = genericTutteMatrix G i j := by
  classical
  by_cases h : G.Adj i j <;> by_cases hlt : i < j <;>
    simp [genericTutteMatrix,tutteMatrix,h,hlt,tutteEulerDerivation_X]

variable {k n : ℕ}

/-- Rank zero of the full logarithmic Jacobian forces the response matrix
to vanish. -/
theorem response_zero_of_rank_zero (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (hr : (fullGraphJacobian G).rank = 0) :
    letI := vertexOrder k n
    principalSchur (genericTutteMatrix G.toGraph) (Sum.inr : Fin n → Vertex k n)
      (Sum.inl : Fin k → Vertex k n) = 0 := by
  classical
  letI := vertexOrder k n
  let A := genericTutteMatrix G.toGraph
  let f : Fin n → Vertex k n := Sum.inr
  let g : Fin k → Vertex k n := Sum.inl
  let J := A.submatrix f f
  let C := A.submatrix f g
  let D := A.submatrix g g
  let Z := skewSchur J C D
  let δ := tutteEulerDerivation (Finset.univ : Finset (Sym2 (Vertex k n)))
  have hJ : J.det ≠ 0 := genericInternal_ne_zero G hG
  have hs := genericTutteMatrix_transpose G.toGraph
  have hsJ : J.transpose = -J := by
    ext i j
    exact congrFun (congrFun hs (f i)) (f j)
  have hsD : D.transpose = -D := by
    ext i j
    exact congrFun (congrFun hs (g i)) (g j)
  have hb : Matrix.fromBlocks J C (-C.transpose) D = A.submatrix (Sum.elim f g) (Sum.elim f g) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact (congrFun (congrFun hs (f j)) (g i)).symm
    · rfl
  have hdiff : matrixDiff δ (Matrix.fromBlocks J C (-C.transpose) D) =
      Matrix.fromBlocks J C (-C.transpose) D := by
    rw [hb]
    ext i j
    exact genericTutte_euler G.toGraph (Sum.elim f g i) (Sum.elim f g j)
  have hEuler := schur_differential δ J C D hJ hsJ hsD
  rw [hdiff,responseEmbedding_right J C D hJ] at hEuler
  have hEulerZ : matrixDiff δ Z = Z := by
    change matrixDiff δ Z = _ at hEuler
    rw [responseEmbedding, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows] at hEuler
    simpa using hEuler
  have hzero := matrix_zero_of_rank_zero (fullGraphJacobian G) hr
  have hupper : upperCoordinates Z = 0 := by
    funext q
    have hz : δ (Z q.val.1 q.val.2) = Z q.val.1 q.val.2 :=
      congrFun (congrFun hEulerZ q.val.1) q.val.2
    change Z q.val.1 q.val.2 = 0
    rw [← hz,tutteEulerDerivation_apply]
    apply Finset.sum_eq_zero
    intro e _
    exact congrFun (congrFun hzero q) e
  change Z = 0
  rw [← skewFromUpper_upperCoordinates Z (by norm_num) (skewSchur_transpose J C D hJ hsJ hsD),hupper]
  ext i j
  by_cases h : i < j <;> by_cases h' : j < i <;> simp [skewFromUpper,h,h']

/-- A nonempty terminal state cannot be feasible when the response is zero. -/
theorem feasible_eq_empty_of_rank_zero (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (hr : (fullGraphJacobian G).rank = 0) (X : Finset (Fin k)) :
    Feasible G.toGraph X ↔ X = ∅ := by
  classical
  letI := vertexOrder k n
  let A := genericTutteMatrix G.toGraph
  let f : Fin n → Vertex k n := Sum.inr
  let g : Fin k → Vertex k n := Sum.inl
  have hz : principalSchur A f g = 0 := response_zero_of_rank_zero G hG hr
  constructor
  · intro hx
    by_contra hn
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    letI : Nonempty (↥X) := ⟨⟨t,ht⟩⟩
    let j : (↥X) → Fin k := Subtype.val
    let e : (Fin n ⊕ ↥X) ↪ Vertex k n := ⟨Sum.elim f (g ∘ j),by
      rintro (a|a) (b|b) hab
      · exact congrArg Sum.inl (Sum.inr.inj hab)
      · change Sum.inr a = Sum.inl b.val at hab
        cases hab
      · change Sum.inl a.val = Sum.inr b at hab
        cases hab
      · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj hab))⟩
    have he : Set.range e = retained X := by
      ext v
      constructor
      · rintro ⟨(i|i),rfl⟩
        · trivial
        · exact i.property
      · intro hv
        cases v with
        | inl v => exact ⟨.inr ⟨v,hv⟩,rfl⟩
        | inr v => exact ⟨.inl v,rfl⟩
    have hd : (A.submatrix e e).det ≠ 0 := by
      apply (genericTutte_range_iff G.toGraph e).mpr
      rw [he]
      exact (feasible_iff_matchingOn G.toGraph X).mp hx
    change (A.submatrix (Sum.elim f (g ∘ j)) (Sum.elim f (g ∘ j))).det ≠ 0 at hd
    rw [det_ne_zero_principalSchur_iff A f _ (genericTutteMatrix_transpose G.toGraph)
      (genericInternal_ne_zero G hG),← principalSchur_submatrix A f g j,hz] at hd
    exact hd (by simp)
  · rintro rfl
    exact hG

/-- Return only the labeled terminals. -/
def zeroResponseGraph (k : ℕ) : EdgeListGraph k 0 := ⟨[]⟩

private theorem zeroResponseGraph_feasible (X : Finset (Fin k)) :
    Feasible (zeroResponseGraph k).toGraph X ↔ X = ∅ := by
  rw [feasible_iff_matchingOn]
  constructor
  · rintro ⟨f,_,hf⟩
    by_contra hn
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have ha := (hf (.inl t) ht).1
    simpa [zeroResponseGraph,EdgeListGraph.toGraph] using ha
  · rintro rfl
    refine ⟨id,fun _ => rfl,?_⟩
    rintro (t|i) ht
    · exfalso
      simpa [retained] using ht
    · exact Fin.elim0 i

/-- The zero-rank branch uses a concrete graph of order `k`, preserving all
states of the normalized input. -/
theorem zeroResponseGraph_spec (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (hr : (fullGraphJacobian G).rank = 0) :
    Equivalent G.toGraph (zeroResponseGraph k).toGraph := by
  intro X
  rw [feasible_eq_empty_of_rank_zero G hG hr,zeroResponseGraph_feasible]

/-- On the rank-preserving draw, a selected empty minor justifies the
zero-response reduction. -/
theorem zeroResponseGraph_of_profile (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (P : CertificateProfile G) (hr : P.size = (genericCertificateMatrix G).rank)
    (hz : P.size = 0) : Equivalent G.toGraph (zeroResponseGraph k).toGraph := by
  apply zeroResponseGraph_spec G hG
  rw [← genericCertificate_full_rank G hG,← hr,hz]

/-- In a reduction round an empty maximal profile removes all internal
vertices, with the same strict progress guarantee as the other branches. -/
theorem zeroResponse_round (G : EdgeListGraph k n) (hG : Feasible G.toGraph ∅)
    (P : CertificateProfile G) (hr : P.size = (genericCertificateMatrix G).rank)
    (hz : P.size = 0) (N : ℕ) (hN : k+n ≤ N) (hn : 2 ≤ n) :
    RoundSuccess N ⟨n,G⟩ (some ⟨0,zeroResponseGraph k⟩) := by
  exact ⟨zeroResponseGraph_of_profile G hG P hr hz,
    graphProgress_step N ⟨n,G⟩ ⟨0,zeroResponseGraph k⟩ hN (Or.inl (by simpa using hn))⟩

end MMN.RandomizedQuartic
