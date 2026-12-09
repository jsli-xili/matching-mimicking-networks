/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ProfileWeightRecovery
import MMN.ZeroResponse
import MMN.NumericCloneResponse

/-! # Reduction from a numerical profile

The zero profile needs no isolation. Otherwise, the recovered edge weights
are passed to the cut search and the numerical clone reduction.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators
variable {k n p : ℕ}

def reduceFromProfile (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ)
    (w : EdgeLabel k n → ℕ) (y : EdgeLabel k n → ℤ) (S : ℕ)
    (z : Sym2 (CloneVertex k n p) → ℤ) : Option (GraphWithSize k) :=
  if P.size = 0 then some ⟨0,zeroResponseGraph k⟩ else do
    let f ← recoverProfile G P w y S
    reduceWithCloneDraw G pair (exponentEdgeWeights f) P.size x z

/-- For a successfully recovered profile the degree and support constraints
follow from the integral certificate. The cut lower bound and the tight
cut slice condition are the remaining algebraic inputs to this reduction. -/
theorem reduceFromProfile_positive (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hP : selectCertificateProfile G x = some P)
    (hr : P.size = (genericCertificateMatrix G).rank) (hz : P.size ≠ 0)
    (N : ℕ) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hx : edgeListPrincipalGood G x) (w : EdgeLabel k n → ℕ) (hw : ∀ e, 0 < w e)
    (y : EdgeLabel k n → ℤ) (S : ℕ) (hS : 1 ≤ S) (hy : ∀ e, (y e).natAbs ≤ S)
    (hgood : ProfileQueriesGood G P w y) (f : EdgeLabel k n → ℕ)
    (hf : recoverProfile G P w y S = some f)
    (hlower : ∀ B, CutSearch.Candidate B → 2*(k-1)+1 ≤
      CutSearch.cutWeight (CutSearch.pairedCapacity pair (exponentEdgeWeights f)) B)
    (hs : ∀ q B, CutSearch.findTightCut (CutSearch.pairedCapacity pair (exponentEdgeWeights f))
        (2*(k-1)+1) = some (some (q,B)) → CutSlices G (CutSearch.graphCutVertices pair B))
    (z : Sym2 (CloneVertex k n p) → ℤ) (hz' : pairedCloneGood G pair z) :
    RoundSuccess N ⟨n,G⟩ (reduceFromProfile G pair P x w y S z) := by
  classical
  letI := vertexOrder k n
  have hr' : P.size ≤ k.choose 2 := by
    rw [hr]
    exact (Matrix.rank_le_card_height _).trans (by simpa using card_upperPair_le (Fin k))
  have hk : 2 ≤ k := by
    by_contra hn
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with he | he <;> simp [he] at hr' <;> omega
  obtain ⟨Q,a,hQ,hid,ha,he,hcert⟩ := recoverProfile_spec G x hG P hP w hw y S hS hy hgood f hf
  obtain ⟨hsym,hsupp,hdeg,hterm⟩ := hcert
  have hrun : reduceFromProfile G pair P x w y S z =
      reduceWithCloneDraw G pair (exponentEdgeWeights f) P.size x z := by
    simp [reduceFromProfile,hz,hf]
  rw [hrun]
  exact reduceWithCloneDraw_spec G pair hedge (exponentEdgeWeights f) P.size N hk hr' hN hlarge
    hsym hsupp hdeg hterm.le hlower x hx hs z hz' hG

end MMN.RandomizedQuartic
