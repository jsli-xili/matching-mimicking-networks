/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ProfileReduction
import MMN.CutPrincipalResponse
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Cut weights and principal restrictions

A candidate side is crossed once by the fixed matching. Its edge capacity,
without the matching increment, is the weight of the recovered exponent.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two descriptions of the cut count each unordered crossing edge once. -/
theorem exponentWeight_cutIndicator (D : Finset V) (a : Sym2 V →₀ ℕ) :
    exponentWeight (cutIndicator (D : Set V)) a = MMN.cutWeight (exponentEdgeWeights a) D := by
  classical
  let S := D ×ˢ (Finset.univ \ D)
  let e : V × V → Sym2 V := fun z => s(z.1,z.2)
  have he (z : V × V) (hz : z ∈ S) (z' : V × V) (hz' : z' ∈ S)
      (h : e z = e z') : z = z' := by
    obtain ⟨u,v⟩ := z
    obtain ⟨u',v'⟩ := z'
    have hu := Finset.mem_product.mp hz
    have hu' := Finset.mem_product.mp hz'
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim ((Finset.mem_sdiff.mp hu'.2).2 (h₁ ▸ hu.1))
  have hmem (z : Sym2 V) : z ∈ S.image e ↔ cutIndicator (D : Set V) z = 1 := by
    induction z using Sym2.ind with
    | h u v =>
      constructor
      · intro hz
        obtain ⟨⟨x,y⟩,hxy,h⟩ := Finset.mem_image.mp hz
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        have hy' := (Finset.mem_sdiff.mp hy).2
        rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          simp [cutIndicator,hx,hy']
      · intro hz
        by_cases hu : u ∈ D <;> by_cases hv : v ∈ D
        · simp [cutIndicator,hu,hv] at hz
        · exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr
            ⟨hu,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨(v,u),Finset.mem_product.mpr
            ⟨hv,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩⟩,Sym2.eq_swap⟩
        · simp [cutIndicator,hu,hv] at hz
  have hw (z : Sym2 V) : cutIndicator (D : Set V) z * a z =
      if z ∈ S.image e then a z else 0 := by
    induction z using Sym2.ind with
    | h u v =>
      by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;>
        simp [hmem,cutIndicator,hu,hv]
  have hsum : exponentWeight (cutIndicator (D : Set V)) a =
      ∑ z : Sym2 V, cutIndicator (D : Set V) z * a z := by
    unfold exponentWeight Finsupp.sum
    exact Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
      simp only [Finsupp.notMem_support_iff.mp hz, mul_zero])
  rw [hsum]
  unfold MMN.cutWeight
  simp_rw [hw]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun z => z ∈ S.image e) = S.image e := by ext; simp
  have hinj : Set.InjOn e (S : Set (V × V)) := by
    intro x hx y hy h
    exact he x hx y hy h
  rw [hfilter,Finset.sum_image hinj]
  simp [S,e,exponentEdgeWeights,Finset.sum_product]

variable {k n p : ℕ}

/-- The matching used to form a candidate side witnesses exact order two
of the internal determinant. -/
theorem candidate_singleCrossing (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (B : CutSearch.Vertex k p → Bool) (hB : CutSearch.Candidate B) :
    SingleCrossingMatching G.toGraph (CutSearch.graphCutVertices pair B : Set _) (retained ∅) := by
  classical
  obtain ⟨hT,i,b,j,hji,hin,hout,hpairs,hj⟩ := hB
  let f := fixedPairMate (k := k) pair
  let D := CutSearch.graphCutVertices pair B
  have hm (a : Fin p) (d : Bool) :
      Sum.inr (pair (a,d)) ∈ D ↔ B (.inr (a,d)) = true :=
    CutSearch.mem_graphCutVertices pair B (.inr (a,d))
  refine ⟨f,fixedPairMate_involutive pair,fixedPairMate_matching G.toGraph pair hedge,
    Sum.inr (pair (i,b)),(hm i b).mpr hin,?_,?_⟩
  · change fixedPairMate pair (.inr (pair (i,b))) ∉ D
    rw [fixedPairMate_on_pair,hm,hout]
    decide
  · intro v hv hvout
    obtain ⟨z,rfl⟩ := (CutSearch.pairedVertexEquiv pair).surjective v
    cases z with
    | inl t =>
      have ht := (CutSearch.mem_graphCutVertices pair B (.inl t)).mp hv
      rw [hT t] at ht
      contradiction
    | inr z =>
      obtain ⟨a,d⟩ := z
      change Sum.inr (pair (a,d)) ∈ D at hv
      change fixedPairMate pair (.inr (pair (a,d))) ∉ D at hvout
      rw [fixedPairMate_on_pair] at hvout
      have hi := (hm a d).mp hv
      have ho : B (.inr (a,!d)) ≠ true := fun h => hvout ((hm a (!d)).mpr h)
      by_cases h : a = i
      · subst a
        have hd : d = b := by
          by_contra hdb
          have he : d = !b := by cases b <;> cases d <;> simp_all
          rw [he,hout] at hi
          contradiction
        subst d
        rfl
      · have he : B (.inr (a,!d)) = B (.inr (a,d)) := by
          cases d
          · exact (hpairs a h).symm
          · exact hpairs a h
        exact False.elim (ho (he.trans hi))

/-- A principal determinant indexed by an injection is unchanged when
indexed instead by its range. -/
theorem principalDet_range {U R : Type*} [Fintype U] [DecidableEq U] [CommRing R]
    (A : Matrix V V R) (f : U → V) (hf : Function.Injective f)
    (Y : Set V) [Fintype Y] (hY : Set.range f = Y) :
    (A.submatrix f f).det = (A.submatrix (Subtype.val : Y → V) Subtype.val).det := by
  classical
  let g : U → Y := fun i => ⟨f i, hY ▸ Set.mem_range_self i⟩
  have hgi : Function.Injective g := fun a b h => hf (congrArg Subtype.val h)
  have hgs : Function.Surjective g := by
    intro v
    have hv : (v : V) ∈ Set.range f := hY.symm ▸ v.property
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,Subtype.ext ha⟩
  let e : U ≃ Y := Equiv.ofBijective g ⟨hgi,hgs⟩
  have he : ((A.submatrix (Subtype.val : Y → V) Subtype.val).submatrix e e) = A.submatrix f f := by
    ext i j
    rfl
  rw [← he,Matrix.det_submatrix_equiv_self]

/-- The integral Tutte matrix has the same skew symmetry as its generic image. -/
theorem integerTutte_transpose (G : EdgeListGraph k n) :
    letI := vertexOrder k n
    (integerTutteMatrix G.toGraph).transpose = -integerTutteMatrix G.toGraph := by
  letI := vertexOrder k n
  let A := integerTutteMatrix G.toGraph
  ext1 u v
  change A v u = -A u v
  apply tutteIntegerPolynomialMap_injective (Vertex k n)
  rw [map_neg]
  have h (x y : Vertex k n) : tutteIntegerPolynomialMap _ (A x y) = genericTutteMatrix G.toGraph x y :=
    congrFun (congrFun (integerTutteMatrix_map G.toGraph) x) y
  rw [h v u,h u v]
  exact congrFun (congrFun (genericTutteMatrix_transpose G.toGraph) u) v

/-- Principal blocks on the internal vertices and a chosen terminal family. -/
theorem integerPrincipalBlock (G : EdgeListGraph k n) {U : Type*}
    (g : U → Fin k) :
    letI := vertexOrder k n
    let A := integerTutteMatrix G.toGraph
    let f : Fin n ⊕ U → Vertex k n := Sum.elim Sum.inr (Sum.inl ∘ g)
    Matrix.fromBlocks (A.submatrix Sum.inr Sum.inr) (A.submatrix Sum.inr (Sum.inl ∘ g))
      (-(A.submatrix Sum.inr (Sum.inl ∘ g)).transpose) (A.submatrix (Sum.inl ∘ g) (Sum.inl ∘ g)) =
      A.submatrix f f := by
  letI := vertexOrder k n
  let A := integerTutteMatrix G.toGraph
  have hs := integerTutte_transpose G
  ext1 (i|i) (j|j)
  · rfl
  · rfl
  · exact (congrFun (congrFun hs (.inr j)) (.inl (g i))).symm
  · rfl

end MMN.RandomizedQuartic
