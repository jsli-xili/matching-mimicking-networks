/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CertificateIsolation
import MMN.WeightedCuts

/-! # Incidences of the recovered certificate

The exponent of an unordered edge is its weight in the cut search. The
homogeneity identities give the internal degrees and the total terminal
degree of this weighted graph.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Regard exponents on unordered pairs as symmetric edge weights. -/
def exponentEdgeWeights (a : Sym2 V → ℕ) (u v : V) : ℕ := a s(u,v)

theorem exponentEdgeWeights_symm (a : Sym2 V → ℕ) (u v : V) :
    exponentEdgeWeights a u v = exponentEdgeWeights a v u := by
  rw [exponentEdgeWeights,exponentEdgeWeights,Sym2.eq_swap]

private def incidentLabels (v : V) : V ↪ Sym2 V where
  toFun u := s(v,u)
  inj' := by
    intro a b h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1

/-- For an exponent without loops, incidence degree equals weighted graph
 degree. Each edge incident with `v` occurs once in the sum. -/
theorem incidenceWeight_eq_degree (a : Sym2 V →₀ ℕ) (hdiag : ∀ v, a s(v,v) = 0)
    (v : V) : monomialWeight (incidenceWeight v) a =
      weightedDegree (exponentEdgeWeights a) v := by
  classical
  let e := incidentLabels v
  let S := (Finset.univ : Finset V).map e
  let f (z : Sym2 V) := incidenceWeight v z * a z
  have hout (z : Sym2 V) (hz : z ∉ S) : f z = 0 := by
    induction z using Sym2.ind with
    | h x y =>
      have hx : x ≠ v := by
        intro h
        subst x
        exact hz (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,rfl⟩)
      have hy : y ≠ v := by
        intro h
        subst y
        exact hz (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,Sym2.eq_swap⟩)
      simp [f,incidenceWeight,hx,hy]
  have he (u : V) : f (e u) = a s(v,u) := by
    change incidenceWeight v s(v,u) * a s(v,u) = a s(v,u)
    by_cases h : u = v
    · subst u
      rw [hdiag v,mul_zero]
    · simp [incidenceWeight,h]
  calc
    monomialWeight (incidenceWeight v) a = ∑ z : Sym2 V, f z := rfl
    _ = ∑ z ∈ S, f z := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro z _ hz
      exact hout z hz
    _ = ∑ u : V, f (e u) := by simp [S,Finset.sum_map]
    _ = weightedDegree (exponentEdgeWeights a) v := by
      unfold weightedDegree exponentEdgeWeights
      exact Finset.sum_congr rfl fun u _ => he u

/-- Homogeneity gives the weighted degree of every monomial in the support. -/
theorem degree_of_homogeneous_support (Q : MvPolynomial (Sym2 V) ℤ)
    (v : V) (d : ℕ) (h : Q.IsWeightedHomogeneous (incidenceWeight v) d)
    (a : Sym2 V →₀ ℕ) (ha : a ∈ Q.support) (hdiag : ∀ v, a s(v,v) = 0) :
    weightedDegree (exponentEdgeWeights a) v = d := by
  rw [← incidenceWeight_eq_degree a hdiag v]
  have hd := h (MvPolynomial.mem_support_iff.mp ha)
  rw [Finsupp.weight_eq_sum] at hd
  unfold monomialWeight
  -- The grading sum and the monomial weight sum use equivalent finite enumerations.
  convert hd using 1
  apply Finset.sum_congr
  · ext e
    simp
  · intro e _
    simp [nsmul_eq_mul, Nat.mul_comm]

section Graph
variable {k n : ℕ}

/-- All the arithmetic and support constraints needed by the cut solver. -/
def CertificateWeights (G : EdgeListGraph k n) (r : ℕ)
    (w : Vertex k n → Vertex k n → ℕ) : Prop :=
  (∀ a b, w a b = w b a) ∧
  (∀ a b, ¬ G.toGraph.Adj a b → w a b = 0) ∧
  (∀ a ∈ retained (k := k) (n := n) ∅, weightedDegree w a = 2*(k-1)) ∧
  (∑ t : Fin k, weightedDegree w (.inl t)) = 2*r

/-- A support monomial of the selected integral certificate has the
required degrees. -/
theorem certificateWeights_of_support (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (Sym2 (Vertex k n)) ℤ) (a : Sym2 (Vertex k n) →₀ ℕ)
    (ha : a ∈ Q.support)
    (hi : letI := vertexOrder k n
      ∀ v : Fin n, Q.IsWeightedHomogeneous (incidenceWeight (.inr v)) (2*(k-1)))
    (ht : letI := vertexOrder k n
      ∀ t : Fin k, Q.IsWeightedHomogeneous (incidenceWeight (.inl t))
        (∑ i : Fin P.size, ((if (P.rows i).val.1 = t then 1 else 0) +
          (if (P.rows i).val.2 = t then 1 else 0))))
    (hs : ∀ u v : Vertex k n, ¬ G.toGraph.Adj u v → ∀ b ∈ Q.support, b s(u,v) = 0) :
    letI := vertexOrder k n
    CertificateWeights G P.size (exponentEdgeWeights a) := by
  classical
  letI := vertexOrder k n
  have hd (v : Vertex k n) : a s(v,v) = 0 := hs v v G.toGraph.irrefl a ha
  refine ⟨exponentEdgeWeights_symm a,fun u v huv => hs u v huv a ha,?_,?_⟩
  · intro v hv
    cases v with
    | inl t => exact False.elim (by simpa [retained] using hv)
    | inr i => exact degree_of_homogeneous_support Q (.inr i) _ (hi i) a ha hd
  · calc
      _ = ∑ t : Fin k, ∑ i : Fin P.size,
          ((if (P.rows i).val.1 = t then 1 else 0) +
            (if (P.rows i).val.2 = t then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        exact degree_of_homogeneous_support Q (.inl t) _ (ht t) a ha hd
      _ = ∑ i : Fin P.size, ∑ t : Fin k,
          ((if (P.rows i).val.1 = t then 1 else 0) +
            (if (P.rows i).val.2 = t then 1 else 0)) := Finset.sum_comm
      _ = 2*P.size := by simp [Finset.sum_add_distrib,Finset.sum_ite_eq,Nat.mul_comm]

/-- Each exponent is bounded by an incidence degree. The sum of the terminal
incidences gives a convenient bound without counting distinct rows at each
terminal separately. -/
theorem support_exponent_le (G : EdgeListGraph k n) (r : ℕ)
    (a : Sym2 (Vertex k n) →₀ ℕ)
    (hw : letI := vertexOrder k n
      CertificateWeights G r (exponentEdgeWeights a)) (e : Sym2 (Vertex k n)) :
    a e ≤ profileExponentBound k r := by
  classical
  letI := vertexOrder k n
  obtain ⟨_,_,hi,ht⟩ := hw
  induction e using Sym2.ind with
  | h u v =>
    have he : a s(u,v) ≤ weightedDegree (exponentEdgeWeights a) u :=
      Finset.single_le_sum (f := fun z => exponentEdgeWeights a u z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    cases u with
    | inl t =>
      have hle : weightedDegree (exponentEdgeWeights a) (.inl t) ≤
          ∑ t : Fin k, weightedDegree (exponentEdgeWeights a) (.inl t) :=
        Finset.single_le_sum
          (f := fun z : Fin k => weightedDegree (exponentEdgeWeights a) (.inl z))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      rw [ht] at hle
      unfold profileExponentBound
      omega
    | inr i =>
      rw [hi (.inr i) (by trivial)] at he
      unfold profileExponentBound
      omega

end Graph
end MMN.RandomizedQuartic
