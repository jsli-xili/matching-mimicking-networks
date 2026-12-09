/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.TutteMatrix
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic

/-! # Minimum weight of a Tutte determinant

Restricting to the support of a nonzero coefficient preserves that coefficient.
The support graph therefore has a perfect matching, and each determinant
monomial has incidence degree two. Removing a matching leaves degree one.
This proves the weighted determinant criterion without a cycle-sign involution
or a Pfaffian expansion.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix Classical
open MvPolynomial

section Projection
variable {E : Type*}

/-- Set every variable outside `S` to zero. -/
noncomputable def restrictVariables (S : Set E) :
    MvPolynomial E ℚ →ₐ[ℚ] MvPolynomial E ℚ :=
  (rename (fun e : S => e.val)).comp (killCompl (R := ℚ) Subtype.val_injective)

private theorem range_subtype_val (S : Set E) :
    Set.range (fun e : S => e.val) = S := by
  ext e
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun h => ⟨⟨e,h⟩,rfl⟩⟩

theorem restrictVariables_monomial (S : Set E) (a : E →₀ ℕ) (c : ℚ) :
    restrictVariables S (monomial a c) =
      if ↑a.support ⊆ S then monomial a c else 0 := by
  classical
  let f : S → E := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hr : Set.range f = S := range_subtype_val S
  change rename f (killCompl hf (monomial a c)) = _
  by_cases h : ↑a.support ⊆ S
  · have h' : ↑a.support ⊆ Set.range f := by rwa [hr]
    rw [if_pos h, killCompl_monomial_eq_monomial_comapDomain_of_subset hf c h',
      rename_monomial, Finsupp.mapDomain_comapDomain f hf a h']
  · have h' : ¬ ↑a.support ⊆ Set.range f := by rwa [hr]
    rw [if_neg h, killCompl_monomial_eq_zero_of_not_subset hf c h', map_zero]

theorem restrictVariables_coeff (S : Set E) (P : MvPolynomial E ℚ) (a : E →₀ ℕ) :
    (restrictVariables S P).coeff a = if ↑a.support ⊆ S then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [restrictVariables_monomial]
    by_cases h : ↑b.support ⊆ S <;> by_cases h' : ↑a.support ⊆ S <;>
      by_cases hab : b = a <;> simp_all [coeff_monomial]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split <;> simp

theorem restrictVariables_X (S : Set E) (e : E) :
    restrictVariables S (X e) = if e ∈ S then X e else 0 := by
  classical
  change restrictVariables S (monomial (Finsupp.single e 1) 1) = _
  rw [restrictVariables_monomial]
  simp [MvPolynomial.X]

end Projection

section Graph
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Retain only edges indexed by `S`. -/
def restrictEdges (G : SimpleGraph V) (S : Set (Sym2 V)) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromEdgeSet S

theorem restrictEdges_adj (G : SimpleGraph V) (S : Set (Sym2 V)) (v u : V) :
    (restrictEdges G S).Adj v u ↔ G.Adj v u ∧ s(v,u) ∈ S := by
  change (G.Adj v u ∧ (s(v,u) ∈ S ∧ v ≠ u)) ↔ _
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,h.1.ne⟩⟩

theorem restrictVariables_tutte (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (tutteMatrix G).map (restrictVariables S) = tutteMatrix (restrictEdges G S) := by
  classical
  ext1 v u
  change restrictVariables S (tutteMatrix G v u) = _
  by_cases h : G.Adj v u <;> by_cases hs : s(v,u) ∈ S <;> by_cases ht : v < u <;>
    simp [tutteMatrix, restrictEdges_adj, restrictVariables_X, h, hs, ht]

theorem restrictVariables_det (G : SimpleGraph V) (S : Set (Sym2 V)) :
    restrictVariables S (tutteMatrix G).det = (tutteMatrix (restrictEdges G S)).det := by
  rw [(restrictVariables S).map_det]
  exact congrArg Matrix.det (restrictVariables_tutte G S)

/-- The support of an actual nonzero determinant coefficient contains a perfect
matching. This uses the existing generic Tutte criterion on the restricted graph. -/
theorem coefficient_support_matching (G : SimpleGraph V) (a : Sym2 V →₀ ℕ)
    (ha : (tutteMatrix G).det.coeff a ≠ 0) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.edgeSet ⊆ ↑a.support := by
  classical
  let H := restrictEdges G (↑a.support : Set (Sym2 V))
  have hdet : (tutteMatrix H).det ≠ 0 := by
    intro hz
    have hc := restrictVariables_coeff (↑a.support : Set (Sym2 V)) (tutteMatrix G).det a
    rw [restrictVariables_det, if_pos (show ↑a.support ⊆ (↑a.support : Set (Sym2 V)) from by simp)] at hc
    change (tutteMatrix H).det.coeff a = _ at hc
    rw [hz] at hc
    exact ha (by simpa using hc.symm)
  obtain ⟨M,hM⟩ := (tutteMatrix_det_ne_zero_iff H).mp hdet
  have hle : M.spanningCoe ≤ G := fun v u h =>
    ((restrictEdges_adj G (↑a.support : Set (Sym2 V)) v u).mp h.adj_sub).1
  let N := G.toSubgraph M.spanningCoe hle
  refine ⟨N, ?_, ?_⟩
  · apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro v
    exact (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) v
  · intro e he
    induction e using Sym2.ind with
    | h v u =>
      change M.Adj v u at he
      exact ((restrictEdges_adj G (↑a.support : Set (Sym2 V)) v u).mp he.adj_sub).2

/-- Exponents of a determinant permutation term. -/
noncomputable def permutationExponent (p : Equiv.Perm V) : Sym2 V →₀ ℕ :=
  ∑ v, Finsupp.single s(p v,v) 1

private noncomputable def tutteEntrySign (G : SimpleGraph V) (u v : V) : ℚ := by
  classical
  exact if G.Adj u v then if u < v then 1 else -1 else 0

private theorem tutte_entry_monomial (G : SimpleGraph V) (u v : V) :
    tutteMatrix G u v = monomial (Finsupp.single s(u,v) 1) (tutteEntrySign G u v) := by
  classical
  by_cases h : G.Adj u v <;> by_cases hlt : u < v <;>
    simp [tutteMatrix, tutteEntrySign, h, hlt, X, map_neg]

/-- A nonzero coefficient is contributed by a nonzero permutation term. -/
theorem coefficient_permutation (G : SimpleGraph V) (a : Sym2 V →₀ ℕ)
    (ha : (tutteMatrix G).det.coeff a ≠ 0) :
    ∃ p : Equiv.Perm V, (∀ v, G.Adj (p v) v) ∧ permutationExponent p = a := by
  classical
  rw [Matrix.det_apply', coeff_sum] at ha
  have hex : ∃ p : Equiv.Perm V,
      (↑(↑(Equiv.Perm.sign p) : ℤ) * ∏ v, tutteMatrix G (p v) v : MvPolynomial (Sym2 V) ℚ).coeff a ≠ 0 := by
    by_contra! h
    apply ha
    apply Finset.sum_eq_zero
    intro p _
    exact h p
  obtain ⟨p,hp⟩ := hex
  have hadj : ∀ v, G.Adj (p v) v := by
    intro v
    by_contra h
    have hz : (∏ u, tutteMatrix G (p u) u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (tutteMatrix_apply_of_not_adj h)
    simp [hz] at hp
  have hprod : (∏ v, tutteMatrix G (p v) v) =
      monomial (permutationExponent p) (∏ v, tutteEntrySign G (p v) v) := by
    simp_rw [tutte_entry_monomial]
    exact (monomial_sum_prod Finset.univ (fun v => Finsupp.single s(p v,v) 1)
      (fun v => tutteEntrySign G (p v) v)).symm
  rw [hprod] at hp
  have hs : (↑(↑(Equiv.Perm.sign p) : ℤ) : MvPolynomial (Sym2 V) ℚ) =
      C (↑(↑(Equiv.Perm.sign p) : ℤ) : ℚ) := by simp
  rw [hs, C_mul_monomial, coeff_monomial] at hp
  refine ⟨p,hadj,?_⟩
  by_contra h
  simp [h] at hp

/-- Incidence degree of an edge multiplicity vector at a vertex. -/
def incidenceDegree (x : Sym2 V → ℕ) (v : V) : ℕ := ∑ u, x s(v,u)

/-- A supported permutation enters and leaves every vertex exactly once. -/
theorem permutationExponent_degree (p : Equiv.Perm V) (h : ∀ v, p v ≠ v) (v : V) :
    incidenceDegree (permutationExponent p) v = 2 := by
  classical
  unfold incidenceDegree permutationExponent
  simp only [Finset.sum_apply', Finsupp.single_apply]
  rw [Finset.sum_comm]
  have hinner (i : V) : (∑ u : V, if s(p i,i) = s(v,u) then (1:ℕ) else 0) =
      (if p i = v then 1 else 0) + (if i = v then 1 else 0) := by
    by_cases hp : p i = v
    · have hi : i ≠ v := fun hi => h i (hp.trans hi.symm)
      simp [Sym2.eq_iff, hp, hi]
    · by_cases hi : i = v
      · subst i
        simp [h v]
      · simp [Sym2.eq_iff, hp, hi]
  simp_rw [hinner, Finset.sum_add_distrib]
  have hfirst : (∑ i : V, if p i = v then (1:ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (p.symm v)]
    · simp
    · intro i _ hi
      have hne : p i ≠ v := fun he => hi (p.injective (he.trans (p.apply_symm_apply v).symm))
      simp [hne]
    · simp
  rw [hfirst]
  simp

theorem coefficient_degree (G : SimpleGraph V) (a : Sym2 V →₀ ℕ)
    (ha : (tutteMatrix G).det.coeff a ≠ 0) (v : V) : incidenceDegree a v = 2 := by
  obtain ⟨p,hp,rfl⟩ := coefficient_permutation G a ha
  exact permutationExponent_degree p (fun u => (hp u).ne) v

/-- A nonzero exponent can occur only on a graph edge. -/
theorem coefficient_supported (G : SimpleGraph V) (a : Sym2 V →₀ ℕ)
    (ha : (tutteMatrix G).det.coeff a ≠ 0) {e : Sym2 V} (he : a e ≠ 0) : e ∈ G.edgeSet := by
  classical
  obtain ⟨p,hp,rfl⟩ := coefficient_permutation G a ha
  by_contra hn
  apply he
  unfold permutationExponent
  simp only [Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro i _
  have hm : s(p i,i) ∈ G.edgeSet := hp i
  have hne : s(p i,i) ≠ e := fun heq => hn (heq ▸ hm)
  simp [Finsupp.single_apply, hne]

/-- Unit edge multiplicity of a matching. -/
noncomputable def matchingMultiplicity {G : SimpleGraph V} (M : G.Subgraph) : Sym2 V → ℕ := by
  classical
  exact fun e => if e ∈ M.edgeSet then 1 else 0

theorem matchingMultiplicity_degree {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsPerfectMatching)
    (v : V) : incidenceDegree (matchingMultiplicity M) v = 1 := by
  classical
  obtain ⟨u,hu,huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
  unfold incidenceDegree matchingMultiplicity
  rw [Finset.sum_eq_single u]
  · simp [SimpleGraph.Subgraph.mem_edgeSet, hu]
  · intro w _ hw
    have hn : ¬M.Adj v w := fun h => hw (huniq w h)
    simp [SimpleGraph.Subgraph.mem_edgeSet, hn]
  · simp

/-- A nonnegative integer multiplicity vector of incidence degree one is itself
one perfect matching. -/
theorem degree_one_matching (G : SimpleGraph V) (x : Sym2 V → ℕ)
    (hs : ∀ e, x e ≠ 0 → e ∈ G.edgeSet) (hd : ∀ v, incidenceDegree x v = 1) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ matchingMultiplicity M = x := by
  classical
  let H := restrictEdges G {e | x e ≠ 0}
  have hle : H ≤ G := fun v u h => ((restrictEdges_adj G _ v u).mp h).1
  let M := G.toSubgraph H hle
  have hsingle (v : V) : ∃ u, x s(v,u) ≠ 0 := by
    by_contra! h
    have hz : incidenceDegree x v = 0 := Finset.sum_eq_zero fun u _ => h u
    exact Nat.one_ne_zero ((hd v).symm.trans hz)
  have hbound (v u : V) : x s(v,u) ≤ 1 := by
    have hb : x s(v,u) ≤ ∑ w : V, x s(v,w) :=
      Finset.single_le_sum (f := fun w => x s(v,w)) (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
    exact hb.trans_eq (hd v)
  have hunique (v u w : V) (hu : x s(v,u) ≠ 0) (hw : x s(v,w) ≠ 0) : w = u := by
    by_contra hne
    have hb : x s(v,w) ≤ ∑ z ∈ (Finset.univ.erase u), x s(v,z) :=
      Finset.single_le_sum (f := fun z => x s(v,z)) (fun z _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩)
    have hsum := Finset.sum_erase_add (s := Finset.univ) (f := fun z => x s(v,z)) (Finset.mem_univ u)
    have hdeg := hd v
    unfold incidenceDegree at hdeg
    omega
  refine ⟨M, ?_, ?_⟩
  · apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro v
    obtain ⟨u,hu⟩ := hsingle v
    refine ⟨u, ?_, ?_⟩
    · exact (restrictEdges_adj G _ v u).mpr ⟨hs _ hu,hu⟩
    · intro w hw
      exact hunique v u w hu ((restrictEdges_adj G _ v w).mp hw).2
  · funext e
    induction e using Sym2.ind with
    | h v u =>
      have hadj : M.Adj v u ↔ x s(v,u) ≠ 0 := by
        change H.Adj v u ↔ _
        rw [restrictEdges_adj]
        exact ⟨And.right, fun hx => ⟨hs _ hx,hx⟩⟩
      by_cases hx : x s(v,u) = 0
      · simp [matchingMultiplicity, SimpleGraph.Subgraph.mem_edgeSet, hadj, hx]
      · have he : x s(v,u) = 1 := by have := hbound v u; omega
        simp [matchingMultiplicity, SimpleGraph.Subgraph.mem_edgeSet, hadj, hx, he]

/-- Every nonzero determinant coefficient splits into two perfect matchings,
with multiplicity (the two matchings may coincide). -/
theorem coefficient_two_matchings (G : SimpleGraph V) (a : Sym2 V →₀ ℕ)
    (ha : (tutteMatrix G).det.coeff a ≠ 0) :
    ∃ M N : G.Subgraph, M.IsPerfectMatching ∧ N.IsPerfectMatching ∧
      ∀ e, a e = matchingMultiplicity M e + matchingMultiplicity N e := by
  classical
  obtain ⟨M,hM,hsub⟩ := coefficient_support_matching G a ha
  let x : Sym2 V → ℕ := fun e => a e - matchingMultiplicity M e
  have hle (e : Sym2 V) : matchingMultiplicity M e ≤ a e := by
    by_cases he : e ∈ M.edgeSet
    · have hn := Finsupp.mem_support_iff.mp (hsub he)
      simp [matchingMultiplicity, he]; omega
    · simp [matchingMultiplicity, he]
  have hadd (e : Sym2 V) : a e = matchingMultiplicity M e + x e := by
    have := hle e
    dsimp [x]
    omega
  have hd (v : V) : incidenceDegree x v = 1 := by
    have h := coefficient_degree G a ha v
    have hm := matchingMultiplicity_degree M hM v
    unfold incidenceDegree at *
    have hsum : (∑ u : V, a s(v,u)) = ∑ u : V, (matchingMultiplicity M s(v,u) + x s(v,u)) :=
      Finset.sum_congr rfl fun u _ => hadd _
    rw [Finset.sum_add_distrib] at hsum
    omega
  obtain ⟨N,hN,hx⟩ := degree_one_matching G x (fun e he =>
    coefficient_supported G a ha (by intro hz; apply he; simp [x,hz])) hd
  exact ⟨M,N,hM,hN,fun e => by rw [hx]; exact hadd e⟩

variable [Fintype (Sym2 V)]

/-- Weight of an edge multiplicity vector. -/
def edgeMultiplicityWeight (w x : Sym2 V → ℕ) : ℕ := ∑ e, w e * x e

theorem coefficient_weight_lower (G : SimpleGraph V) (w : Sym2 V → ℕ) (m : ℕ)
    (hmin : ∀ M : G.Subgraph, M.IsPerfectMatching → m ≤ edgeMultiplicityWeight w (matchingMultiplicity M))
    (a : Sym2 V →₀ ℕ) (ha : (tutteMatrix G).det.coeff a ≠ 0) :
    2*m ≤ edgeMultiplicityWeight w a := by
  obtain ⟨M,N,hM,hN,hadd⟩ := coefficient_two_matchings G a ha
  have he : edgeMultiplicityWeight w a = edgeMultiplicityWeight w (matchingMultiplicity M) +
      edgeMultiplicityWeight w (matchingMultiplicity N) := by
    unfold edgeMultiplicityWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← mul_add, ← hadd]
  have h₁ := hmin M hM
  have h₂ := hmin N hN
  omega

/-- A perfect matching contributes its squared monomial with nonzero coefficient.
Restrict first to the matching graph, then compare coefficients. -/
theorem matching_weight_attained (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ a : Sym2 V →₀ ℕ, (tutteMatrix G).det.coeff a ≠ 0 ∧
      edgeMultiplicityWeight w a = 2 * edgeMultiplicityWeight w (matchingMultiplicity M) := by
  classical
  let H := restrictEdges G M.edgeSet
  have hH : ∀ v u, H.Adj v u ↔ M.Adj v u := by
    intro v u
    rw [restrictEdges_adj, SimpleGraph.Subgraph.mem_edgeSet]
    exact ⟨And.right, fun h => ⟨h.adj_sub,h⟩⟩
  have htop : (⊤ : H.Subgraph).IsPerfectMatching := by
    apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro v
    change ∃! u, H.Adj v u
    simpa only [hH] using (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v)
  have hdet := tutteMatrix_det_ne_zero_of_perfectMatching htop
  obtain ⟨a,ha⟩ := MvPolynomial.exists_coeff_ne_zero hdet
  have hc := restrictVariables_coeff M.edgeSet (tutteMatrix G).det a
  rw [restrictVariables_det] at hc
  change (tutteMatrix H).det.coeff a = _ at hc
  have hsub : ↑a.support ⊆ M.edgeSet := by
    by_contra hn
    rw [if_neg hn] at hc
    exact ha hc
  rw [if_pos hsub] at hc
  refine ⟨a, fun hz => ha (hc.trans hz), ?_⟩
  have hpoint (e : Sym2 V) : a e = 2 * matchingMultiplicity M e := by
    induction e using Sym2.ind with
    | h v u =>
      by_cases hm : M.Adj v u
      · have hdeg := coefficient_degree H a ha v
        have hzero (z : V) (hz : z ≠ u) : a s(v,z) = 0 := by
          by_contra hn
          have he := coefficient_supported H a ha hn
          have hM' := (hH v z).mp he
          obtain ⟨b,hb,huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
          exact hz ((huniq z hM').trans (huniq u hm).symm)
        unfold incidenceDegree at hdeg
        rw [Finset.sum_eq_single u (fun z _ hz => hzero z hz) (by simp)] at hdeg
        simp [matchingMultiplicity, SimpleGraph.Subgraph.mem_edgeSet, hm, hdeg]
      · have hz : a s(v,u) = 0 := by
          by_contra hn
          exact hm ((hH v u).mp (coefficient_supported H _ ha hn))
        simp [matchingMultiplicity, SimpleGraph.Subgraph.mem_edgeSet, hm, hz]
  unfold edgeMultiplicityWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [hpoint]
  ring

end Graph
end MMN.RandomizedQuartic
