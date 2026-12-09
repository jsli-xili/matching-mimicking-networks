/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedConstruction
import MMN.DyadicSampling

/-! # Sampling and extracting internal matchings

The unordered edge labels are embedded in a square of vertex labels. This
allows the same binary sampling representation to serve every principal
minor without enumerating the family of feasible states.
-/

namespace MMN.RandomizedQuartic
open EdgeListGraph

variable {k n : ℕ}

private def orderedEndpoints {m : ℕ} (a b : Fin m) : Fin m × Fin m :=
  (min a b,max a b)

private theorem orderedEndpoints_eq {m : ℕ} {a b c d : Fin m}
    (h : orderedEndpoints a b = orderedEndpoints c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · left
    simpa [orderedEndpoints,min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h
  · right
    simpa [orderedEndpoints,min_eq_left hab,max_eq_right hab,min_eq_right hdc,max_eq_left hdc] using h
  · right
    have he : b = c ∧ a = d := by
      simpa [orderedEndpoints,min_eq_right hba,max_eq_left hba,min_eq_left hcd,max_eq_right hcd] using h
    exact ⟨he.2,he.1⟩
  · left
    have he : b = d ∧ a = c := by
      simpa [orderedEndpoints,min_eq_right hba,max_eq_left hba,min_eq_right hdc,max_eq_left hdc] using h
    exact ⟨he.2,he.1⟩

/-- Use a fixed square of labels for the unordered edges, including unused
coordinates. No enumeration of quotient representatives is needed. -/
def unorderedIndex {V : Type*} {m : ℕ} (e : V ↪ Fin m) : Sym2 V ↪ Fin (m*m) where
  toFun := Sym2.lift ⟨fun a b => finProdFinEquiv (orderedEndpoints (e a) (e b)),
    fun a b => by simp [orderedEndpoints,min_comm,max_comm]⟩
  inj' := by
    intro a b hab
    induction a using Sym2.ind with
    | h u v =>
      induction b using Sym2.ind with
      | h x y =>
        change finProdFinEquiv (orderedEndpoints (e u) (e v)) =
          finProdFinEquiv (orderedEndpoints (e x) (e y)) at hab
        rcases orderedEndpoints_eq (finProdFinEquiv.injective hab) with h | h
        · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective h.1,e.injective h.2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective h.1,e.injective h.2⟩)

def drawIndexed {E : Type*} {m width : ℕ} (e : E ↪ Fin m)
    (tape : Seed (m*width)) : E → ℤ :=
  drawDyadic m width tape ∘ e

/-- The zero bound is preserved when the polynomial variables are embedded
into the larger index set. -/
theorem dyadic_indexed_bad_count {E : Type*} {m width : ℕ} (e : E ↪ Fin m)
    (p : MvPolynomial E ℤ) (hp : p ≠ 0) :
    (Finset.univ.filter (fun tape : Seed (m*width) =>
      MvPolynomial.eval (drawIndexed e tape) p = 0)).card * 2^width ≤
      p.totalDegree * Fintype.card (Seed (m*width)) := by
  classical
  let q := MvPolynomial.rename e p
  have hq : q ≠ 0 := by
    intro hz
    apply hp
    apply MvPolynomial.rename_injective e e.injective
    simpa [q] using hz
  have he (tape : Seed (m*width)) : MvPolynomial.eval (drawDyadic m width tape) q =
      MvPolynomial.eval (drawIndexed e tape) p := by
    simp [q,drawIndexed,MvPolynomial.eval_rename]
  have h := dyadic_polynomial_bad_count (width := width) q hq
  simp only [he] at h
  exact h.trans (Nat.mul_le_mul_right _ (MvPolynomial.totalDegree_rename_le e p))

def edgeLabelIndex (k n : ℕ) : Sym2 (Vertex k n) ↪ Fin ((k+n)*(k+n)) :=
  unorderedIndex (finSumFinEquiv : Vertex k n ≃ Fin (k+n)).toEmbedding

def drawEdges (k n width : ℕ) (tape : Seed (((k+n)*(k+n))*width)) :
    Sym2 (Vertex k n) → ℤ := drawIndexed (edgeLabelIndex k n) tape

noncomputable def principalFailureDraws (G : EdgeListGraph k n) (width : ℕ) :
    Finset (Seed (((k+n)*(k+n))*width)) := by
  classical
  exact Finset.univ.filter (fun tape => ¬ edgeListPrincipalGood G (drawEdges k n width tape))

/-- One tape protects every induced matching query made on this graph. -/
theorem principalFailureDraws_bound (G : EdgeListGraph k n) (width : ℕ) :
    (principalFailureDraws G width).card * 2^width ≤
      ((k+n)*2^(k+n)) * Fintype.card (Seed (((k+n)*(k+n))*width)) := by
  classical
  letI := vertexOrder k n
  letI := edgeListAdjDecidable G
  let P := principalProduct G.toGraph
  let Z := Finset.univ.filter (fun tape : Seed (((k+n)*(k+n))*width) =>
    MvPolynomial.eval (drawEdges k n width tape) P = 0)
  have hs : principalFailureDraws G width ⊆ Z := by
    intro tape ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    have hg := principalProduct_good G.toGraph (drawEdges k n width tape) hn
    exact (Finset.mem_filter.mp ht).2 hg
  have h := dyadic_indexed_bad_count (width := width) (edgeLabelIndex k n) P
    (principalProduct_ne_zero G.toGraph)
  change Z.card * 2^width ≤ _ at h
  have hd : P.totalDegree ≤ (k+n)*2^(k+n) := by
    simpa [P,Vertex] using principalProduct_degree G.toGraph
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hs)).trans
    (h.trans (Nat.mul_le_mul_right _ hd))

/-- A pairing in the coordinates used by the cut solver. -/
abbrev InternalPairing (n : ℕ) := Σ p : ℕ, Fin p × Bool ≃ Fin n

def pairingFromPartner (f : Fin n → Fin n) : Option (InternalPairing n) :=
  if h : ∀ i, f (f i) = i then
    if hn : ∀ i, i ≠ f i then some ⟨_,pairingOfPartner f h hn⟩ else none
  else none

def extractInternalPairing (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ) :
    Option (InternalPairing n) :=
  ((extractMatching (fun _ => edgeListPrincipalDecision G x) G
    (vertices k n) (retainedVertices ∅)).partner).bind
    (fun f => pairingFromPartner (internalPartnerOf f))

/-- Self-reduction with integer determinant queries returns the internal
matching used in each reduction round. -/
theorem extractInternalPairing_spec (G : EdgeListGraph k n) (x : Sym2 (Vertex k n) → ℤ)
    (hx : edgeListPrincipalGood G x) (hnorm : Feasible G.toGraph ∅) :
    ∃ M, extractInternalPairing G x = some M ∧
      ∀ j, G.toGraph.Adj (.inr (M.2 (j,false))) (.inr (M.2 (j,true))) := by
  have hm : MatchingOn G.toGraph
      ((retainedVertices (∅ : Finset (Fin k)) : Finset (Vertex k n)) : Set (Vertex k n)) := by
    rw [coe_retainedVertices]
    exact (feasible_iff_matchingOn _ _).mp hnorm
  obtain ⟨f,hf,hpart⟩ := extractMatching_spec_on (fun _ => edgeListPrincipalDecision G x) G
    (edgeListPrincipalDecision_complete G x hx) (vertices k n) (retainedVertices ∅)
    (fun v _ => mem_vertices v) hm
  let g := internalPartnerOf f
  obtain ⟨hi,ha⟩ := internalPartnerOf_spec G f hpart
  have hne : ∀ i, i ≠ g i := by
    intro i he
    exact (ha i).ne (congrArg Sum.inr he)
  refine ⟨⟨_,pairingOfPartner g hi hne⟩,?_ ,fun j => pairingOfPartner_edge G g hi hne ha j⟩
  have hgi : ∀ i, g (g i) = i := hi
  unfold extractInternalPairing
  rw [hf]
  change pairingFromPartner g = _
  simp only [pairingFromPartner, dif_pos hgi, dif_pos hne]

theorem internalPairing_order (M : InternalPairing n) : n = 2*M.1 := by
  have h := Fintype.card_congr M.2
  simpa [Nat.mul_comm] using h.symm

theorem internalPairing_large (M : InternalPairing n) (h : normalizedInternalBound k < n) :
    k.choose 2*(2*k*(k-2)+k.choose 2) < M.1 := by
  rw [internalPairing_order M] at h
  unfold normalizedInternalBound at h
  have he : 2*k.choose 2*(2*k*(k-2)+k.choose 2) =
      2*(k.choose 2*(2*k*(k-2)+k.choose 2)) := by ring
  rw [he] at h
  omega

end MMN.RandomizedQuartic
