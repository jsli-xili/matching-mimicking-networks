/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.TightCutEnumeration
import MMN.WeightedRepair

/-! # Cut search in the coordinates of a fixed internal matching -/

namespace MMN.RandomizedQuartic.CutSearch
open scoped BigOperators

/-- Index the original graph through the supplied internal pairing. -/
def pairedVertexEquiv {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n) :
    Vertex k p ≃ MMN.Vertex k n :=
  Equiv.sumCongr (Equiv.refl _) pair

/-- Translate a set of original vertices into a cut side. -/
def pairedSide {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n) (D : Finset (MMN.Vertex k n)) :
    Vertex k p → Bool :=
  fun u => decide (pairedVertexEquiv pair u ∈ D)

/-- Translate a cut side back into the original graph. -/
def graphCutVertices {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n) (B : Vertex k p → Bool) :
    Finset (MMN.Vertex k n) :=
  Finset.univ.filter fun u => B ((pairedVertexEquiv pair).symm u)

@[simp] theorem graphCutVertices_pairedSide {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (D : Finset (MMN.Vertex k n)) : graphCutVertices pair (pairedSide pair D) = D := by
  ext u
  simp [graphCutVertices, pairedSide]

@[simp] theorem pairedSide_graphCutVertices {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (B : Vertex k p → Bool) : pairedSide pair (graphCutVertices pair B) = B := by
  funext u
  cases h : B u <;> simp [graphCutVertices, pairedSide, h]

private def matchingArc {k p : ℕ} : Vertex k p → Vertex k p → ℕ
  | .inl _, _ => 0
  | .inr (i,b), v => if v = .inr (i,!b) then 1 else 0

/-- Add one unit on each orientation of the fixed internal matching. -/
def pairedCapacity {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (w : MMN.Vertex k n → MMN.Vertex k n → ℕ) (u v : Vertex k p) : ℕ :=
  w (pairedVertexEquiv pair u) (pairedVertexEquiv pair v) + matchingArc u v

private theorem matchingArc_cutWeight {k p : ℕ} (B : Vertex k p → Bool)
    (hB : Candidate B) : cutWeight matchingArc B = 1 := by
  obtain ⟨_,i,b,j,hji,hin,hout,hpairs,_⟩ := hB
  have hrow (a : Fin p) (d : Bool) :
      (∑ v, if B (.inr (a,d)) && !B v then matchingArc (.inr (a,d)) v else 0) =
        if B (.inr (a,d)) && !B (.inr (a,!d)) then 1 else 0 := by
    rw [Finset.sum_eq_single (Sum.inr (a,!d))]
    · simp [matchingArc]
    · intro v _ hv
      simp [matchingArc, hv]
    · simp
  unfold cutWeight
  rw [Finset.sum_eq_single (Sum.inr (i,b))]
  · rw [hrow, hin, hout]
    rfl
  · intro u _ hu
    cases u with
    | inl t => simp [matchingArc]
    | inr z =>
      obtain ⟨a,d⟩ := z
      rw [hrow]
      by_cases ha : a = i
      · subst a
        have hdb : d ≠ b := fun he => hu (by rw [he])
        have hd : d = !b := by cases d <;> cases b <;> simp_all
        rw [hd, hout]
        rfl
      · have he : B (.inr (a,d)) = B (.inr (a,!d)) := by
          cases d
          · exact hpairs a ha
          · exact (hpairs a ha).symm
        rw [he]
        cases B (.inr (a,!d)) <;> rfl
  · simp

private theorem reindexed_cut_weight {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (w : MMN.Vertex k n → MMN.Vertex k n → ℕ) (B : Vertex k p → Bool) :
    cutWeight (fun u v => w (pairedVertexEquiv pair u) (pairedVertexEquiv pair v)) B =
      MMN.cutWeight w (graphCutVertices pair B) := by
  let e : Vertex k p ≃ MMN.Vertex k n := pairedVertexEquiv pair
  let D := graphCutVertices pair B
  have hfun (u v : Vertex k p) :
      (if B u && !B v then w (e u) (e v) else 0) =
        if e u ∈ D then if e v ∉ D then w (e u) (e v) else 0 else 0 := by
    cases hu : B u <;> cases hv : B v <;> simp [D, e, graphCutVertices, hu, hv]
  unfold cutWeight MMN.cutWeight
  change (∑ u : Vertex k p, ∑ v : Vertex k p, if B u && !B v then w (e u) (e v) else 0) = _
  have hsum (u : Vertex k p) :
      (∑ v : Vertex k p, if e u ∈ D then if e v ∉ D then w (e u) (e v) else 0 else 0) =
        if e u ∈ D then (∑ v : Vertex k p, if e v ∉ D then w (e u) (e v) else 0) else 0 := by
    by_cases h : e u ∈ D <;> simp [h]
  simp_rw [hfun, hsum]
  rw [← Finset.sum_filter]
  change (∑ u ∈ Finset.univ.filter (fun u => e u ∈ D),
      ∑ v : Vertex k p, if e v ∉ D then w (e u) (e v) else 0) = _
  have hinner (u : Vertex k p) :
      (∑ v : Vertex k p, if e v ∉ D then w (e u) (e v) else 0) =
        ∑ v ∈ Finset.univ \ D, w (e u) v := by
    have h := Fintype.sum_equiv e (fun v => if e v ∉ D then w (e u) (e v) else 0)
      (fun v => if v ∉ D then w (e u) v else 0) (by intro; rfl)
    have hfilter : Finset.univ.filter (fun v => v ∉ D) = Finset.univ \ D := by ext; simp
    rw [h, ← Finset.sum_filter, hfilter]
  simp_rw [hinner]
  rw [Finset.sum_filter]
  have h := Fintype.sum_equiv e (fun u => if e u ∈ D then ∑ v ∈ Finset.univ \ D, w (e u) v else 0)
    (fun u => if u ∈ D then ∑ v ∈ Finset.univ \ D, w u v else 0) (by intro; rfl)
  have hfilter : Finset.univ.filter (fun u => u ∈ D) = D := by ext; simp
  rw [h, ← Finset.sum_filter, hfilter]

/-- A candidate cut crosses one fixed matching edge. Its capacity is its
original graph weight plus one. -/
theorem pairedCapacity_cutWeight {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (w : MMN.Vertex k n → MMN.Vertex k n → ℕ) (B : Vertex k p → Bool)
    (hB : Candidate B) :
    cutWeight (pairedCapacity pair w) B = MMN.cutWeight w (graphCutVertices pair B) + 1 := by
  let w' : Vertex k p → Vertex k p → ℕ := fun u v => w (pairedVertexEquiv pair u) (pairedVertexEquiv pair v)
  have hsplit (u v : Vertex k p) :
      (if B u && !B v then pairedCapacity pair w u v else 0) =
        (if B u && !B v then w' u v else 0) + (if B u && !B v then matchingArc u v else 0) := by
    by_cases h : (B u && !B v) = true <;> simp [h, pairedCapacity, w']
  have h : cutWeight (pairedCapacity pair w) B = cutWeight w' B + cutWeight matchingArc B := by
    unfold cutWeight
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [h, reindexed_cut_weight pair w B, matchingArc_cutWeight B hB]

/-- Every nonsingleton regular odd block is among the cuts scanned by the solver. -/
theorem regularBlock_candidate {k n p : ℕ} (G : SimpleGraph (MMN.Vertex k n))
    (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ i, G.Adj (.inr (pair (i,false))) (.inr (pair (i,true))))
    {X : Finset (Fin k)} (C : OddBarrier G (retained X)) (c : Fin C.m)
    (hc : c ∈ regularOdd C (retained ∅) (fixedPairMate pair))
    (hlarge : (C.D c).card ≠ 1) :
    Candidate (pairedSide pair (C.D c)) := by
  classical
  let f := fixedPairMate (k := k) pair
  let D := C.D c
  have hf : Function.Involutive f := fixedPairMate_involutive (k := k) pair
  have hm := fixedPairMate_matching G pair hedge
  have hinternal : (retained (k := k) (n := n) ∅) ⊆ retained X := by
    intro x hx
    cases x with
    | inl t => simp [retained] at hx
    | inr i => trivial
  obtain ⟨a, hcross, ha, hra, hD, _⟩ := regular_odd_root C hinternal f hf hm c hc
  have haOutside : a ∉ D := fun h => C.Dout c a h (Finset.mem_filter.mp ha).1
  have hunique (x : MMN.Vertex k n) (hx : x ∈ D) (hout : f x ∉ D) : x = f a := by
    have hmate := hm x (hD hx)
    have hbar : f x ∈ C.B := by
      by_contra hb
      exact hout (C.Dclosed c x hx (f x) (hinternal hmate.2) hmate.1 hb)
    have hcrossing : f x ∈ crossingEndpoints C (retained ∅) f c :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbar, hmate.2⟩, by simpa [hf x] using hx⟩
    have he : f x = a := by simpa [hcross] using hcrossing
    simpa [hf x] using congrArg f he
  have hnonroot : ∃ x ∈ D, x ≠ f a := by
    by_contra! h
    apply hlarge
    have hD' : D = {f a} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => h x hx, fun hx => hx.symm ▸ hra⟩
    change D.card = 1
    rw [hD', Finset.card_singleton]
  let e : Vertex k p ≃ MMN.Vertex k n := pairedVertexEquiv pair
  have hindex (x : MMN.Vertex k n) (hx : x ∈ D) :
      ∃ i b, x = e (.inr (i,b)) := by
    cases x with
    | inl t =>
      have h := hD hx
      simp [retained] at h
    | inr v =>
      obtain ⟨⟨j,d⟩, rfl⟩ := pair.surjective v
      exact ⟨j,d,rfl⟩
  obtain ⟨i,b,hroot⟩ := hindex (f a) hra
  have hmate (i : Fin p) (b : Bool) : f (e (.inr (i,b))) = e (.inr (i,!b)) :=
    fixedPairMate_on_pair pair i b
  have hrootMate : e (.inr (i,!b)) = a := by
    rw [← hmate, ← hroot, hf]
  have hpair (j : Fin p) (d : Bool) (hj : j ≠ i) (hx : e (.inr (j,d)) ∈ D) :
      e (.inr (j,!d)) ∈ D := by
    by_contra hn
    have he := hunique (e (.inr (j,d))) hx (by rwa [hmate])
    rw [hroot] at he
    exact hj (congrArg Prod.fst (Sum.inr_injective (e.injective he)))
  obtain ⟨x,hxD,hxneq⟩ := hnonroot
  obtain ⟨j,d,hx⟩ := hindex x hxD
  have hji : j ≠ i := by
    intro he
    subst j
    by_cases hdb : d = b
    · subst d
      exact hxneq (hx.trans hroot.symm)
    · have hnot : d = !b := by cases b <;> cases d <;> simp_all
      exact haOutside (hx.trans (hnot.symm ▸ hrootMate) ▸ hxD)
  have hj : e (.inr (j,false)) ∈ D := by
    rw [hx] at hxD
    cases d
    · exact hxD
    · exact hpair j true hji hxD
  refine ⟨?_, i, b, j, hji, ?_, ?_, ?_, ?_⟩
  · intro t
    have ht : e (.inl t) ∉ D := by
      intro ht
      have := hD ht
      change (Sum.inl t : MMN.Vertex k n) ∈ retained (∅ : Finset (Fin k)) at this
      simp [retained] at this
    change decide (e (.inl t) ∈ D) = false
    exact decide_eq_false ht
  · change decide (e (.inr (i,b)) ∈ D) = true
    exact decide_eq_true (hroot ▸ hra)
  · change decide (e (.inr (i,!b)) ∈ D) = false
    exact decide_eq_false (hrootMate.symm ▸ haOutside)
  · intro j hj
    change decide (e (.inr (j,false)) ∈ D) = decide (e (.inr (j,true)) ∈ D)
    exact decide_eq_decide.mpr ⟨hpair j false hj, hpair j true hj⟩
  · change decide (e (.inr (j,false)) ∈ D) = true
    exact decide_eq_true hj

end MMN.RandomizedQuartic.CutSearch
