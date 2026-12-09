/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.ActualLayout
import MMN.PaddedGraphTransfer

/-!
# Matrix coordinates for a regular layout

Defines the embeddings of boundary, root, and auxiliary vertices into the index type of
the padded matrix.
-/

set_option maxHeartbeats 1000000

namespace MMN
open Matrix
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S I : Set V} {C : OddBarrier G S} {f : V → V} {k : ℕ}

namespace RegularLayout

abbrev Roots (L : RegularLayout (I := I) C f k) := ↥(regularOdd C I f)

/-- Coordinate embeddings for the eliminated and boundary sets. -/
def jEmb (L : RegularLayout (I := I) C f k) : L.J ↪ V :=
  ⟨fun i => L.e (.inl i),fun _ _ h => Sum.inl.inj (L.e.injective h)⟩
def uEmb (L : RegularLayout (I := I) C f k) : (L.Roots ⊕ L.W) ↪ V :=
  ⟨fun u => L.e (.inr (.inl u)),fun _ _ h => Sum.inl.inj (Sum.inr.inj (L.e.injective h))⟩
def rEmb (L : RegularLayout (I := I) C f k) : L.Roots ↪ V :=
  ⟨fun r => L.e (.inr (.inr r)),fun _ _ h => Sum.inr.inj (Sum.inr.inj (L.e.injective h))⟩
def mandEmb (L : RegularLayout (I := I) C f k) : (L.J ⊕ (L.Roots ⊕ L.Roots)) ↪ V where
  toFun z := L.e (paddedMandatoryMap (W := L.W) z)
  inj' := by
    rintro (i | (r | r)) (j | (s | s)) h
    all_goals have h' := L.e.injective h
    all_goals first | cases h' <;> rfl

/-- A state includes all mandatory coordinates and the selected boundary vertices. -/
abbrev BoundaryState (L : RegularLayout (I := I) C f k) (Y : Set V) := {w : L.W // w.val ∈ Y}
noncomputable def stateEmb (L : RegularLayout (I := I) C f k) (Y : Set V) :
    (L.J ⊕ ((L.Roots ⊕ L.BoundaryState Y) ⊕ L.Roots)) ↪ V where
  toFun z := L.e (paddedStateMap (fun w : L.BoundaryState Y => w.val) z)
  inj' := by
    rintro (i | ((r | w) | r)) (j | ((s | z) | s)) h
    all_goals have h' := L.e.injective h
    all_goals first
      | exact congrArg (fun w => Sum.inr (Sum.inl (Sum.inr w)))
          (Subtype.ext (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h'))))
      | cases h' <;> rfl

theorem j_range (L : RegularLayout (I := I) C f k) : Set.range L.jEmb = (L.J : Set V) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; rw [show L.jEmb i = i.val from L.eJ i]; exact i.prop
  · intro hx; exact ⟨⟨x,hx⟩,L.eJ ⟨x,hx⟩⟩

theorem state_range (L : RegularLayout (I := I) C f k) (Y : Set V) (hI : I ⊆ Y) :
    Set.range (L.stateEmb Y) = Y := by
  ext x
  constructor
  · rintro ⟨(i | ((r | w) | r)),rfl⟩
    · change L.e (.inl i) ∈ Y; rw [L.eJ]; exact hI (L.Jinternal i.prop)
    · change L.e (.inr (.inl (.inl r))) ∈ Y; rw [L.eA]
      exact hI (Finset.mem_filter.mp (L.aB r)).2
    · change L.e (.inr (.inl (.inr w.val))) ∈ Y; rw [L.eW]; exact w.prop
    · change L.e (.inr (.inr r)) ∈ Y; rw [L.eR]
      exact hI (L.blockInternal r (L.rootD r))
  · intro hx
    obtain ⟨z,rfl⟩ := L.e.surjective x
    rcases z with i | ((r | w) | r)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inl (.inl r)),rfl⟩
    · have hw : w.val ∈ Y := by rwa [L.eW] at hx
      exact ⟨.inr (.inl (.inr ⟨w,hw⟩)),rfl⟩
    · exact ⟨.inr (.inr r),rfl⟩

theorem j_matching (L : RegularLayout (I := I) C f k) (hf : Function.Involutive f) :
    MatchingOn G (Set.range L.jEmb) := by
  rw [L.j_range]
  exact ⟨f,hf,L.Jmate⟩

theorem mandatory_matching (L : RegularLayout (I := I) C f k) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I) : MatchingOn G (Set.range L.mandEmb) := by
  refine ⟨f,hf,?_⟩
  rintro x ⟨(i | (r | r)),rfl⟩
  · change G.Adj (L.e (.inl i)) (f (L.e (.inl i))) ∧ _
    have h := L.Jmate i.val i.prop
    refine ⟨by simpa only [L.eJ] using h.1,⟨.inl ⟨f i.val,h.2⟩,?_⟩⟩
    change L.e (.inl _) = f (L.e (.inl i))
    simp only [L.eJ]
  · have h := hm (L.a r) (Finset.mem_filter.mp (L.aB r)).2
    refine ⟨?_,⟨.inr (.inr r),?_⟩⟩
    · change G.Adj (L.e (.inr (.inl (.inl r)))) (f (L.e (.inr (.inl (.inl r)))))
      simpa only [L.eA] using h.1
    · change L.e (.inr (.inr r)) = f (L.e (.inr (.inl (.inl r))))
      simp only [L.eA,L.eR]
  · have h := hm (L.a r) (Finset.mem_filter.mp (L.aB r)).2
    refine ⟨?_,⟨.inr (.inl r),?_⟩⟩
    · change G.Adj (L.e (.inr (.inr r))) (f (L.e (.inr (.inr r))))
      rw [L.eR,hf]; exact h.1.symm
    · change L.e (.inr (.inl (.inl r))) = f (L.e (.inr (.inr r)))
      simp only [L.eA,L.eR]
      exact (hf (L.a r)).symm

/-- The layout gives three zero patterns in the matrix of the original graph. -/
theorem j_cross_zero (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (i j : L.J)
    (hne : L.label i ≠ L.label j) : ¬ G.Adj (L.jEmb i) (L.jEmb j) := by
  change ¬ G.Adj (L.e (.inl i)) (L.e (.inl j))
  rw [L.eJ,L.eJ]
  cases hi : L.label i with
  | some r =>
    exact regular_block_no_external_edge C hI r.val ((L.label_iff i r).mp hi)
      (L.Jinternal j.prop) (L.Joutside j.val j.prop)
      (fun h => hne (hi.trans ((L.label_iff j r).mpr h).symm))
  | none =>
    cases hj : L.label j with
    | none => exact False.elim (hne (hi.trans hj.symm))
    | some r =>
      intro h
      exact (regular_block_no_external_edge C hI r.val ((L.label_iff j r).mp hj)
        (L.Jinternal i.prop) (L.Joutside i.val i.prop)
        (fun h => hne (((L.label_iff i r).mpr h).trans hj.symm))) h.symm

theorem jr_cross_zero (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (i : L.J) (r : L.Roots)
    (hne : L.label i ≠ some r) : ¬ G.Adj (L.jEmb i) (L.rEmb r) := by
  change ¬ G.Adj (L.e (.inl i)) (L.e (.inr (.inr r)))
  rw [L.eJ,L.eR]
  intro h
  exact (regular_block_no_external_edge C hI r.val (L.rootD r)
    (L.Jinternal i.prop) (L.Joutside i.val i.prop)
    (fun h => hne ((L.label_iff i r).mpr h))) h.symm

theorem rr_zero (L : RegularLayout (I := I) C f k) (hI : I ⊆ S) (r s : L.Roots) :
    ¬ G.Adj (L.rEmb r) (L.rEmb s) := by
  by_cases he : r = s
  · subst s; exact G.loopless.irrefl _
  · change ¬ G.Adj (L.e (.inr (.inr r))) (L.e (.inr (.inr s)))
    rw [L.eR,L.eR]
    have hs := L.rootD s
    have hi := L.blockInternal s hs
    have hsb : f (L.a s) ∉ internalBarrier C I :=
      fun h => C.Dout s.val _ hs (Finset.mem_filter.mp h).1
    exact regular_block_no_external_edge C hI r.val (L.rootD r) hi hsb
      (fun h => Finset.disjoint_left.mp (C.Ddis r.val s.val (fun h => he (Subtype.ext h))) h hs)

end RegularLayout

end MMN
