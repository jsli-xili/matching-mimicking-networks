/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.SingleBlock

/-!
# Contraction along a single matching edge

Root replacement preserves exactly the states that admit a perfect matching
using one edge of the cut. This identifies the graph operation with the terms
of lowest cut degree in the Pfaffian expansion.
-/

namespace MMN
open scoped Classical

variable {V : Type*} [LinearOrder V]

/-- A perfect matching that crosses the boundary of `D` once. -/
def SingleCrossingMatching (G : SimpleGraph V) (D Y : Set V) : Prop :=
  ∃ f : V → V, Function.Involutive f ∧
    (∀ x ∈ Y, G.Adj x (f x) ∧ f x ∈ Y) ∧
    ∃ a ∈ D, f a ∉ D ∧ ∀ x ∈ D, f x ∉ D → x = a

/-- A matching with one crossing edge projects to the root quotient. -/
theorem SingleCrossingMatching.rootQuotient {G : SimpleGraph V} {D Y : Set V}
    (hm : SingleCrossingMatching G D Y) (hD : D ⊆ Y) {r : V} (hr : r ∈ D) :
    MatchingOn (rootQuotient G D r) (rootState D r Y) := by
  obtain ⟨f, hf, hmatch, a, ha, hout, hunique⟩ := hm
  let w := f a
  have hw : w ∈ Y := (hmatch a (hD ha)).2
  have hfw : f w = a := hf a
  have hlocal : MatchingOn G (D ∪ {w}) := by
    refine ⟨f, hf, fun x hx => ⟨(hmatch x ?_).1, ?_⟩⟩
    · rcases hx with hx | hx
      · exact hD hx
      · rwa [Set.mem_singleton_iff.mp hx]
    · rcases hx with hx | hx
      · by_cases h : f x ∈ D
        · exact Or.inl h
        · exact Or.inr (congrArg f (hunique x hx h))
      · exact Or.inl ((Set.mem_singleton_iff.mp hx).symm ▸ (hfw.symm ▸ ha))
  have hadj := (rootQuotient_adj_root G D r hr hout).mpr hlocal
  have hr' : r ∈ rootState D r Y := ⟨hD hr, Or.inr rfl⟩
  have hw' : w ∈ rootState D r Y := ⟨hw, Or.inl hout⟩
  apply matchingOn_insert_pair hadj hr' hw'
  refine ⟨f, hf, fun x hx => ?_⟩
  have hxD : x ∉ D := hx.1.2.resolve_right hx.2.1
  have hfD : f x ∉ D := by
    intro h
    have hfa : f x = a := hunique (f x) h (by rwa [hf])
    exact hx.2.2 (hf.injective (hfa.trans hfw.symm))
  have hfr : f x ≠ r := fun h => hfD (h.symm ▸ hr)
  have hneq : f x ≠ w := fun h => hxD ((hf.injective h).symm ▸ ha)
  exact ⟨(rootQuotient_adj_outside G D r hr hxD hfD).mpr (hmatch x hx.1.1).1,
    ⟨(hmatch x hx.1.1).2, Or.inl hfD⟩, hfr, hneq⟩

/-- If every feasible state admits a single-crossing matching, root replacement
preserves all terminal states. -/
theorem matchingOn_rootQuotient_iff_of_singleCrossing {G : SimpleGraph V} {D Y : Set V}
    (hD : D ⊆ Y) {r : V} (hr : r ∈ D)
    (hcross : MatchingOn G Y → SingleCrossingMatching G D Y) :
    MatchingOn (rootQuotient G D r) (rootState D r Y) ↔ MatchingOn G Y :=
  ⟨matchingOn_of_rootQuotient G D r hr Y hD, fun h => (hcross h).rootQuotient hD hr⟩

end MMN
