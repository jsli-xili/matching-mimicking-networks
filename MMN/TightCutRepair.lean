/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.TightCutGraphAdapter
import MMN.TightCutSolver

/-! # Repair bounds after the tight-cut search -/

namespace MMN.RandomizedQuartic.CutSearch

open scoped BigOperators

variable {k n p : ℕ}

/-- A completed search with no tight cut makes every nonsingleton regular
block strict in the original weighted graph. -/
theorem regularCut_strict_of_search (G : SimpleGraph (MMN.Vertex k n))
    (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ i, G.Adj (.inr (pair (i,false))) (.inr (pair (i,true))))
    (w : MMN.Vertex k n → MMN.Vertex k n → ℕ) (s : ℕ)
    (hlower : ∀ B, Candidate B → s+1 ≤ cutWeight (pairedCapacity pair w) B)
    (hsearch : findTightCut (pairedCapacity pair w) (s+1) = some none)
    {X : Finset (Fin k)} (C : OddBarrier G (retained X)) (c : Fin C.m)
    (hc : c ∈ regularOdd C (retained ∅) (fixedPairMate pair))
    (hlarge : (C.D c).card ≠ 1) : s < MMN.cutWeight w (C.D c) := by
  have hno : ¬ ∃ B, Candidate B ∧ cutWeight (pairedCapacity pair w) B = s+1 := by
    rcases findTightCut_spec (pairedCapacity pair w) (s+1) hlower with h | ⟨q,B,h,_,_⟩
    · exact h.2
    · rw [hsearch] at h
      cases h
  let B := pairedSide pair (C.D c)
  have hB : Candidate B := regularBlock_candidate G pair hedge C c hc hlarge
  have hlo := hlower B hB
  have hne : cutWeight (pairedCapacity pair w) B ≠ s+1 := fun h => hno ⟨B,hB,h⟩
  have hlt : s+1 < cutWeight (pairedCapacity pair w) B :=
    lt_of_le_of_ne hlo (Ne.symm hne)
  rw [pairedCapacity_cutWeight pair w B hB] at hlt
  change s+1 < MMN.cutWeight w (graphCutVertices pair (pairedSide pair (C.D c))) + 1 at hlt
  rw [graphCutVertices_pairedSide] at hlt
  omega

/-- The same search therefore gives the repair budget of the weighted
barrier argument, including singleton blocks. -/
theorem bypass_repair_bound_of_search (G : SimpleGraph (MMN.Vertex k n))
    (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ i, G.Adj (.inr (pair (i,false))) (.inr (pair (i,true))))
    (w : MMN.Vertex k n → MMN.Vertex k n → ℕ) (r : ℕ) (hk : 2 ≤ k)
    (hsym : ∀ x y, w x y = w y x)
    (hsupp : ∀ x y, ¬ G.Adj x y → w x y = 0)
    (hdeg : ∀ x ∈ retained (k := k) (n := n) ∅, weightedDegree w x = 2*(k-1))
    (hterm : ∑ t : Fin k, weightedDegree w (.inl t) ≤ 2*r)
    (hlower : ∀ B, Candidate B → 2*(k-1)+1 ≤ cutWeight (pairedCapacity pair w) B)
    (hsearch : findTightCut (pairedCapacity pair w) (2*(k-1)+1) = some none)
    (X : Finset (Fin k)) (C : OddBarrier G (retained X)) (hdef : C.B.card + 2 ≤ C.m) :
    (bypassRepairSet G pair X).card ≤ 2*k*(k-2)+r := by
  classical
  have hstrict (c : Fin C.m) (hc : c ∈ regularOdd C (retained ∅) (fixedPairMate pair))
      (hn : (C.D c).card ≠ 1) : 2*(k-1) < MMN.cutWeight w (C.D c) :=
    regularCut_strict_of_search G pair hedge w (2*(k-1)) hlower hsearch C c hc hn
  refine bypass_repair_count_of_strict_cuts G pair hedge X C hdef hk w r hsym hsupp hdeg hterm ?_ hstrict
  intro c hc
  by_cases hcard : (C.D c).card = 1
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcard
    have hvD : v ∈ C.D c := by simp [hv]
    have hvi : v ∈ retained (k := k) (n := n) ∅ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 v hvD
    have hdiag : w v v = 0 := hsupp v v G.irrefl
    have he := MMN.sum_weightedDegree w ({v} : Finset (MMN.Vertex k n))
    simp only [Finset.sum_singleton,hdiag,add_zero] at he
    rw [hv,← he,hdeg v hvi] <;> omega
  · exact (hstrict c hc hcard).le

end MMN.RandomizedQuartic.CutSearch
