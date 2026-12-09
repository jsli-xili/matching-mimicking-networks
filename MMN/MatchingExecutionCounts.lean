/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.ExecutableOutput

/-! # Matching tests along the randomized execution

The counted execution follows the same branches as the finite-output
construction. A mate test may skip its determinant query; hence its count
is an upper bound on the number of principal determinant queries.
-/
namespace MMN.RandomizedQuartic
open EdgeListGraph
variable {k n : ℕ}


section BitTape

/-- A concrete finite tape, with the length carried by its type. -/
abbrev BitTape (bits : ℕ) := List.Vector Bool bits

/-- The probability space of functions is in bijection with the list of
actual input bits. No random-bit oracle is needed to evaluate a run. -/
def bitTapeEquiv (bits : ℕ) : BitTape bits ≃ Seed bits where
  toFun := List.Vector.get
  invFun := List.Vector.ofFn
  left_inv t := by
    apply List.Vector.ext
    intro i
    simp only [List.Vector.get_ofFn]
  right_inv t := by
    funext i
    simp only [List.Vector.get_ofFn]

/-- Execute on a finite tape and return an explicit edge list or failure. -/
def constructFromBitTape (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) : Option (GraphWithSize k) :=
  constructRandomizedEdges G b (bitTapeEquiv _ tape)


theorem constructFromBitTape_size (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) (H : GraphWithSize k)
    (h : constructFromBitTape G b tape = some H) :
    k+H.1 ≤ outputBound k ∧ H.2.edges.length ≤ (k+H.1)*(k+H.1) :=
  constructRandomizedEdges_size G b _ H h

/-- The bad-tape set is the image of the bad-seed set under the inverse
finite enumeration of bit tapes. -/
noncomputable def badBitTapes (G : EdgeListGraph k n) (b : ℕ) :
    Finset (BitTape (constructionBits (k+n) b)) :=
  (badSeeds G.toGraph (fun tape => decodeOutput (constructRandomizedEdges G b tape))).map
    (bitTapeEquiv _).symm.toEmbedding

theorem mem_badBitTapes (G : EdgeListGraph k n) (b : ℕ)
    (tape : BitTape (constructionBits (k+n) b)) :
    tape ∈ badBitTapes G b ↔ ¬ Good G.toGraph (decodeOutput (constructFromBitTape G b tape)) := by
  classical
  let E := bitTapeEquiv (constructionBits (k+n) b)
  constructor
  · intro ht
    obtain ⟨s,hs,he⟩ := Finset.mem_map.mp ht
    have hbad := (Finset.mem_filter.mp hs).2
    have h' : E tape = s := by
      change E.symm s = tape at he
      rw [← he]
      exact E.apply_symm_apply s
    change ¬ Good G.toGraph (decodeOutput (constructRandomizedEdges G b (E tape)))
    rw [h']
    exact hbad
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨E tape,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,E.symm_apply_apply tape⟩
    exact h

/-- The same error guarantee for uniformly sampled concrete bit lists. -/
theorem badBitTapes_bound (G : EdgeListGraph k n) (b : ℕ) :
    (badBitTapes G b).card*2^b ≤ 2^(constructionBits (k+n) b) := by
  have h := constructRandomizedEdges_correct G b
  unfold CorrectWithError at h
  simpa [badBitTapes,Seed] using h

end BitTape

end MMN.RandomizedQuartic
