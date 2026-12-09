/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CandidateGraph

/-!
# Safe deletion of matched pairs

Defines deletion of an internal matched pair and proves preservation of the
feasible-state family when all cross edges are present.
-/

namespace MMN

variable {k n : ℕ}

def pairKeep (i j : Fin n) : Finset (Fin n) := (Finset.univ.erase i).erase j

theorem pairKeep_card (i j : Fin n) (hij : i ≠ j) : (pairKeep i j).card + 2 = n := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
  have h₁ := Finset.card_erase_add_one hi
  have h₂ := Finset.card_erase_add_one hj
  simp only [Finset.card_univ,Fintype.card_fin] at h₁
  unfold pairKeep
  omega

/-- Delete the two internal endpoints and compact the remaining labels. -/
def deleteInternalPair (G : EdgeListGraph k n) (i j : Fin n) :
    EdgeListGraph k (pairKeep i j).card := restrictInternal G (pairKeep i j)

theorem feasible_deleteInternalPair (G : EdgeListGraph k n) (i j : Fin n)
    (hij : G.toGraph.Adj (.inr i) (.inr j))
    (hcross : ∀ a b, CrossAdj G.toGraph (.inr i) (.inr j) a b → G.toGraph.Adj a b) :
    Equivalent G.toGraph (deleteInternalPair G i j).toGraph := by
  intro X
  let K := pairKeep i j
  let e : Vertex k K.card ↪ Vertex k n := ⟨keepMap k K,keepMap_injective K⟩
  let S : Set (Vertex k n) := retained X ∩ away (.inr i) (.inr j)
  have hr : S ⊆ Set.range e := by
    intro x hx
    cases x with
    | inl t =>
      refine ⟨(keepEquiv k K).symm (.inl t), ?_⟩
      change keepMap k K ((keepEquiv k K).symm (.inl t)) = (Sum.inl t : Vertex k n)
      unfold keepMap
      rw [Equiv.apply_symm_apply]
      rfl
    | inr a =>
      have ha : a ∈ K := by
        have haway : (Sum.inr a : Vertex k n) ∈ away (.inr i) (.inr j) := hx.2
        simpa [K,pairKeep,away,and_comm] using haway
      refine ⟨(keepEquiv k K).symm (.inr ⟨a,ha⟩), ?_⟩
      change keepMap k K ((keepEquiv k K).symm (.inr ⟨a,ha⟩)) = (Sum.inr a : Vertex k n)
      unfold keepMap
      rw [Equiv.apply_symm_apply]
      rfl
  have hp : e ⁻¹' S = retained X := by
    ext x
    cases x with
    | inl t =>
      change e (.inl t) ∈ S ↔ (Sum.inl t : Vertex k n) ∈ retained X
      rw [show e (.inl t) = (Sum.inl t : Vertex k n) from rfl]
      simp [S,retained,away]
    | inr a =>
      let b := (K.orderIsoOfFin rfl) a
      have hb : b.val ≠ i ∧ b.val ≠ j := by
        have hm := b.prop
        simpa [K,pairKeep,and_comm] using hm
      change (Sum.inr b.val : Vertex k n) ∈ S ↔ True
      simp [S,retained,away,hb]
  rw [feasible_iff_matchingOn,feasible_iff_matchingOn,deleteInternalPair,restrictInternal_toGraph]
  have ht := matchingOn_comap_embedding e G.toGraph S hr
  rw [hp] at ht
  exact (matchingOn_delete_safe_pair G.toGraph (retained X) hij trivial trivial hcross).trans ht.symm

end MMN
