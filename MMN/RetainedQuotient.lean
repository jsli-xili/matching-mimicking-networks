/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.PaddedGraphTransfer

/-!
# Quotients on retained vertices

Constructs the quotient graph on retained vertices and proves the embedding and state
correspondence used by padded reductions.
-/

namespace MMN
open scoped Classical

/-- Keep the terminal labels unchanged; every omitted internal vertex is
assigned to a retained internal representative (its regular root). -/
def collapseToKeep {k n : ℕ} (keep : Finset (Fin n)) (r : Fin n → keep) :
    Vertex k n → Option (Fin k ⊕ keep)
  | .inl t => some (.inl t)
  | .inr i => some (.inr (r i))

def keptEmbedding {k n : ℕ} (keep : Finset (Fin n)) : (Fin k ⊕ keep) ↪ Vertex k n where
  toFun := Sum.map id Subtype.val
  inj' := by
    rintro (t | i) (s | j) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

theorem keptEmbedding_state {k n : ℕ} (keep : Finset (Fin n)) (X : Finset (Fin k)) :
    (keptEmbedding keep) ⁻¹' retained X = quotientState X := by
  ext v
  cases v <;> rfl

/-- The padded graph certificate is directly converted to a minimum-order
contradiction. In particular, it is impossible to omit even one original
internal vertex, if all states survive in the same padded support graph. -/
theorem extremal_no_omission_of_padded {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (hG : IsExtremal G) (keep : Finset (Fin n)) (r : Fin n → keep)
    (P : SimpleGraph (Vertex k n))
    (hclosed : ∀ x ∈ Set.range (keptEmbedding keep : (Fin k ⊕ keep) ↪ Vertex k n),
      ∀ y, P.Adj x y → y ∈ Set.range (keptEmbedding keep : (Fin k ⊕ keep) ↪ Vertex k n))
    (hedge : ∀ u v : Fin k ⊕ keep, P.Adj (keptEmbedding keep u) (keptEmbedding keep v) →
      (fiberQuotient G (collapseToKeep keep r)).Adj u v)
    (hforward : ∀ X : Finset (Fin k), MatchingOn G (retained X) → MatchingOn P (retained X)) :
    keep = Finset.univ := by
  classical
  let q := collapseToKeep (k := k) keep r
  let e := keptEmbedding (k := k) keep
  letI : LinearOrder (Fin k ⊕ keep) := LinearOrder.lift' (Fintype.equivFin (Fin k ⊕ keep))
    (Fintype.equivFin (Fin k ⊕ keep)).injective
  have hd : deletedFiber q = ∅ := by
    ext x
    cases x <;> simp [deletedFiber,q,collapseToKeep]
  have hm : MatchingOn G (deletedFiber q) := by
    rw [hd]
    exact ⟨id,fun _ => rfl,fun _ hx => False.elim hx⟩
  have hc := extremal_fiber_quotient_card G hG q (fun _ => rfl)
    (fun i => Or.inr ⟨r i,rfl⟩) hm (fun X hX =>
      matchingOn_quotient_of_padded P G q e (retained X) (quotientState X)
        (keptEmbedding_state keep X) hclosed hedge (hforward X hX))
  rw [Fintype.card_coe] at hc
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simpa only [Finset.card_univ,Fintype.card_fin] using hc

end MMN
