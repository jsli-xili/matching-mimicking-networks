/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Normalization

/-!
# Assembly of disjoint matchings

Combines matching witnesses on pairwise disjoint vertex sets and proves the resulting
union is a matching.
-/

namespace MMN

variable {V J : Type*}

/-- Assemble the local matchings on pairwise disjoint blocks. Each vertex of
    the union belongs to a unique block, whose matching determines its partner. -/
theorem matchingOn_disjoint_iUnion (G : SimpleGraph V) (B : J → Set V)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, MatchingOn G (B i)) : MatchingOn G (⋃ i, B i) := by
  classical
  choose f hfInv hfAdj using hm
  let S : Set V := ⋃ i, B i
  let idx (x : V) (hx : x ∈ S) : J := Classical.choose (Set.mem_iUnion.mp hx)
  have hidx (x : V) (hx : x ∈ S) : x ∈ B (idx x hx) :=
    Classical.choose_spec (Set.mem_iUnion.mp hx)
  have hunique (x : V) (hx : x ∈ S) (j : J) (hj : x ∈ B j) : idx x hx = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdis _ _ hne) (hidx x hx) hj
  let p (x : V) : V := if hx : x ∈ S then f (idx x hx) x else x
  have hp (x : V) (hx : x ∈ S) : p x = f (idx x hx) x := dif_pos hx
  have hmemb (x : V) (hx : x ∈ S) : p x ∈ B (idx x hx) := by
    rw [hp x hx]
    exact (hfAdj _ x (hidx x hx)).2
  have hmemS (x : V) (hx : x ∈ S) : p x ∈ S :=
    Set.mem_iUnion.mpr ⟨idx x hx, hmemb x hx⟩
  apply matchingOn_of_localInvolution p
  · intro x hx
    change x ∈ S at hx
    rw [hp (p x) (hmemS x hx), hunique (p x) (hmemS x hx) _ (hmemb x hx), hp x hx]
    exact hfInv _ x
  · intro x hx
    change x ∈ S at hx
    refine ⟨?_, hmemS x hx⟩
    rw [hp x hx]
    exact (hfAdj _ x (hidx x hx)).1

/-- The lifting interface expressed with an explicit coverage certificate.
    For a compressed matching take blocks consisting of the untouched pairs,
    the deleted even components, and each contracted odd component together
    with its matched external vertex. -/
theorem matchingOn_of_disjoint_cover (G : SimpleGraph V) (S : Set V)
    (B : J → Set V) (hsub : ∀ i, B i ⊆ S)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ B i)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, MatchingOn G (B i)) : MatchingOn G S := by
  have hS : (⋃ i, B i) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hsub i hi
    · intro hx
      exact Set.mem_iUnion.mpr (hcover x hx)
  rw [← hS]
  exact matchingOn_disjoint_iUnion G B hdis hm

end MMN
