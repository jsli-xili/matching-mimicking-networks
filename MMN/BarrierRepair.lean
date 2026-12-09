/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Pairing

/-!
# Repairs across a barrier

Shows that bypass repairs meet the barrier in nonsingleton blocks and excludes repairs
outside the barrier.
-/

namespace MMN

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Every odd subset of a matched set has a matching edge leaving it. -/
theorem odd_block_has_exit (G : SimpleGraph V) (S : Set V) (D : Finset V)
    (hD : (D : Set V) ⊆ S) (hodd : Odd D.card)
    (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ S, G.Adj x (f x) ∧ f x ∈ S) :
    ∃ x ∈ D, f x ∉ D := by
  classical
  by_contra! h
  have hlocal : MatchingOn G (D : Set V) := ⟨f, hf, fun x hx =>
    ⟨(hm x (hD hx)).1, h x hx⟩⟩
  obtain ⟨M, hM⟩ := (matchingOn_iff_exists_perfectMatching G (D : Set V)).mp hlocal
  letI : Fintype (D : Set V) := Fintype.ofFinite _
  have he := hM.even_card
  have hc : Fintype.card (D : Set V) = D.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hc] at he
  exact (Nat.not_even_iff_odd.mpr hodd) he

/-- The necessity side of Tutte for an arbitrary family of disjoint odd blocks.
    The exit map into the barrier is injective, even if the blocks need not
    be connected or exhaust the complement of the barrier. -/
theorem odd_blocks_card_le (G : SimpleGraph V) (S : Set V)
    (B : Finset V) (O : Finset C) (D : C → Finset V)
    (hsub : ∀ c ∈ O, (D c : Set V) ⊆ S)
    (hdis : ∀ c ∈ O, ∀ d ∈ O, c ≠ d → Disjoint (D c) (D d))
    (hodd : ∀ c ∈ O, Odd (D c).card)
    (hclosed : ∀ c ∈ O, ∀ x ∈ D c, ∀ y ∈ S,
      G.Adj x y → y ∉ B → y ∈ D c)
    (hM : MatchingOn G S) : O.card ≤ B.card := by
  classical
  obtain ⟨f,hf,hm⟩ := hM
  have hex (c : O) : ∃ x ∈ D c.val, f x ∉ D c.val :=
    odd_block_has_exit G S (D c.val) (hsub _ c.prop) (hodd _ c.prop) f hf hm
  choose x hx hxout using hex
  have hb (c : O) : f (x c) ∈ B := by
    by_contra hn
    have h := hm (x c) (hsub _ c.prop (hx c))
    exact hxout c (hclosed _ c.prop _ (hx c) _ h.2 h.1 hn)
  let g : O → B := fun c => ⟨f (x c), hb c⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro c d hcd
  have he : x c = x d := hf.injective (congrArg Subtype.val hcd)
  by_contra hn
  have hne : c.val ≠ d.val := fun h => hn (Subtype.ext h)
  exact Finset.disjoint_left.mp (hdis _ c.prop _ d.prop hne) (hx c) (by rw [he]; exact hx d)

/-- Bypassing an edge outside a barrier cannot create an exit from an odd
    block: an added edge outside B follows an original length-three walk
    through the two endpoints, which lie outside B.  The removed pair can
    then be put back as an ordinary matched edge in the bypass graph. -/
theorem no_bypass_repair_outside_barrier (G : SimpleGraph V) (S : Set V)
    (B : Finset V) (O : Finset C) (D : C → Finset V)
    (hsub : ∀ c ∈ O, (D c : Set V) ⊆ S)
    (hdis : ∀ c ∈ O, ∀ d ∈ O, c ≠ d → Disjoint (D c) (D d))
    (hodd : ∀ c ∈ O, Odd (D c).card)
    (hclosed : ∀ c ∈ O, ∀ x ∈ D c, ∀ y ∈ S,
      G.Adj x y → y ∉ B → y ∈ D c)
    (hdef : B.card < O.card) {u v : V} (huv : G.Adj u v)
    (hu : u ∈ S) (hv : v ∈ S) (huB : u ∉ B) (hvB : v ∉ B) :
    ¬ MatchingOn (bypass G u v) (S ∩ away u v) := by
  intro hm
  have hm' : MatchingOn (bypass G u v) S :=
    matchingOn_insert_pair (Or.inl huv) hu hv hm
  apply (not_le_of_gt hdef)
  apply odd_blocks_card_le (bypass G u v) S B O D hsub hdis hodd _ hm'
  intro c hc x hx y hy hadj hyB
  rcases hadj with ha | ⟨_,_,_,ha⟩
  · exact hclosed c hc x hx y hy ha hyB
  · rcases ha with ⟨hxu,hvy⟩ | ⟨hxv,huy⟩
    · have huD := hclosed c hc x hx u hu hxu huB
      have hvD := hclosed c hc u huD v hv huv hvB
      exact hclosed c hc v hvD y hy hvy hyB
    · have hvD := hclosed c hc x hx v hv hxv hvB
      have huD := hclosed c hc v hvD u hu huv.symm huB
      exact hclosed c hc u huD y hy huy hyB

/-- If a bypass removes one barrier vertex and a singleton odd block,
    deleting that block and barrier vertex preserves the strict defect.
    Any cross edge outside the reduced barrier would have a neighbor of
    the singleton outside the original barrier, which is impossible. -/
theorem no_bypass_repair_singleton (G : SimpleGraph V) (S : Set V)
    (B : Finset V) (O : Finset C) (D : C → Finset V)
    (hsub : ∀ c ∈ O, (D c : Set V) ⊆ S)
    (hout : ∀ c ∈ O, ∀ x ∈ D c, x ∉ B)
    (hdis : ∀ c ∈ O, ∀ d ∈ O, c ≠ d → Disjoint (D c) (D d))
    (hodd : ∀ c ∈ O, Odd (D c).card)
    (hclosed : ∀ c ∈ O, ∀ x ∈ D c, ∀ y ∈ S,
      G.Adj x y → y ∉ B → y ∈ D c)
    (hdef : B.card < O.card) {u v : V} (huB : u ∈ B)
    {a : C} (ha : a ∈ O) (hD : D a = {v}) :
    ¬ MatchingOn (bypass G u v) (S ∩ away u v) := by
  intro hm
  have hvD : v ∈ D a := by simp [hD]
  have hn (c : C) (hc : c ∈ O.erase a) : c ≠ a := (Finset.mem_erase.mp hc).1
  have hO (c : C) (hc : c ∈ O.erase a) : c ∈ O := (Finset.mem_erase.mp hc).2
  have hsub' (c : C) (hc : c ∈ O.erase a) :
      (D c : Set V) ⊆ S ∩ away u v := by
    intro x hx
    refine ⟨hsub c (hO c hc) hx, ?_, ?_⟩
    · intro he
      exact hout c (hO c hc) x hx (by rw [he]; exact huB)
    · intro he
      exact Finset.disjoint_left.mp (hdis c (hO c hc) a ha (hn c hc)) hx (by rw [he]; exact hvD)
  have hclosed' (c : C) (hc : c ∈ O.erase a) (x : V) (hx : x ∈ D c)
      (y : V) (hy : y ∈ S ∩ away u v) (hxy : (bypass G u v).Adj x y)
      (hyB : y ∉ B.erase u) : y ∈ D c := by
    have hyB' : y ∉ B := fun h => hyB (Finset.mem_erase.mpr ⟨hy.2.1,h⟩)
    rcases hxy with h | ⟨_,_,_,h⟩
    · exact hclosed c (hO c hc) x hx y hy.1 h hyB'
    · rcases h with ⟨_,hvy⟩ | ⟨hxv,_⟩
      · have hd := hclosed a ha v hvD y hy.1 hvy hyB'
        exact False.elim (hy.2.2 (by simpa [hD] using hd))
      · have hd := hclosed a ha v hvD x (hsub c (hO c hc) hx) hxv.symm
          (hout c (hO c hc) x hx)
        exact False.elim (Finset.disjoint_left.mp
          (hdis c (hO c hc) a ha (hn c hc)) hx hd)
  have hle := odd_blocks_card_le (bypass G u v) (S ∩ away u v)
    (B.erase u) (O.erase a) D hsub'
    (fun c hc d hd hne => hdis c (hO c hc) d (hO d hd) hne)
    (fun c hc => hodd c (hO c hc)) hclosed' hm
  rw [Finset.card_erase_of_mem huB, Finset.card_erase_of_mem ha] at hle
  have hp : 0 < B.card := Finset.card_pos.mpr ⟨u,huB⟩
  omega

end MMN
