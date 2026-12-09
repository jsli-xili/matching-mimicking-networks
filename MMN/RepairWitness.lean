/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Bypass
import MMN.Extremal
import Mathlib.Data.Fintype.Card

/-!
# Repair witnesses

Uses extremality to associate a rejected cross edge and a feasible-state witness with
each internal matched pair.
-/

namespace MMN

/-- If the old cross edges are already present, the bypass adds no edges. -/
theorem bypass_eq_of_cross_present {V : Type*} (G : SimpleGraph V) (u v : V)
    (h : ∀ a b, CrossAdj G u v a b → G.Adj a b) : bypass G u v = G := by
  ext a b
  exact ⟨fun hab => hab.elim id (h a b), Or.inl⟩

/-- If all cross edges of an internal edge are already present, deleting its endpoints and
    relabeling the remaining internal vertices preserves every terminal state. -/
theorem exists_smaller_of_cross_present {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (u v : Fin n) (huv : G.Adj (.inr u) (.inr v))
    (hcross : ∀ a b, CrossAdj G (.inr u) (.inr v) a b → G.Adj a b) :
    ∃ (m : ℕ) (H : SimpleGraph (Vertex k m)), m < n ∧ Equivalent G H := by
  classical
  let D := {i : Fin n // i ≠ u ∧ i ≠ v}
  letI : Fintype D := Fintype.ofFinite D
  let m := Fintype.card D
  let d : Fin m ≃ D := (Fintype.equivFin D).symm
  let f : Vertex k m → Vertex k n := Sum.elim Sum.inl (fun i => .inr (d i).val)
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b
    · simpa [f] using hab
    · simp [f] at hab
    · simp [f] at hab
    · exact congrArg Sum.inr (d.injective (Subtype.ext (by simpa [f] using hab)))
  let emb : Vertex k m ↪ Vertex k n := ⟨f, hf⟩
  let H := G.comap emb
  have hm : m < n := by
    have hn := Fintype.card_lt_of_injective_not_surjective
      (fun i : D => i.val) Subtype.val_injective (by
        intro hs
        obtain ⟨i, hi⟩ := hs u
        exact i.property.1 hi)
    simpa [m] using hn
  have hB := bypass_eq_of_cross_present G (.inr u) (.inr v) hcross
  refine ⟨m, H, hm, fun X => ?_⟩
  let S : Set (Vertex k n) := retained X
  let R := S ∩ away (.inr u) (.inr v)
  have hR : R ⊆ Set.range emb := by
    rintro (t | i) hx
    · exact ⟨.inl t, rfl⟩
    · have hi : i ≠ u ∧ i ≠ v := by
        simpa [R, away] using hx.2
      refine ⟨.inr (d.symm ⟨i, hi⟩), ?_⟩
      change Sum.inr (d (d.symm ⟨i, hi⟩)).val = Sum.inr i
      rw [d.apply_symm_apply]
  have hpre : emb ⁻¹' R = retained (n := m) X := by
    ext x
    cases x with
    | inl t => simp [emb, f, R, S, away, retained]
    | inr i => simp [emb, f, R, S, away, retained, (d i).prop.1, (d i).prop.2]
  have hrel := matchingOn_comap_embedding emb G R hR
  rw [hpre] at hrel
  simp only [feasible_iff_matchingOn]
  change MatchingOn G S ↔ MatchingOn (G.comap emb) (retained X)
  rw [hrel]
  constructor
  · intro h
    have hp := matchingOn_bypass huv.ne (show Sum.inr u ∈ S from trivial)
      (show Sum.inr v ∈ S from trivial) h
    simpa only [hB] using hp
  · exact matchingOn_insert_pair huv (show Sum.inr u ∈ S from trivial)
      (show Sum.inr v ∈ S from trivial)

/-- Every internal edge of an order-minimal graph has a missing cross edge. -/
theorem exists_missing_cross {k n : ℕ} {G : SimpleGraph (Vertex k n)}
    (hG : IsExtremal G) (u v : Fin n) (huv : G.Adj (.inr u) (.inr v)) :
    ∃ a b, CrossAdj G (.inr u) (.inr v) a b ∧ ¬ G.Adj a b := by
  classical
  by_contra hn
  have h (a b : Vertex k n) (hc : CrossAdj G (.inr u) (.inr v) a b) : G.Adj a b := by
    by_contra hmiss
    exact hn ⟨a,b,hc,hmiss⟩
  obtain ⟨m,H,hm,he⟩ := exists_smaller_of_cross_present G u v huv h
  exact (not_lt_of_ge (hG.1 H he)) hm

/-- Every internal edge of an extremal graph has an infeasible state repaired
    by adding exactly one extra copy of that edge. -/
theorem extremal_clone_witness {k n : ℕ} {G : SimpleGraph (Vertex k n)}
    (hG : IsExtremal G) (u v : Fin n) (huv : G.Adj (.inr u) (.inr v)) :
    ∃ X : Finset (Fin k), ¬ Feasible G X ∧
      MatchingOn (clonePair G (.inr u) (.inr v)) (cloneState (retained (n := n) X)) := by
  classical
  obtain ⟨a,b,⟨ha,hb,hab,hdir⟩,hmiss⟩ := exists_missing_cross hG u v huv
  have step (a b : Vertex k n) (ha : a ∈ away (.inr u) (.inr v))
      (hb : b ∈ away (.inr u) (.inr v)) (hab : a ≠ b)
      (hau : G.Adj a (.inr u)) (hbv : G.Adj b (.inr v)) (hmiss : ¬ G.Adj a b) :
      ∃ X : Finset (Fin k), ¬ Feasible G X ∧
        MatchingOn (clonePair G (.inr u) (.inr v)) (cloneState (retained (n := n) X)) := by
    obtain ⟨X,hxa,hxb,M,hbad,hM,_⟩ := edge_addition_repair hG hab hmiss
    refine ⟨X,hbad,matchingOn_clone_of_added_edge hxa hxb ha hb hab hau hbv ?_ ?_⟩
    · exact fun hh => hbad ((feasible_iff_matchingOn G X).mpr hh)
    · exact (feasible_iff_matchingOn (G ⊔ SimpleGraph.edge a b) X).mp ⟨M,hM⟩
  rcases hdir with ⟨hau,hvb⟩ | ⟨hav,hub⟩
  · exact step a b ha hb hab hau hvb.symm hmiss
  · exact step b a hb ha hab.symm hub.symm hav (fun h => hmiss h.symm)

end MMN
