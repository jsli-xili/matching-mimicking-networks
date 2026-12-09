/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticSpec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Finite probability bounds

Adaptive choices are controlled by uniform bounds on the number of
bad suffixes conditional on each prefix.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

/-- Bad suffixes may depend arbitrarily on the pref. Each pref is
extended with an independently uniform suffix from the same finite set. -/
theorem adaptive_suffix_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pref : Finset A) (bad : A → Finset B) (budget : ℕ)
    (hB : ∀ a ∈ pref, (bad a).card ≤ budget) :
    (pref.biUnion (fun a => ({a} : Finset A) ×ˢ bad a)).card ≤ pref.card*budget := by
  calc
    _ ≤ ∑ a ∈ pref, (({a} : Finset A) ×ˢ bad a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ pref, budget := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [Finset.card_product,Finset.card_singleton,one_mul] using hB a ha
    _ = _ := by simp

/-- One adaptive extension: all suffixes of an already bad pref count as
bad, and good prefixes have a bounded number of bad suffixes. -/
theorem adaptive_extend_count {A B : Type*} [DecidableEq A] [DecidableEq B]
    (pref prior : Finset A) (suffix : Finset B) (bad : A → Finset B) (budget : ℕ)
    (hB : ∀ a ∈ pref \ prior, (bad a).card ≤ budget) :
    ((prior ×ˢ suffix) ∪ ((pref \ prior).biUnion (fun a => ({a} : Finset A) ×ˢ bad a))).card ≤
      prior.card*suffix.card + pref.card*budget := by
  have hb := adaptive_suffix_count (pref \ prior) bad budget hB
  have hsub : pref \ prior ⊆ pref := fun _ h => (Finset.mem_sdiff.mp h).1
  have hm := Nat.mul_le_mul_right budget (Finset.card_le_card hsub)
  calc
    _ ≤ (prior ×ˢ suffix).card + ((pref \ prior).biUnion (fun a => ({a} : Finset A) ×ˢ bad a)).card :=
      Finset.card_union_le _ _
    _ ≤ prior.card*suffix.card + pref.card*budget := by
      rw [Finset.card_product]
      exact Nat.add_le_add_left (hb.trans hm) _

/-- Run the rounds in order. The transition sees the current state and the
current draw. A state may retain history or represent a stopped execution. -/
def runAdaptive {A Ω : Type*} (step : ℕ → A → Ω → A) :
    (rounds : ℕ) → (Fin rounds → Ω) → A → A
  | 0, _, x => x
  | r + 1, draws, x =>
    step r (runAdaptive step r (Fin.init draws) x) (draws (Fin.last r))

/-- Draws that fail to establish the next invariant from the given state. -/
noncomputable def badRoundDraws {A Ω : Type*} [Fintype Ω]
    (step : A → Ω → A) (P : A → Prop) (x : A) : Finset Ω := by
  classical
  exact Finset.univ.filter fun draw => ¬ P (step x draw)

/-- Complete tapes on which the invariant at the end of the loop fails. -/
noncomputable def adaptiveBadDraws {A Ω : Type*} [Fintype Ω]
    (step : ℕ → A → Ω → A) (P : ℕ → A → Prop) (rounds : ℕ) (x : A) :
    Finset (Fin rounds → Ω) := by
  classical
  exact Finset.univ.filter fun draws => ¬ P rounds (runAdaptive step rounds draws x)

/-- For independent uniform round draws, a bound of `p` bad choices
at each good history gives total failure probability at most
`rounds * p / |Ω|` when `Ω` is nonempty. -/
theorem adaptive_bad_draw_count {A Ω : Type*} [Fintype Ω]
    (step : ℕ → A → Ω → A) (P : ℕ → A → Prop) (rounds p : ℕ) (x : A)
    (hx : P 0 x)
    (hstep : ∀ r < rounds, ∀ y, P r y → (badRoundDraws (step r) (P (r+1)) y).card ≤ p) :
    (adaptiveBadDraws step P rounds x).card * Fintype.card Ω ≤
      Fintype.card (Fin rounds → Ω) * (rounds * p) := by
  classical
  induction rounds with
  | zero => simp [adaptiveBadDraws, runAdaptive, hx]
  | succ r ih =>
    let pref : Finset (Fin r → Ω) := Finset.univ
    let suffix : Finset Ω := Finset.univ
    let prior := adaptiveBadDraws step P r x
    let bad (draws : Fin r → Ω) := badRoundDraws (step r) (P (r+1))
      (runAdaptive step r draws x)
    have hlocal : ∀ draws ∈ pref \ prior, (bad draws).card ≤ p := by
      intro draws hdraws
      apply hstep r (Nat.lt_succ_self r)
      by_contra hfail
      exact (Finset.mem_sdiff.mp hdraws).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)
    let cover := (prior ×ˢ suffix) ∪
      ((pref \ prior).biUnion (fun draws => ({draws} : Finset (Fin r → Ω)) ×ˢ bad draws))
    let e := (Equiv.prodComm (Fin r → Ω) Ω).trans (Fin.snocEquiv (fun _ : Fin (r+1) => Ω))
    have hcover : adaptiveBadDraws step P (r+1) x ⊆ cover.map e.toEmbedding := by
      intro draws hdraws
      let history := Fin.init draws
      let draw := draws (Fin.last r)
      refine Finset.mem_map.mpr ⟨(history, draw), ?_, ?_⟩
      · by_cases hprior : history ∈ prior
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hprior, Finset.mem_univ _⟩)
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨history,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hprior⟩, ?_⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hdraws).2⟩
      · change Fin.snoc (Fin.init draws) (draws (Fin.last r)) = draws
        exact Fin.snoc_init_self draws
    have hcount : (adaptiveBadDraws step P (r+1) x).card ≤
        prior.card * Fintype.card Ω + Fintype.card (Fin r → Ω) * p := by
      calc
        _ ≤ (cover.map e.toEmbedding).card := Finset.card_le_card hcover
        _ = cover.card := Finset.card_map _
        _ ≤ _ := adaptive_extend_count pref prior suffix bad p hlocal
    have hprev := ih (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self r)))
    calc
      _ ≤ (prior.card * Fintype.card Ω + Fintype.card (Fin r → Ω) * p) * Fintype.card Ω :=
        Nat.mul_le_mul_right _ hcount
      _ ≤ (Fintype.card (Fin r → Ω) * (r * p) + Fintype.card (Fin r → Ω) * p) * Fintype.card Ω :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hprev _)
      _ = _ := by simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]; ring

/-- Partition a flat tape into consecutive, disjoint blocks of round bits. -/
def roundSeeds (rounds bits : ℕ) : Seed (rounds * bits) ≃ (Fin rounds → Seed bits) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := rounds) (n := bits)).symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin rounds) (Fin bits) Bool)

/-- A uniform conditional error budget and a correct final state imply the
endpoint's finite-seed error guarantee for the composed execution. -/
theorem correct_of_adaptive_rounds {A : Type*} {k n bits : ℕ}
    (G : SimpleGraph (Vertex k n)) (step : ℕ → A → Seed bits → A)
    (finish : A → Output k) (P : ℕ → A → Prop) (rounds p b : ℕ) (x : A)
    (hx : P 0 x)
    (hstep : ∀ r < rounds, ∀ y, P r y → (badRoundDraws (step r) (P (r+1)) y).card ≤ p)
    (hfinish : ∀ y, P rounds y → Good G (finish y))
    (hbudget : (rounds * p) * 2^b ≤ Fintype.card (Seed bits)) :
    CorrectWithError G b
      (fun tape => finish (runAdaptive step rounds (roundSeeds rounds bits tape) x)) := by
  classical
  let e := roundSeeds rounds bits
  let run := fun tape => finish (runAdaptive step rounds (e tape) x)
  let bad := adaptiveBadDraws step P rounds x
  have hcover : badSeeds G run ⊆ bad.map e.symm.toEmbedding := by
    intro tape htape
    refine Finset.mem_map.mpr ⟨e tape, ?_, e.symm_apply_apply tape⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact fun h => (Finset.mem_filter.mp htape).2 (hfinish _ h)
  have hcard : (badSeeds G run).card ≤ bad.card := by
    simpa only [Finset.card_map] using Finset.card_le_card hcover
  have hcount := adaptive_bad_draw_count step P rounds p x hx hstep
  change (badSeeds G run).card * 2^b ≤ Fintype.card (Seed (rounds * bits))
  apply (Nat.mul_le_mul_right_iff (Fintype.card_pos (α := Seed bits))).mp
  calc
    _ = (badSeeds G run).card * Fintype.card (Seed bits) * 2^b := by ring
    _ ≤ bad.card * Fintype.card (Seed bits) * 2^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
    _ ≤ Fintype.card (Fin rounds → Seed bits) * (rounds * p) * 2^b :=
      Nat.mul_le_mul_right _ hcount
    _ = Fintype.card (Seed (rounds * bits)) * ((rounds * p) * 2^b) := by
      rw [← Fintype.card_congr e, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hbudget

end MMN.RandomizedQuartic
