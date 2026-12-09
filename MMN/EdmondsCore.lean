/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CandidateSearch

/-! # Matching and blossom operations

Matchings are partner involutions, with fixed points for exposed vertices.
The basic operations include alternating-path augmentation, matching
construction on an odd cycle and lifting through a blossom contraction.
-/

namespace MMN
namespace Edmonds

/-! ## 1. Matchings and Tutte-Berge Upper Bound -/

/-- A matching on `Fin m` represented as an involution `mate` where `mate x = x` means exposed. -/
structure ValidMatching {m : ℕ} (adj : Fin m → Fin m → Bool) (mate : Fin m → Fin m) : Prop where
  inv : ∀ x, mate (mate x) = x
  edge : ∀ x, mate x ≠ x → adj x (mate x) = true

/-- Number of matched vertices (always even). -/
def matchedCard {m : ℕ} (mate : Fin m → Fin m) : ℕ :=
  (Finset.univ.filter fun x => mate x ≠ x).card

/-- Number of exposed (unmatched) vertices. -/
def exposedCard {m : ℕ} (mate : Fin m → Fin m) : ℕ :=
  (Finset.univ.filter fun x => mate x = x).card

theorem matchedCard_add_exposedCard {m : ℕ} (mate : Fin m → Fin m) :
    matchedCard mate + exposedCard mate = m := by
  unfold matchedCard exposedCard
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (p := fun x => mate x ≠ x)
  simpa only [not_not, Finset.card_univ, Fintype.card_fin] using h

theorem perfect_iff_exposedCard_zero {m : ℕ} (mate : Fin m → Fin m) :
    (∀ x, mate x ≠ x) ↔ exposedCard mate = 0 := by
  unfold exposedCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Self-contained Tutte-Berge easy direction:
if `T` is a vertex set and `F` is a family of pairwise disjoint odd-cardinality subsets
of `univ \ T` with no edges leaving `C ∪ T` for any `C ∈ F`, then EVERY valid matching
leaves at least `F.card - T.card` exposed vertices. -/
theorem tutte_berge_upper {m : ℕ} (adj : Fin m → Fin m → Bool)
    (T : Finset (Fin m)) (F : Finset (Finset (Fin m)))
    (hdisj : (F : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsub : ∀ C ∈ F, Disjoint C T)
    (hodd : ∀ C ∈ F, C.card % 2 = 1)
    (hsep : ∀ C ∈ F, ∀ x ∈ C, ∀ y, adj x y = true → y ∈ C ∨ y ∈ T)
    (mate : Fin m → Fin m) (hm : ValidMatching adj mate) :
    F.card ≤ T.card + exposedCard mate := by
  classical
  -- Every odd set C ∈ F has at least one vertex x ∈ C whose mate is either x itself or in T.
  have hex : ∀ C ∈ F, ∃ x ∈ C, mate x = x ∨ mate x ∈ T := by
    intro C hC
    by_contra hall
    push_neg at hall
    -- Then `mate` restricts to a fixed-point-free involution on `C`, contradicting `C.card % 2 = 1`.
    have hclosed : ∀ x ∈ C, mate x ∈ C := by
      intro x hx
      have hne := (hall x hx).1
      have hnotT := (hall x hx).2
      have hedge := hm.edge x hne
      rcases hsep C hC x hx (mate x) hedge with hmem | hmemT
      · exact hmem
      · exact absurd hmemT hnotT
    have hfixed : ∀ x ∈ C, mate x ≠ x := fun x hx => (hall x hx).1
    -- Pair up elements of C with `mate` to show C.card is even.
    have heven : Even C.card := by
      have hbij : ∀ s : Finset (Fin m), (∀ x ∈ s, mate x ∈ s ∧ mate x ≠ x) → Even s.card := by
        intro s
        induction s using Finset.strongInduction with
        | H s ih =>
          intro hs
          by_cases hemp : s = ∅
          · subst hemp; simp
          · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hma : mate a ∈ s := (hs a ha).1
            have hne : mate a ≠ a := (hs a ha).2
            let s' := (s.erase a).erase (mate a)
            have hsub' : s' ⊂ s := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq => ?_⟩
              have : a ∈ s' := heq ▸ ha
              simp [s'] at this
            have hs' : ∀ x ∈ s', mate x ∈ s' ∧ mate x ≠ x := by
              intro x hx
              have hx_s : x ∈ s := (Finset.erase_subset _ _ ((Finset.erase_subset _ _ ) hx))
              have hx_ne_a : x ≠ a := by simp [s'] at hx; exact hx.2.1
              have hx_ne_ma : x ≠ mate a := by simp [s'] at hx; exact hx.1
              refine ⟨?_, (hs x hx_s).2⟩
              simp only [s', Finset.mem_erase]
              refine ⟨fun heq => hx_ne_a (by rw [← hm.inv x, heq, hm.inv]),
                      fun heq => hx_ne_ma (by rw [← hm.inv x, heq]),
                      (hs x hx_s).1⟩
            have hev' := ih s' hsub' hs'
            have hcard : s.card = s'.card + 2 := by
              have hma_er : mate a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne, hma⟩
              have h1 := Finset.card_erase_add_one hma_er
              have h2 := Finset.card_erase_add_one ha
              dsimp only [s']; omega
            rw [hcard]
            rcases hev' with ⟨r, hr⟩
            exact ⟨r + 1, by omega⟩
      exact hbij C (fun x hx => ⟨hclosed x hx, hfixed x hx⟩)
    rcases heven with ⟨r, hr⟩
    have ho := hodd C hC
    omega
  by_cases hm0 : m = 0
  · subst hm0
    have hF0 : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      have h1 := hodd C hC
      have h2 : C.card = 0 := by simp [Finset.eq_empty_of_isEmpty C]
      omega
    simp [hF0]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  -- The map sends each `C ∈ F` injectively into `T ⊕ exposed(mate)`.
  let pick : Finset (Fin m) → Fin m := fun C =>
    if h : C ∈ F then (hex C h).choose else ⟨0, hmpos⟩
  let f : Finset (Fin m) → Fin m ⊕ Fin m := fun C =>
    if mate (pick C) = pick C then .inr (pick C) else .inl (mate (pick C))
  have hmaps : Set.MapsTo f (F : Set (Finset (Fin m)))
      ((T.disjSum (Finset.univ.filter fun x => mate x = x) : Finset (Fin m ⊕ Fin m)) : Set (Fin m ⊕ Fin m)) := by
    intro C hC
    have hmem : pick C ∈ C := by
      have hC' : C ∈ F := Finset.mem_coe.mp hC; simp only [pick, dif_pos hC']; exact (hex C hC').choose_spec.1
    have hprop : mate (pick C) = pick C ∨ mate (pick C) ∈ T := by
      have hC' : C ∈ F := Finset.mem_coe.mp hC; simp only [pick, dif_pos hC']; exact (hex C hC').choose_spec.2
    simp only [Finset.mem_coe, Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and, f]
    split_ifs with heq
    · exact Or.inr ⟨pick C, heq, rfl⟩
    · rcases hprop with h1 | h2
      · exact absurd h1 heq
      · exact Or.inl ⟨mate (pick C), h2, rfl⟩
  have hinj : Set.InjOn f (F : Set (Finset (Fin m))) := by
    intro C1 hC1 C2 hC2 heq
    have hm1 : pick C1 ∈ C1 := by have hC1' : C1 ∈ F := Finset.mem_coe.mp hC1; simp only [pick, dif_pos hC1']; exact (hex C1 hC1').choose_spec.1
    have hm2 : pick C2 ∈ C2 := by have hC2' : C2 ∈ F := Finset.mem_coe.mp hC2; simp only [pick, dif_pos hC2']; exact (hex C2 hC2').choose_spec.1
    have hpeq : pick C1 = pick C2 := by
      dsimp only [f] at heq
      by_cases h1 : mate (pick C1) = pick C1 <;> by_cases h2 : mate (pick C2) = pick C2
      · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq] at heq; exact heq
      · simp only [h1, h2, ↓reduceIte] at heq; cases heq
      · simp only [h1, h2, ↓reduceIte] at heq; cases heq
      · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at heq
        have := congrArg mate heq
        simpa [hm.inv] using this
    by_contra hne
    have hdj := hdisj hC1 hC2 hne
    exact Finset.disjoint_left.mp hdj hm1 (hpeq ▸ hm2)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_disjSum, exposedCard] using hcard

/-! ## 2. Odd-Cycle Factor-Criticality and One-Blossom Matching Lifting -/

/-- An odd cycle in `(act, adj)` stored as a nodup list `[v_0, ..., v_{L-1}]` of odd length `≥ 3`. -/
structure OddCycle {m : ℕ} (act : Fin m → Bool) (adj : Fin m → Fin m → Bool) where
  cyc : List (Fin m)
  nodup : cyc.Nodup
  odd : cyc.length % 2 = 1
  len_ge : 3 ≤ cyc.length
  mem_act : ∀ x ∈ cyc, act x = true
  edges : ∀ (i : Fin cyc.length),
    adj (cyc[i.val]) (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = true

/-- Factor-critical matching on an odd cycle `cyc` leaving vertex `cyc[idx]` unmatched
and matching every other vertex of `cyc` along alternating cycle edges. -/
def cyclePartner {m : ℕ} (cyc : List (Fin m)) (idx : ℕ) (x : Fin m) : Fin m :=
  let L := cyc.length
  if hL : L = 0 then x else
  match cyc.idxOf? x with
  | none => x
  | some p =>
    let d := (p + L - idx % L) % L
    if d = 0 then x
    else if d % 2 = 1 then
      cyc[(p + 1) % L]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL))
    else
      cyc[(p + L - 1) % L]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL))

theorem cyclePartner_spec {m : ℕ} {act : Fin m → Bool} {adj : Fin m → Fin m → Bool}
    (hadj_symm : ∀ x y, adj x y = adj y x)
    (B : OddCycle act adj) (idx : Fin B.cyc.length) :
    let f := cyclePartner B.cyc idx.val
    (∀ x, f (f x) = x) ∧
    (∀ x, f x ≠ x → adj x (f x) = true) ∧
    (∀ x, x ∉ B.cyc → f x = x) ∧
    (f B.cyc[idx.val] = B.cyc[idx.val]) ∧
    (∀ x ∈ B.cyc, x ≠ B.cyc[idx.val] → f x ∈ B.cyc ∧ f x ≠ x) := by
  intro f
  have hLpos : 0 < B.cyc.length := by have := B.len_ge; omega
  have hLne : B.cyc.length ≠ 0 := by omega
  have hidx_mod : idx.val % B.cyc.length = idx.val := Nat.mod_eq_of_lt idx.isLt
  have hidxOf_get : ∀ (j : ℕ) (hj : j < B.cyc.length), B.cyc.idxOf? B.cyc[j] = some j := by
    intro j hj
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hj, rfl, fun k hk heq => ?_⟩
    have := (List.nodup_iff_injective_getElem.mp B.nodup) (a₁ := ⟨k, hk.trans hj⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this; omega
  have hstep_d : ∀ (p : ℕ), p < B.cyc.length →
      let L := B.cyc.length
      let d := (p + L - idx.val) % L
      (d % 2 = 1 → ((p + 1) % L + L - idx.val) % L = d + 1 ∧ d + 1 < L ∧ (d + 1) % 2 = 0) ∧
      (d ≠ 0 → d % 2 = 0 → ((p + L - 1) % L + L - idx.val) % L = d - 1 ∧ (d - 1) % 2 = 1) := by
    intro p hp L d
    have hodd : L % 2 = 1 := B.odd
    have hd_lt : d < L := Nat.mod_lt _ hLpos
    constructor
    · intro hd1
      have hdl : d + 1 < L := by omega
      have h1 : ((p + 1) % L + L - idx.val) % L = (d + 1) % L := by
        have hp1 : (p + 1) % L + L - idx.val = (p + 1) % L + (L - idx.val) := by omega
        have hp0 : p + L - idx.val = p + (L - idx.val) := by omega
        rw [hp1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : p + 1 + (L - idx.val) = (p + (L - idx.val)) + 1 := by omega
        rw [this, Nat.add_mod, ← hp0]
        simp [d]
      rw [h1, Nat.mod_eq_of_lt hdl]
      exact ⟨rfl, hdl, by omega⟩
    · intro hd0 hd2
      have h1 : ((p + L - 1) % L + L - idx.val) % L = (d - 1) % L := by
        have hsub : ((p + L - 1) % L + L - idx.val) % L = ((p + L - 1) + (L - idx.val)) % L := by
          have : (p + L - 1) % L + L - idx.val = (p + L - 1) % L + (L - idx.val) := by omega
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hsub]
        have hadd : (p + L - 1) + (L - idx.val) = (p + L - idx.val) + (L - 1) := by omega
        rw [hadd, Nat.add_mod]
        have hd_pos : 1 ≤ d := by omega
        have heq : (d + (L - 1) % L) % L = (d - 1) % L := by
          rw [Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          have : d + (L - 1) = (d - 1) + L := by omega
          rw [this, Nat.add_mod_right]
        exact heq
      rw [h1, Nat.mod_eq_of_lt (by omega : d - 1 < L)]
      exact ⟨rfl, by omega⟩
  have hmem_f : ∀ (p : ℕ) (hp : p < B.cyc.length),
      f B.cyc[p] =
        let L := B.cyc.length
        let d := (p + L - idx.val) % L
        if d = 0 then B.cyc[p]
        else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos)
        else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos) := by
    intro p hp
    unfold f cyclePartner
    rw [dif_neg hLne, hidxOf_get p hp, hidx_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Involution
    intro x
    cases hidxOf : B.cyc.idxOf? x with
    | none =>
      have hfx : f x = x := by unfold f cyclePartner; rw [dif_neg hLne, hidxOf]
      rw [hfx, hfx]
    | some p =>
      have ⟨hp, hxp, _⟩ := List.idxOf?_eq_some_iff.mp hidxOf
      subst hxp
      rw [hmem_f p hp]
      dsimp only
      let L := B.cyc.length
      let d := (p + L - idx.val) % L
      change f (if d = 0 then B.cyc[p] else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos) else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos)) = _
      by_cases hd0 : d = 0
      · rw [if_pos hd0, hmem_f p hp]; simp [d, L, hd0]
      · rw [if_neg hd0]
        by_cases hd1 : d % 2 = 1
        · rw [if_pos hd1]
          have ⟨hd', hlt', hev'⟩ := (hstep_d p hp).1 hd1
          rw [hmem_f ((p + 1) % L) (Nat.mod_lt _ hLpos)]
          dsimp only
          rw [hd', if_neg (by omega), if_neg (by omega)]
          congr 1
          have : ((p + 1) % L + L - 1) % L = p := by
            have h1 : (p + 1) % L + L - 1 = (p + 1) % L + (L - 1) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : p + 1 + (L - 1) = p + L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
          exact this
        · rw [if_neg hd1]
          have hd2 : d % 2 = 0 := by omega
          have ⟨hd', hodd'⟩ := (hstep_d p hp).2 hd0 hd2
          rw [hmem_f ((p + L - 1) % L) (Nat.mod_lt _ hLpos)]
          dsimp only
          rw [hd', if_neg (by omega), if_pos hodd']
          congr 1
          have : ((p + L - 1) % L + 1) % L = p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : p + L - 1 + 1 = p + L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
          exact this
  · -- Edge validity
    intro x hne
    cases hidxOf : B.cyc.idxOf? x with
    | none =>
      have hfx : f x = x := by unfold f cyclePartner; rw [dif_neg hLne, hidxOf]
      exact absurd hfx hne
    | some p =>
      have ⟨hp, hxp, _⟩ := List.idxOf?_eq_some_iff.mp hidxOf
      subst hxp
      rw [hmem_f p hp] at hne ⊢
      dsimp only at hne ⊢
      let L := B.cyc.length
      let d := (p + L - idx.val) % L
      change (if d = 0 then B.cyc[p] else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos) else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos)) ≠ B.cyc[p] at hne
      change adj B.cyc[p] (if d = 0 then B.cyc[p] else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos) else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos)) = true
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hne; exact absurd rfl hne
      · rw [if_neg hd0]
        by_cases hd1 : d % 2 = 1
        · rw [if_pos hd1]
          exact B.edges ⟨p, hp⟩
        · rw [if_neg hd1]
          let q := (p + L - 1) % L
          have hq : q < L := Nat.mod_lt _ hLpos
          have hq1 : (q + 1) % L = p := by
            dsimp only [q]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : p + L - 1 + 1 = p + L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
          have he := B.edges ⟨q, hq⟩
          rw [hadj_symm]
          have hq1' : (q + 1) % B.cyc.length = p := hq1
          have he' : adj B.cyc[q] B.cyc[p] = true := by simpa [hq1'] using he
          exact he'
  · -- Outside B.cyc
    intro x hx
    have hnone : B.cyc.idxOf? x = none := List.idxOf?_eq_none_iff.mpr hx
    unfold f cyclePartner; rw [dif_neg hLne, hnone]
  · -- Fixed at idx
    rw [hmem_f idx.val idx.isLt]
    have h0 : (idx.val + B.cyc.length - idx.val) % B.cyc.length = 0 := by
      have : idx.val + B.cyc.length - idx.val = B.cyc.length := by omega
      rw [this, Nat.mod_self]
    simp [h0]
  · -- Matched inside B.cyc for all x ≠ B.cyc[idx]
    intro x hx hne
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [hmem_f p hp]
    dsimp only
    let L := B.cyc.length
    let d := (p + L - idx.val) % L
    have hd0 : d ≠ 0 := by
      intro hz
      have hpeq : p = idx.val := by
        dsimp only [d, L] at hz
        by_cases hle : idx.val ≤ p
        · have : p + B.cyc.length - idx.val = (p - idx.val) + B.cyc.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz; omega
        · have : p + B.cyc.length - idx.val < B.cyc.length := by omega
          rw [Nat.mod_eq_of_lt this] at hz; omega
      exact hne (by congr 1)
    change (if d = 0 then B.cyc[p] else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos) else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos)) ∈ B.cyc ∧
           (if d = 0 then B.cyc[p] else if d % 2 = 1 then B.cyc[(p + 1) % L]'(Nat.mod_lt _ hLpos) else B.cyc[(p + L - 1) % L]'(Nat.mod_lt _ hLpos)) ≠ B.cyc[p]
    rw [if_neg hd0]
    by_cases hd1 : d % 2 = 1
    · rw [if_pos hd1]
      refine ⟨List.getElem_mem _, fun heq => ?_⟩
      have hidx_eq := (List.nodup_iff_injective_getElem.mp B.nodup)
        (a₁ := ⟨(p + 1) % L, Nat.mod_lt _ hLpos⟩) (a₂ := ⟨p, hp⟩) heq
      simp at hidx_eq
      have hLge := B.len_ge
      by_cases hp1 : p + 1 < L
      · rw [Nat.mod_eq_of_lt hp1] at hidx_eq; omega
      · have : p + 1 = L := by omega
        rw [this, Nat.mod_self] at hidx_eq; omega
    · rw [if_neg hd1]
      refine ⟨List.getElem_mem _, fun heq => ?_⟩
      have hidx_eq := (List.nodup_iff_injective_getElem.mp B.nodup)
        (a₁ := ⟨(p + L - 1) % L, Nat.mod_lt _ hLpos⟩) (a₂ := ⟨p, hp⟩) heq
      simp at hidx_eq
      have hLge := B.len_ge
      by_cases hp0 : p = 0
      · subst hp0; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hidx_eq; omega
      · have : p + L - 1 = (p - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega

/-- Contracted adjacency after contracting an odd cycle `B` into its base vertex `b = B.cyc[0]`. -/
def contractAdj {m : ℕ} (act : Fin m → Bool) (adj : Fin m → Fin m → Bool)
    (cyc : List (Fin m)) (b : Fin m) (x y : Fin m) : Bool :=
  if x == y then false
  else if x == b then cyc.any (fun u => adj u y) && !(y ∈ cyc) && act y
  else if y == b then cyc.any (fun u => adj x u) && !(x ∈ cyc) && act x
  else adj x y && !(x ∈ cyc) && !(y ∈ cyc) && act x && act y

/-- Lift a valid matching `cmate` on the contracted graph `(act', cadj)` back to a valid
matching on `(act, adj)` with `matchedCard` increased by `B.cyc.length - 1`. -/
def liftOneBlossom {m : ℕ} (adj : Fin m → Fin m → Bool)
    (cyc : List (Fin m)) (b : Fin m) (cmate : Fin m → Fin m) : Fin m → Fin m :=
  let partner := cmate b
  let entryIdx : ℕ :=
    if partner = b then 0
    else match cyc.findIdx? (fun u => adj u partner) with
      | some i => i
      | none => 0
  let entryV := cyc.getD entryIdx b
  let inner := cyclePartner cyc entryIdx
  fun x =>
    if x ∈ cyc then
      if x = entryV then (if partner = b then x else partner)
      else inner x
    else if partner ≠ b ∧ x = partner then entryV
    else cmate x

theorem liftOneBlossom_spec {m : ℕ} {act : Fin m → Bool} {adj : Fin m → Fin m → Bool}
    (hadj_symm : ∀ x y, adj x y = adj y x)
    (B : OddCycle act adj)
    (cmate : Fin m → Fin m)
    (b : Fin m) (hb : b = B.cyc[0]'(by have := B.len_ge; omega))
    (hcm : ValidMatching (contractAdj act adj B.cyc b) cmate)
    (hcm_out : ∀ x, x ∈ B.cyc → x ≠ b → cmate x = x) :
    let m' := liftOneBlossom adj B.cyc b cmate
    ValidMatching adj m' ∧
    matchedCard m' = matchedCard cmate + (B.cyc.length - 1) := by
  intro m'
  have hLpos : 0 < B.cyc.length := by have := B.len_ge; omega
  set partner := cmate b
  have hb_mem : b ∈ B.cyc := by rw [hb]; exact List.getElem_mem _
  -- Show `entryIdx < B.cyc.length` and if `partner ≠ b` then `partner ∉ B.cyc` and `adj entryV partner = true`.
  have hpartner_props : partner ≠ b →
      partner ∉ B.cyc ∧ B.cyc.any (fun u => adj u partner) = true ∧ act partner = true := by
    intro hne
    have hedge := hcm.edge b hne
    unfold contractAdj at hedge
    have hneq : (b == partner) = false := beq_false_of_ne hne.symm
    rw [hneq, beq_self_eq_true] at hedge
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hedge
    exact ⟨hedge.1.2, hedge.1.1, hedge.2⟩
  set entryIdx : ℕ :=
    if partner = b then 0
    else match B.cyc.findIdx? (fun u => adj u partner) with
      | some i => i
      | none => 0
  have hentry_lt : entryIdx < B.cyc.length := by
    dsimp only [entryIdx]
    split_ifs with hpb
    · exact hLpos
    · cases hf : B.cyc.findIdx? (fun u => adj u partner) with
      | none => exact hLpos
      | some i => exact (List.findIdx?_eq_some_iff_getElem.mp hf).1
  have hentry_get : B.cyc.getD entryIdx b = B.cyc[entryIdx]'hentry_lt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hentry_lt]
  set entryV := B.cyc.getD entryIdx b
  have hentryV_mem : entryV ∈ B.cyc := by rw [hentry_get]; exact List.getElem_mem _
  have hentry_adj : partner ≠ b → adj entryV partner = true := by
    intro hne
    have hprops := hpartner_props hne
    obtain ⟨u, hu_mem, hu_adj⟩ := List.any_eq_true.mp hprops.2.1
    have hsome : ∃ i, B.cyc.findIdx? (fun u => adj u partner) = some i := by
      cases hf : B.cyc.findIdx? (fun u => adj u partner) with
      | some i => exact ⟨i, rfl⟩
      | none =>
        have := List.findIdx?_eq_none_iff.mp hf u hu_mem
        rw [hu_adj] at this; cases this
    rcases hsome with ⟨i, hi⟩
    have hi_spec := List.findIdx?_eq_some_iff_getElem.mp hi
    have hidx_eq : entryIdx = i := by simp [entryIdx, hne, hi]
    rw [hentry_get]
    simpa [hidx_eq] using hi_spec.2.1
  have hcp := cyclePartner_spec hadj_symm B ⟨entryIdx, hentry_lt⟩
  rcases hcp with ⟨hcp_inv, hcp_edge, hcp_out, hcp_fix, hcp_in⟩
  have hcm_not_cyc : ∀ x, x ∉ B.cyc → cmate x ≠ b → cmate x ∉ B.cyc := by
    intro x hx hnb hmem
    have hne : cmate x ≠ x := fun heq => hx (heq ▸ hmem)
    have h := hcm_out (cmate x) hmem hnb
    rw [hcm.inv] at h
    exact hne h.symm
  have hcm_edge_out : ∀ x, x ∉ B.cyc → x ≠ partner → cmate x ≠ x → adj x (cmate x) = true := by
    intro x hx hxp hne
    have hnb : cmate x ≠ b := by
      intro heq
      have := congrArg cmate heq
      rw [hcm.inv] at this
      exact hxp this
    have hce := hcm.edge x hne
    unfold contractAdj at hce
    have h1 : (x == cmate x) = false := beq_false_of_ne hne.symm
    have h2 : (x == b) = false := beq_false_of_ne (fun heq => hx (heq ▸ hb_mem))
    have h3 : (cmate x == b) = false := beq_false_of_ne hnb
    rw [h1, h2, h3] at hce
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hce
    exact hce.1.1.1.1
  -- 1. ValidMatching
  have hvalid : ValidMatching adj m' := by
    constructor
    · -- Involution
      intro x
      dsimp only [m', liftOneBlossom]
      by_cases hx : x ∈ B.cyc
      · rw [if_pos hx]
        by_cases hxe : x = entryV
        · rw [if_pos hxe]
          by_cases hpb : partner = b
          · rw [if_pos hpb, if_pos hx, if_pos hxe, if_pos hpb]
          · rw [if_neg hpb]
            have hp_not : partner ∉ B.cyc := (hpartner_props hpb).1
            rw [if_neg hp_not, if_pos ⟨hpb, rfl⟩, hxe]
        · rw [if_neg hxe]
          have hxe' : x ≠ B.cyc[entryIdx]'hentry_lt := by rw [← hentry_get]; exact hxe
          obtain ⟨hmem_ix, hne_ix⟩ := hcp_in x hx hxe'
          have hix_ne_e : cyclePartner B.cyc entryIdx x ≠ entryV := by
            intro heq
            have h1 := congrArg (cyclePartner B.cyc entryIdx) heq
            rw [hcp_inv, hentry_get, hcp_fix] at h1
            exact hxe' h1
          rw [if_pos hmem_ix, if_neg hix_ne_e, hcp_inv]
      · rw [if_neg hx]
        by_cases hxp : partner ≠ b ∧ x = partner
        · rw [if_pos hxp, if_pos hentryV_mem, if_pos rfl, if_neg hxp.1, hxp.2]
        · rw [if_neg hxp]
          have hnb : cmate x ≠ b := by
            intro heq
            have hx_eq : x = partner := by
              have := congrArg cmate heq; rw [hcm.inv] at this; exact this
            by_cases hpb : partner = b
            · exact hx (hx_eq ▸ hpb ▸ hb_mem)
            · exact hxp ⟨hpb, hx_eq⟩
          have hcm_not : cmate x ∉ B.cyc := hcm_not_cyc x hx hnb
          have hcm_nep : ¬(partner ≠ b ∧ cmate x = partner) := by
            rintro ⟨_, heq⟩
            have := congrArg cmate heq
            rw [hcm.inv] at this
            have hb_eq : x = b := by
              dsimp only [partner] at this; rw [hcm.inv] at this; exact this
            exact hx (hb_eq ▸ hb_mem)
          rw [if_neg hcm_not, if_neg hcm_nep, hcm.inv]
    · -- Edge validity
      intro x hne
      dsimp only [m', liftOneBlossom] at hne ⊢
      by_cases hx : x ∈ B.cyc
      · rw [if_pos hx] at hne ⊢
        by_cases hxe : x = entryV
        · rw [if_pos hxe] at hne ⊢
          by_cases hpb : partner = b
          · rw [if_pos hpb] at hne; exact absurd rfl hne
          · rw [if_neg hpb]; rw [hxe]; exact hentry_adj hpb
        · rw [if_neg hxe] at hne ⊢
          exact hcp_edge x hne
      · rw [if_neg hx] at hne ⊢
        by_cases hxp : partner ≠ b ∧ x = partner
        · rw [if_pos hxp]; rw [hxp.2, hadj_symm]; exact hentry_adj hxp.1
        · rw [if_neg hxp] at hne ⊢
          have hxp' : x ≠ partner := by
            intro heq
            by_cases hpb : partner = b
            · exact hx (heq ▸ hpb ▸ hb_mem)
            · exact hxp ⟨hpb, heq⟩
          exact hcm_edge_out x hx hxp' hne
  -- 2. Matched cardinality: `matchedCard m' = matchedCard cmate + (B.cyc.length - 1)`
  have hcard : matchedCard m' = matchedCard cmate + (B.cyc.length - 1) := by
    let cycSet : Finset (Fin m) := B.cyc.toFinset
    have hcyc_card : cycSet.card = B.cyc.length := List.toFinset_card_of_nodup B.nodup
    have hsplit : ∀ f : Fin m → Fin m,
        matchedCard f =
          ((Finset.univ.filter fun x => f x ≠ x) ∩ cycSet).card +
          ((Finset.univ.filter fun x => f x ≠ x) \ cycSet).card := by
      intro f; exact (Finset.card_inter_add_card_sdiff _ _).symm
    rw [hsplit m', hsplit cmate]
    -- Outside `cycSet`, `m'` and `cmate` agree on the matched vertices.
    have hout_eq : (Finset.univ.filter fun x => m' x ≠ x) \ cycSet =
        (Finset.univ.filter fun x => cmate x ≠ x) \ cycSet := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, cycSet, List.mem_toFinset]
      constructor
      · rintro ⟨hne, hx⟩
        refine ⟨?_, hx⟩
        dsimp only [m', liftOneBlossom] at hne
        rw [if_neg hx] at hne
        by_cases hxp : partner ≠ b ∧ x = partner
        · rw [hxp.2]; intro hfix
          have h1 : cmate partner = b := hcm.inv b
          exact hxp.1 (hfix.symm.trans h1)
        · rw [if_neg hxp] at hne; exact hne
      · rintro ⟨hne, hx⟩
        refine ⟨?_, hx⟩
        dsimp only [m', liftOneBlossom]
        rw [if_neg hx]
        by_cases hxp : partner ≠ b ∧ x = partner
        · rw [if_pos hxp]; intro heq; exact hx (heq ▸ hentryV_mem)
        · rw [if_neg hxp]; exact hne
    rw [hout_eq]
    -- Inside `cycSet`, `cmate` matches `{b}` iff `partner ≠ b`, while `m'` matches `cycSet` (if `partner ≠ b`) or `cycSet \ {entryV}` (if `partner = b`).
    have hcm_in : ((Finset.univ.filter fun x => cmate x ≠ x) ∩ cycSet).card =
        if partner = b then 0 else 1 := by
      by_cases hpb : partner = b
      · rw [if_pos hpb, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, cycSet, List.mem_toFinset] at hx
        by_cases hxb : x = b
        · subst hxb; exact hx.1 hpb
        · exact hx.1 (hcm_out x hx.2 hxb)
      · rw [if_neg hpb]
        have hsing : (Finset.univ.filter fun x => cmate x ≠ x) ∩ cycSet = {b} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, cycSet,
            List.mem_toFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hne, hmem⟩
            by_contra hxb
            exact hne (hcm_out x hmem hxb)
          · intro hxb; subst hxb; exact ⟨hpb, hb_mem⟩
        rw [hsing, Finset.card_singleton]
    have hm'_in : ((Finset.univ.filter fun x => m' x ≠ x) ∩ cycSet).card =
        if partner = b then B.cyc.length - 1 else B.cyc.length := by
      by_cases hpb : partner = b
      · rw [if_pos hpb]
        have heq_set : (Finset.univ.filter fun x => m' x ≠ x) ∩ cycSet = cycSet.erase entryV := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, cycSet,
            List.mem_toFinset, Finset.mem_erase]
          constructor
          · rintro ⟨hne, hmem⟩
            refine ⟨?_, hmem⟩
            intro hxe
            dsimp only [m', liftOneBlossom] at hne
            rw [if_pos hmem, if_pos hxe, if_pos hpb] at hne
            exact hne rfl
          · rintro ⟨hxe, hmem⟩
            refine ⟨?_, hmem⟩
            dsimp only [m', liftOneBlossom]
            rw [if_pos hmem, if_neg hxe]
            exact (hcp_in x hmem (by rw [← hentry_get]; exact hxe)).2
        rw [heq_set, Finset.card_erase_of_mem (List.mem_toFinset.mpr hentryV_mem), hcyc_card]
      · rw [if_neg hpb]
        have heq_set : (Finset.univ.filter fun x => m' x ≠ x) ∩ cycSet = cycSet := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, cycSet, List.mem_toFinset]
          refine ⟨fun h => h.2, fun hmem => ⟨?_, hmem⟩⟩
          dsimp only [m', liftOneBlossom]
          rw [if_pos hmem]
          by_cases hxe : x = entryV
          · rw [if_pos hxe, if_neg hpb]; intro heq
            exact (hpartner_props hpb).1 (by simpa [partner, heq] using hmem)
          · rw [if_neg hxe]
            exact (hcp_in x hmem (by rw [← hentry_get]; exact hxe)).2
        rw [heq_set, hcyc_card]
    rw [hcm_in, hm'_in]
    split_ifs <;> omega
  exact ⟨hvalid, hcard⟩

end Edmonds
end MMN
