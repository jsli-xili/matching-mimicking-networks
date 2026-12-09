/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.EdmondsPaths

/-!
# Edmonds’ algorithm and its correctness

Alternating-forest invariants, blossom lifting, termination and maximum matching optimality.
-/

namespace MMN
namespace Edmonds

/-! ## 1. Algorithm Definitions -/

/-- Initial blossom search state for `(adj, mate)`. -/
def initBlossomState {m : ℕ} (adj : Fin m → Fin m → Bool) (mate : Fin m → Fin m) : BlossomState m where
  status := .running
  act := fun _ => true
  cadj := adj
  cmate := mate
  inS := fun x => mate x == x
  inT := fun _ => false
  parent := id
  root := id
  depth := fun _ => 0
  owner := id
  blossoms := []

/-- Find the first active edge `(u, v)` with `u ∈ S`, `v ∉ T`. -/
def findActiveEdge {m : ℕ} (st : BlossomState m) : Option (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun u =>
    if st.act u && st.inS u then
      (List.finRange m).filterMap fun v =>
        if st.act v && !st.inT v && st.cadj u v then some (u, v) else none
    else []).head?

/-- One step of Edmonds' flat-loop alternating-forest / blossom-contraction search. -/
def blossomStep {m : ℕ} (st : BlossomState m) : BlossomState m :=
  match st.status with
  | .augment _ _ => st
  | .stuck => st
  | .running =>
    match findActiveEdge st with
    | none => { st with status := .stuck }
    | some (u, v) =>
      if !st.inS v then
        let w := st.cmate v
        { st with
          inT := fun x => if x = v then true else st.inT x
          inS := fun x => if x = w then true else st.inS x
          parent := fun x => if x = v then u else if x = w then v else st.parent x
          root := fun x => if x = v || x = w then st.root u else st.root x
          depth := fun x => if x = v then st.depth u + 1 else if x = w then st.depth u + 2 else st.depth x }
      else if st.root u ≠ st.root v then
        { st with status := .augment u v }
      else
        let (b, cyc) := findBlossomCycle st.parent u v
        let act' : Fin m → Bool := fun x => st.act x && (x == b || !(x ∈ cyc))
        let cadj' := contractAdj st.act st.cadj cyc b
        let cmate' : Fin m → Fin m := fun x => if x ∈ cyc ∧ x ≠ b then x else st.cmate x
        let inS' : Fin m → Bool := fun x => if x ∈ cyc then (x == b) else st.inS x
        let inT' : Fin m → Bool := fun x => if x ∈ cyc then false else st.inT x
        let parent' : Fin m → Fin m := fun x =>
          if x ∈ cyc then (if x = b then st.parent b else x)
          else if st.inT x && (st.parent x ∈ cyc) then b
          else st.parent x
        let owner' : Fin m → Fin m := fun x => if st.owner x ∈ cyc then b else st.owner x
        { st with
          act := act'
          cadj := cadj'
          cmate := cmate'
          inS := inS'
          inT := inT'
          parent := parent'
          owner := owner'
          blossoms := ⟨b, cyc, st.cadj⟩ :: st.blossoms }

/-- Run `3 * m + 1` steps of `blossomStep` and return an augmented matching if found. -/
def edmondsAugment {m : ℕ} (adj : Fin m → Fin m → Bool) (mate : Fin m → Fin m) :
    Option (Fin m → Fin m) :=
  let stFinal := blossomStep^[3 * m + 1] (initBlossomState adj mate)
  match stFinal.status with
  | .augment u v =>
    some (liftBlossomStack stFinal.blossoms (augmentAlongPaths stFinal.cmate stFinal.parent u v))
  | _ => none

/-- Compute a maximum matching on `(Fin m, adj)` by `m` augmentations from the empty matching. -/
def edmondsMaxMatching {m : ℕ} (adj : Fin m → Fin m → Bool) : Fin m → Fin m :=
  (fun mate => match edmondsAugment adj mate with | some mate' => mate' | none => mate)^[m] id

/-- Decide whether `(Fin m, adj)` has a perfect matching. -/
def edmondsHasPerfectMatching {m : ℕ} (adj : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all fun x => edmondsMaxMatching adj x != x

/-! ## 2. `findActiveEdge` Specification and Potential Function -/

private theorem findActiveEdge_some {m : ℕ} {st : BlossomState m} {u v : Fin m}
    (h : findActiveEdge st = some (u, v)) :
    st.act u = true ∧ st.inS u = true ∧ st.act v = true ∧ st.inT v = false ∧ st.cadj u v = true := by
  unfold findActiveEdge at h
  have hmem := List.mem_of_head? h
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨u', hu'⟩
  by_cases hcond : (st.act u' && st.inS u') = true
  · rw [if_pos hcond] at hu'
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hu'
    rcases hu' with ⟨v', hv'⟩
    by_cases hvcond : (st.act v' && !st.inT v' && st.cadj u' v') = true
    · rw [if_pos hvcond] at hv'
      injection hv' with hpair
      have h1 : u' = u := congrArg Prod.fst hpair
      have h2 : v' = v := congrArg Prod.snd hpair
      subst h1; subst h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond hvcond
      exact ⟨hcond.1, hcond.2, hvcond.1.1, hvcond.1.2, hvcond.2⟩
    · rw [if_neg hvcond] at hv'; cases hv'
  · rw [if_neg hcond] at hu'; simp at hu'

private theorem findActiveEdge_none {m : ℕ} {st : BlossomState m}
    (h : findActiveEdge st = none) :
    ∀ u v : Fin m, st.act u = true → st.inS u = true → st.act v = true →
      st.inT v = false → st.cadj u v = false := by
  intro u v hau huS hav hvT
  by_contra hne
  have huv : st.cadj u v = true := by cases h1 : st.cadj u v <;> simp_all
  unfold findActiveEdge at h
  have hnil := List.head?_eq_none_iff.mp h
  have hmem : (u, v) ∈ (List.finRange m).flatMap fun u' =>
      if st.act u' && st.inS u' then
        (List.finRange m).filterMap fun v' =>
          if st.act v' && !st.inT v' && st.cadj u' v' then some (u', v') else none
      else [] := by
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_finRange u, ?_⟩
    rw [if_pos (by simp [hau, huS]), List.mem_filterMap]
    refine ⟨v, List.mem_finRange v, ?_⟩
    rw [if_pos (by simp [hav, hvT, huv])]
  rw [hnil] at hmem; simp at hmem

/-- Termination potential: `2 * |act| + (m - |S| - |T|)`. -/
def blossomPot {m : ℕ} (st : BlossomState m) : ℕ :=
  2 * (Finset.univ.filter fun x => st.act x = true).card +
  (m - (Finset.univ.filter fun x => st.inS x = true).card -
       (Finset.univ.filter fun x => st.inT x = true).card)

theorem blossomPot_le {m : ℕ} (st : BlossomState m) : blossomPot st ≤ 3 * m := by
  unfold blossomPot
  have h1 : (Finset.univ.filter fun x : Fin m => st.act x = true).card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun x => st.act x = true)
  omega

/-! ## 3. Initial Invariant & Step Preservation -/

theorem initBlossomState_inv {m : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    (hsi : SymmIrrefl adj) (hm : ValidMatching adj mate0) :
    BlossomInv adj mate0 0 (initBlossomState adj mate0) where
  cadj_si := hsi
  cadj_act := fun _ _ _ => ⟨rfl, rfl⟩
  cmate_valid := hm
  cmate_inact := fun _ h => by simp [initBlossomState] at h
  S_act := fun _ _ => rfl
  T_act := fun _ h => by simp [initBlossomState] at h
  ST_disj := fun _ h => by simp [initBlossomState] at h
  exp_inS := fun x _ h => by change mate0 x = x at h; change (mate0 x == x) = true; rw [h]; exact beq_self_eq_true x
  T_matched_S := fun _ h => by simp [initBlossomState] at h
  S_matched_T := fun _ hS hne => by simp [initBlossomState] at hS; exact absurd hS hne
  depth_le := fun _ => le_rfl
  root_spec := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  T_forest := fun _ h => by simp [initBlossomState] at h
  S_forest := fun _ hS hne => by simp [initBlossomState] at hS; exact absurd hS hne
  owner_act := fun _ => rfl
  owner_odd := fun a _ => by
    have hsing : (Finset.univ.filter fun v : Fin m => v = a) = {a} := by ext v; simp
    change (Finset.univ.filter fun v : Fin m => v = a).card % 2 = 1
    rw [hsing]; simp
  owner_notS_sing := fun _ _ _ hv => hv
  owner_edge := fun _ _ h _ => h
  exp_eq := by simp [initBlossomState, exposedCard]
  lift_ok := fun _ hcm _ hcard => ⟨hcm, hcard⟩

/-- Auxiliary: `S` and `T` cardinality sum is `≤ |act| ≤ m`. -/
private theorem ST_card_le {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) :
    (Finset.univ.filter fun x => st.inS x = true).card +
    (Finset.univ.filter fun x => st.inT x = true).card ≤ m := by
  have hdisj : Disjoint (Finset.univ.filter fun x => st.inS x = true)
      (Finset.univ.filter fun x => st.inT x = true) := by
    rw [Finset.disjoint_left]
    intro x hS hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    exact hinv.ST_disj x ⟨hS, hT⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  have hle := Finset.card_le_univ ((Finset.univ.filter fun x => st.inS x = true) ∪ (Finset.univ.filter fun x => st.inT x = true))
  simpa [Fintype.card_fin] using hle

/-- Auxiliary: `|S| = |T| + exposedCard mate0` under `BlossomInv`. -/
private theorem S_card_eq_T_add_exp {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) :
    (Finset.univ.filter fun x => st.inS x = true).card =
      (Finset.univ.filter fun x => st.inT x = true).card + exposedCard mate0 := by
  let S := Finset.univ.filter fun x : Fin m => st.inS x = true
  let T := Finset.univ.filter fun x : Fin m => st.inT x = true
  let S_exp := S.filter fun x => st.cmate x = x
  let S_mat := S.filter fun x => st.cmate x ≠ x
  have hS_split : S.card = S_mat.card + S_exp.card := by
    simpa [S_mat, S_exp] using (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => st.cmate x ≠ x)).symm
  have hSexp_eq : S_exp = Finset.univ.filter fun x => st.act x = true ∧ st.cmate x = x := by
    ext x
    simp only [S_exp, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hS, hf⟩ => ⟨hinv.S_act x hS, hf⟩, fun ⟨ha, hf⟩ => ⟨hinv.exp_inS x ha hf, hf⟩⟩
  have hbij : S_mat.card = T.card := by
    refine Finset.card_bij (fun x _ => st.cmate x) ?_ ?_ ?_
    · intro x hx
      simp only [S_mat, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hinv.S_matched_T x hx.1 hx.2
    · intro x _ y _ heq
      have := congrArg st.cmate heq
      simpa [hinv.cmate_valid.inv] using this
    · intro y hy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨hne, hS⟩ := hinv.T_matched_S y hy
      refine ⟨st.cmate y, ?_, hinv.cmate_valid.inv y⟩
      simp only [S_mat, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hS, fun h => hne (by rw [hinv.cmate_valid.inv] at h; exact h.symm)⟩
  rw [hS_split, hbij, hSexp_eq, hinv.exp_eq]

set_option maxHeartbeats 800000 in
/-- Auxiliary: `blossomStep` preserves `BlossomInv` (increasing depth bound by at most 2),
and strictly decreases `blossomPot` whenever it remains `.running`, and sets valid witnesses
when transitioning to `.augment` or `.stuck`. -/
theorem blossomStep_preserves {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) (hD : D ≤ 6 * m)
    (hrun : st.status = .running) :
    BlossomInv adj mate0 (D + 2) (blossomStep st) ∧
    match (blossomStep st).status with
    | .running => blossomPot (blossomStep st) < blossomPot st
    | .augment u v =>
      (blossomStep st).inS u = true ∧ (blossomStep st).inS v = true ∧
      (blossomStep st).cadj u v = true ∧ (blossomStep st).root u ≠ (blossomStep st).root v
    | .stuck =>
      ∀ u v : Fin m, (blossomStep st).act u = true → (blossomStep st).inS u = true →
        (blossomStep st).act v = true → (blossomStep st).inT v = false →
        (blossomStep st).cadj u v = false := by
  have hinv_up : BlossomInv adj mate0 (D + 2) st :=
    { hinv with depth_le := fun x => (hinv.depth_le x).trans (by omega) }
  unfold blossomStep
  rw [hrun]
  dsimp only
  cases hfe : findActiveEdge st with
  | none =>
    refine ⟨{ hinv_up with }, findActiveEdge_none hfe⟩
  | some uv =>
    rcases uv with ⟨u, v⟩
    dsimp only
    obtain ⟨hau, huS, hav, hvT, huv⟩ := findActiveEdge_some hfe
    by_cases hvS : st.inS v = true
    · -- `v ∈ S`: Case 2 (augment) or Case 3 (blossom contraction)
      have hvS_not : (!st.inS v) = false := by simp [hvS]
      rw [hvS_not]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hdiff : st.root u ≠ st.root v
      · rw [if_pos hdiff]
        exact ⟨{ hinv_up with }, huS, hvS, huv, hdiff⟩
      · -- Case 3: Blossom contraction!
        rw [if_neg hdiff]
        have hsame : st.root u = st.root v := not_ne_iff.mp hdiff
        have hbc := findBlossomCycle_spec hinv hD u v huS hvS huv hsame
        set b := (findBlossomCycle st.parent u v).1
        set cyc := (findBlossomCycle st.parent u v).2
        rcases hbc with ⟨hbS, ⟨B, hBcyc, hb0⟩, hcyc_all, hcyc_mate, hbmate_out⟩
        have hBcyc' : B.cyc = cyc := hBcyc
        have hb_mem : b ∈ cyc := by
          have h0 : B.cyc[0]'(by have := B.len_ge; omega) ∈ B.cyc := List.getElem_mem _
          rw [← hb0, hBcyc'] at h0; exact h0
        have hcyc_act : ∀ x ∈ cyc, st.act x = true := fun x hx => B.mem_act x (hBcyc'.symm ▸ hx)
        have hcyc_len : 3 ≤ cyc.length := hBcyc' ▸ B.len_ge
        have hcyc_odd : cyc.length % 2 = 1 := hBcyc' ▸ B.odd
        have hcyc_nd : cyc.Nodup := hBcyc' ▸ B.nodup
        -- Shorthands for new state fields
        let act' : Fin m → Bool := fun x => st.act x && (x == b || !(x ∈ cyc))
        let cadj' := contractAdj st.act st.cadj cyc b
        let cmate' : Fin m → Fin m := fun x => if x ∈ cyc ∧ x ≠ b then x else st.cmate x
        let inS' : Fin m → Bool := fun x => if x ∈ cyc then (x == b) else st.inS x
        let inT' : Fin m → Bool := fun x => if x ∈ cyc then false else st.inT x
        let parent' : Fin m → Fin m := fun x =>
          if x ∈ cyc then (if x = b then st.parent b else x)
          else if st.inT x && (st.parent x ∈ cyc) then b
          else st.parent x
        let owner' : Fin m → Fin m := fun x => if st.owner x ∈ cyc then b else st.owner x
        have hact'_iff : ∀ x, act' x = true ↔ st.act x = true ∧ (x = b ∨ x ∉ cyc) := by
          intro x; simp [act']
        have hact'_b : act' b = true := (hact'_iff b).mpr ⟨hinv.S_act b hbS, Or.inl rfl⟩
        have hcadj'_si : SymmIrrefl cadj' := by
          constructor
          · intro x y
            unfold cadj' contractAdj
            by_cases hxy : x = y
            · subst hxy; simp
            · have h1 : (x == y) = false := beq_false_of_ne hxy
              have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
              rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hxb : x = b
              · subst hxb
                have hyb : (y == b) = false := h2
                rw [beq_self_eq_true, hyb]; simp only [↓reduceIte, Bool.false_eq_true]
                congr 2
                exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true]; exact exists_congr fun z => and_congr_right fun _ => by rw [hinv.cadj_si.1])
              · have hxb' : (x == b) = false := beq_false_of_ne hxb
                rw [hxb']; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hyb : y = b
                · subst hyb
                  rw [beq_self_eq_true]; simp only [↓reduceIte]
                  congr 2
                  exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true]; exact exists_congr fun z => and_congr_right fun _ => by rw [hinv.cadj_si.1])
                · have hyb' : (y == b) = false := beq_false_of_ne hyb
                  rw [hyb']; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hinv.cadj_si.1 x y]; cases st.cadj y x <;> cases (decide (x ∈ cyc)) <;>
                    cases (decide (y ∈ cyc)) <;> cases st.act x <;> cases st.act y <;> rfl
          · intro x; simp [cadj', contractAdj]
        have hcadj'_act : ∀ x y, cadj' x y = true → act' x = true ∧ act' y = true := by
          intro x y h
          unfold cadj' contractAdj at h
          by_cases hxy : x = y
          · subst hxy; simp at h
          · rw [beq_false_of_ne hxy] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hxb : x = b
            · subst hxb; rw [beq_self_eq_true] at h
              simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
              exact ⟨hact'_b, (hact'_iff y).mpr ⟨h.2, Or.inr h.1.2⟩⟩
            · rw [beq_false_of_ne hxb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              by_cases hyb : y = b
              · subst hyb; rw [beq_self_eq_true] at h
                simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
                exact ⟨(hact'_iff x).mpr ⟨h.2, Or.inr h.1.2⟩, hact'_b⟩
              · rw [beq_false_of_ne hyb] at h
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not] at h
                exact ⟨(hact'_iff x).mpr ⟨h.1.2, Or.inr h.1.1.1.2⟩, (hact'_iff y).mpr ⟨h.2, Or.inr h.1.1.2⟩⟩
        have hcmate'_out_cyc : ∀ x, x ∉ cyc → st.cmate x ∉ cyc ∨ st.cmate x = b := by
          intro x hx
          by_cases hmb : st.cmate x = b
          · exact Or.inr hmb
          · left; intro hmem
            have := hcyc_mate (st.cmate x) hmem hmb
            rw [hinv.cmate_valid.inv] at this
            exact hx this
        have hcmate'_valid : ValidMatching cadj' cmate' := by
          constructor
          · intro x
            dsimp only [cmate']
            by_cases hx : x ∈ cyc ∧ x ≠ b
            · rw [if_pos hx, if_pos hx]
            · rw [if_neg hx]
              by_cases hxb : x = b
              · subst hxb
                have hnot : ¬(st.cmate b ∈ cyc ∧ st.cmate b ≠ b) := by
                  rintro ⟨hm, hne⟩
                  rcases hbmate_out with h1 | h2
                  · exact h1 hm
                  · exact hne h2
                rw [if_neg hnot, hinv.cmate_valid.inv]
              · have hxnot : x ∉ cyc := fun h => hx ⟨h, hxb⟩
                have hnot : ¬(st.cmate x ∈ cyc ∧ st.cmate x ≠ b) := by
                  rintro ⟨hm, hne⟩
                  rcases hcmate'_out_cyc x hxnot with h1 | h2
                  · exact h1 hm
                  · exact hne h2
                rw [if_neg hnot, hinv.cmate_valid.inv]
          · intro x hne
            dsimp only [cmate'] at hne ⊢
            by_cases hx : x ∈ cyc ∧ x ≠ b
            · rw [if_pos hx] at hne; exact absurd rfl hne
            · rw [if_neg hx] at hne ⊢
              have hedge := hinv.cmate_valid.edge x hne
              obtain ⟨hax, hamx⟩ := hinv.cadj_act x (st.cmate x) hedge
              unfold cadj' contractAdj
              rw [beq_false_of_ne hne.symm]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hxb : x = b
              · subst hxb
                rw [beq_self_eq_true]; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not]
                have hnot : st.cmate b ∉ cyc := by
                  rcases hbmate_out with h1 | h2
                  · exact h1
                  · exact absurd h2 hne
                exact ⟨⟨List.any_eq_true.mpr ⟨b, hb_mem, hedge⟩, hnot⟩, hamx⟩
              · have hxnot : x ∉ cyc := fun h => hx ⟨h, hxb⟩
                rw [beq_false_of_ne hxb]; simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hmb : st.cmate x = b
                · rw [hmb, beq_self_eq_true]; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  exact ⟨⟨List.any_eq_true.mpr ⟨b, hb_mem, hmb ▸ hedge⟩, hxnot⟩, hax⟩
                · rw [beq_false_of_ne hmb]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                    Bool.not_eq_true', decide_eq_false_iff_not]
                  have hmnot : st.cmate x ∉ cyc := by
                    rcases hcmate'_out_cyc x hxnot with h1 | h2
                    · exact h1
                    · exact absurd h2 hmb
                  exact ⟨⟨⟨⟨hedge, hxnot⟩, hmnot⟩, hax⟩, hamx⟩
        have hcmate'_card : matchedCard st.cmate = matchedCard cmate' + (cyc.length - 1) := by
          let cycSet := cyc.toFinset
          have hcyc_card : cycSet.card = cyc.length := List.toFinset_card_of_nodup hcyc_nd
          have hsplit : ∀ f : Fin m → Fin m,
              matchedCard f =
                ((Finset.univ.filter fun x => f x ≠ x) ∩ cycSet).card +
                ((Finset.univ.filter fun x => f x ≠ x) \ cycSet).card := fun f =>
            (Finset.card_inter_add_card_sdiff _ _).symm
          rw [hsplit st.cmate, hsplit cmate']
          have hout : (Finset.univ.filter fun x => st.cmate x ≠ x) \ cycSet =
              (Finset.univ.filter fun x => cmate' x ≠ x) \ cycSet := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              cycSet, List.mem_toFinset, cmate']
            constructor
            · rintro ⟨hne, hx⟩; rw [if_neg (fun h => hx h.1)]; exact ⟨hne, hx⟩
            · rintro ⟨hne, hx⟩; rw [if_neg (fun h => hx h.1)] at hne; exact ⟨hne, hx⟩
          rw [hout]
          have hin_st : ((Finset.univ.filter fun x => st.cmate x ≠ x) ∩ cycSet).card =
              if st.cmate b = b then cyc.length - 1 else cyc.length := by
            have hne_other : ∀ x ∈ cyc, x ≠ b → st.cmate x ≠ x := by
              intro x hx hxb hfix
              have hS : st.inS x = true := hinv.exp_inS x (hcyc_act x hx) hfix
              have hd0 := (hinv.root_spec x hS hfix).1
              have hle : st.depth b ≤ st.depth x := (hcyc_all x hx).2.1
              have hdb0 : st.depth b = 0 := by omega
              have hbfix : st.cmate b = b := by
                by_contra hnb; have := (hinv.S_forest b hbS hnb).2.1; omega
              have hrt_x := (hinv.root_spec x hS hfix).2.2
              have hrt_b := (hinv.root_spec b hbS hbfix).2.2
              have hrt_eq := (hcyc_all x hx).2.2
              rw [hrt_x, hrt_b] at hrt_eq
              exact hxb hrt_eq
            by_cases hbf : st.cmate b = b
            · rw [if_pos hbf]
              have hset : (Finset.univ.filter fun x => st.cmate x ≠ x) ∩ cycSet = cycSet.erase b := by
                ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_erase, cycSet, List.mem_toFinset]
                exact ⟨fun ⟨hne, hm⟩ => ⟨fun heq => hne (heq ▸ hbf), hm⟩,
                       fun ⟨hne, hm⟩ => ⟨hne_other x hm hne, hm⟩⟩
              rw [hset, Finset.card_erase_of_mem (List.mem_toFinset.mpr hb_mem), hcyc_card]
            · rw [if_neg hbf]
              have hset : (Finset.univ.filter fun x => st.cmate x ≠ x) ∩ cycSet = cycSet := by
                ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                  cycSet, List.mem_toFinset]
                refine ⟨fun h => h.2, fun hm => ⟨?_, hm⟩⟩
                by_cases hxb : x = b
                · subst hxb; exact hbf
                · exact hne_other x hm hxb
              rw [hset, hcyc_card]
          have hin_cm : ((Finset.univ.filter fun x => cmate' x ≠ x) ∩ cycSet).card =
              if st.cmate b = b then 0 else 1 := by
            by_cases hbf : st.cmate b = b
            · rw [if_pos hbf, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro x hx
              simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                cycSet, List.mem_toFinset, cmate'] at hx
              by_cases hxb : x = b
              · subst hxb; simp [hbf] at hx
              · rw [if_pos ⟨hx.2, hxb⟩] at hx; exact hx.1 rfl
            · rw [if_neg hbf]
              have hset : (Finset.univ.filter fun x => cmate' x ≠ x) ∩ cycSet = {b} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, cycSet, List.mem_toFinset, cmate']
                constructor
                · rintro ⟨hne, hm⟩
                  by_contra hxb
                  rw [if_pos ⟨hm, hxb⟩] at hne; exact hne rfl
                · intro hxb; subst hxb; simp [hbf, hb_mem]
              rw [hset, Finset.card_singleton]
          rw [hin_st, hin_cm]; split_ifs <;> omega
        -- Build `BlossomInv` for contracted state
        have hinv' : BlossomInv adj mate0 (D + 2)
            { st with act := act', cadj := cadj', cmate := cmate', inS := inS', inT := inT',
                      parent := parent', owner := owner', blossoms := ⟨b, cyc, st.cadj⟩ :: st.blossoms } := by
          refine
            { cadj_si := hcadj'_si
              cadj_act := hcadj'_act
              cmate_valid := hcmate'_valid
              cmate_inact := fun x hfx => by
                dsimp only [cmate']
                by_cases hx : x ∈ cyc ∧ x ≠ b
                · rw [if_pos hx]
                · rw [if_neg hx]
                  have hstf : st.act x = false := by
                    by_contra hne
                    have hact : st.act x = true := by cases h1 : st.act x <;> simp_all
                    have : act' x = true := (hact'_iff x).mpr ⟨hact, by tauto⟩
                    exact Bool.false_ne_true (hfx.symm.trans this)
                  exact hinv.cmate_inact x hstf
              S_act := fun x hS => by
                dsimp only [inS'] at hS
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hS; simp only [beq_iff_eq] at hS; subst hS; exact hact'_b
                · rw [if_neg hx] at hS; exact (hact'_iff x).mpr ⟨hinv.S_act x hS, Or.inr hx⟩
              T_act := fun x hT => by
                dsimp only [inT'] at hT
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hT; cases hT
                · rw [if_neg hx] at hT; exact (hact'_iff x).mpr ⟨hinv.T_act x hT, Or.inr hx⟩
              ST_disj := fun x ⟨hS, hT⟩ => by
                dsimp only [inS', inT'] at hS hT
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hT; cases hT
                · rw [if_neg hx] at hS hT; exact hinv.ST_disj x ⟨hS, hT⟩
              exp_inS := fun x hact hfix => by
                obtain ⟨hsta, hbor⟩ := (hact'_iff x).mp hact
                dsimp only [inS', cmate'] at hfix ⊢
                rcases hbor with rfl | hxnot
                · simp [hb_mem]
                · rw [if_neg (fun h => hxnot h.1)] at hfix
                  rw [if_neg hxnot]; exact hinv.exp_inS x hsta hfix
              T_matched_S := fun x hT => by
                dsimp only [inT'] at hT
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hT; cases hT
                · rw [if_neg hx] at hT
                  obtain ⟨hne, hS⟩ := hinv.T_matched_S x hT
                  have hcm_eq : cmate' x = st.cmate x := by dsimp only [cmate']; rw [if_neg (fun h => hx h.1)]
                  dsimp only; rw [hcm_eq]
                  refine ⟨hne, ?_⟩
                  dsimp only [inS']
                  rcases hcmate'_out_cyc x hx with hnot | hbe
                  · rw [if_neg hnot]; exact hS
                  · rw [hbe, if_pos hb_mem, beq_self_eq_true]
              S_matched_T := fun x hS hne => by
                dsimp only [inS', cmate'] at hS hne ⊢
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hS; simp only [beq_iff_eq] at hS; subst hS
                  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hne ⊢
                  have hnot : st.cmate b ∉ cyc := by
                    rcases hbmate_out with h1 | h2
                    · exact h1
                    · exact absurd h2 hne
                  dsimp only [inT']; rw [if_neg hnot]; exact hinv.S_matched_T b hbS hne
                · rw [if_neg hx] at hS
                  rw [if_neg (fun h => hx h.1)] at hne ⊢
                  have hT := hinv.S_matched_T x hS hne
                  have hnot : st.cmate x ∉ cyc := by
                    rcases hcmate'_out_cyc x hx with h1 | h2
                    · exact h1
                    · exact absurd ⟨hbS, h2 ▸ hT⟩ (hinv.ST_disj b)
                  dsimp only [inT']; rw [if_neg hnot]; exact hT
              depth_le := fun x => (hinv.depth_le x).trans (by omega)
              root_spec := fun x hS hfix => by
                dsimp only [inS', cmate', parent'] at hS hfix ⊢
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hS; simp only [beq_iff_eq] at hS; subst hS
                  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hfix
                  rw [if_pos hb_mem, if_pos rfl]
                  exact hinv.root_spec b hbS hfix
                · rw [if_neg hx] at hS
                  rw [if_neg (fun h => hx h.1)] at hfix
                  have hnotT : st.inT x = false := by
                    cases h : st.inT x
                    · rfl
                    · exact absurd ⟨hS, h⟩ (hinv.ST_disj x)
                  rw [if_neg hx, hnotT]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact hinv.root_spec x hS hfix
              T_forest := fun x hT => by
                dsimp only [inT'] at hT
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hT; cases hT
                · rw [if_neg hx] at hT
                  have htf := hinv.T_forest x hT
                  dsimp only [parent']
                  rw [if_neg hx, hT, Bool.true_and]
                  by_cases hp : st.parent x ∈ cyc
                  · rw [if_pos (by simp [hp])]
                    have hpx_props := hcyc_all (st.parent x) hp
                    refine ⟨htf.1, by simp [inS', hb_mem], lt_of_le_of_lt hpx_props.2.1 htf.2.2.1,
                      by rw [← hpx_props.2.2, htf.2.2.2.1], ?_⟩
                    unfold cadj' contractAdj
                    have hbx : b ≠ x := fun heq => hx (heq ▸ hb_mem)
                    rw [beq_false_of_ne hbx, beq_self_eq_true]
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                      decide_eq_false_iff_not]
                    exact ⟨⟨List.any_eq_true.mpr ⟨st.parent x, hp, htf.2.2.2.2⟩, hx⟩, hinv.T_act x hT⟩
                  · rw [if_neg (by simp [hp])]
                    refine ⟨htf.1, by simp [inS', hp, htf.2.1], htf.2.2.1, htf.2.2.2.1, ?_⟩
                    unfold cadj' contractAdj
                    have hne_px : st.parent x ≠ x := fun heq => by rw [heq] at htf; exact lt_irrefl _ htf.2.2.1
                    have hne_pb : st.parent x ≠ b := fun heq => hp (heq ▸ hb_mem)
                    have hne_xb : x ≠ b := fun heq => hx (heq ▸ hb_mem)
                    rw [beq_false_of_ne hne_px, beq_false_of_ne hne_pb, beq_false_of_ne hne_xb]
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                      decide_eq_false_iff_not]
                    exact ⟨⟨⟨⟨htf.2.2.2.2, hp⟩, hx⟩, hinv.S_act _ htf.2.1⟩, hinv.T_act x hT⟩
              S_forest := fun x hS hne => by
                dsimp only [inS', cmate', parent'] at hS hne ⊢
                by_cases hx : x ∈ cyc
                · rw [if_pos hx] at hS; simp only [beq_iff_eq] at hS; subst hS
                  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hb_mem] at hne ⊢
                  exact hinv.S_forest b hbS hne
                · rw [if_neg hx] at hS
                  have hnot : ¬(x ∈ cyc ∧ x ≠ b) := fun h => hx h.1
                  rw [if_neg hnot] at hne ⊢
                  have hnotT : st.inT x = false := by
                    cases h : st.inT x
                    · rfl
                    · exact absurd ⟨hS, h⟩ (hinv.ST_disj x)
                  rw [if_neg hx, hnotT]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact hinv.S_forest x hS hne
              owner_act := fun v => by
                dsimp only [owner']
                by_cases hv : st.owner v ∈ cyc
                · rw [if_pos hv]; exact hact'_b
                · rw [if_neg hv]; exact (hact'_iff _).mpr ⟨hinv.owner_act v, Or.inr hv⟩
              owner_odd := fun a ha => by
                obtain ⟨hsta, hbor⟩ := (hact'_iff a).mp ha
                rcases hbor with rfl | hanot
                · -- Fiber of `b` is the disjoint union of fibers of `x ∈ cyc` (odd number of odd fibers = odd!)
                  have hfib : (Finset.univ.filter fun v : Fin m => owner' v = b) =
                      cyc.toFinset.biUnion (fun c => Finset.univ.filter fun v => st.owner v = c) := by
                    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                      List.mem_toFinset, owner']
                    constructor
                    · intro h
                      by_cases hv : st.owner v ∈ cyc
                      · exact ⟨st.owner v, hv, rfl⟩
                      · rw [if_neg hv] at h; exact ⟨b, hb_mem, h⟩
                    · rintro ⟨c, hc, hvc⟩; rw [hvc, if_pos hc]
                  rw [hfib, Finset.card_biUnion]
                  · have hodd_sum : ∀ s : Finset (Fin m), (∀ c ∈ s, (Finset.univ.filter fun v => st.owner v = c).card % 2 = 1) →
                        (∑ c ∈ s, (Finset.univ.filter fun v => st.owner v = c).card) % 2 = s.card % 2 := by
                      intro s
                      induction s using Finset.induction with
                      | empty => intro _; simp
                      | insert c s hcs ih =>
                        intro hall
                        rw [Finset.sum_insert hcs, Finset.card_insert_of_notMem hcs]
                        have h1 := hall c (Finset.mem_insert_self c s)
                        have h2 := ih (fun x hx => hall x (Finset.mem_insert_of_mem hx))
                        omega
                    rw [hodd_sum cyc.toFinset (fun c hc => hinv.owner_odd c (hcyc_act c (List.mem_toFinset.mp hc))),
                        List.toFinset_card_of_nodup hcyc_nd]
                    exact hcyc_odd
                  · intro c1 _ c2 _ hne
                    change Disjoint _ _; rw [Finset.disjoint_left]
                    intro v hv1 hv2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
                    exact hne (hv1.symm.trans hv2)
                · have hfib : (Finset.univ.filter fun v : Fin m => owner' v = a) =
                      (Finset.univ.filter fun v : Fin m => st.owner v = a) := by
                    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, owner']
                    by_cases hv : st.owner v ∈ cyc
                    · rw [if_pos hv]; exact ⟨fun h => absurd (h ▸ hb_mem) hanot, fun h => absurd (h ▸ hv) hanot⟩
                    · rw [if_neg hv]
                  rw [hfib]; exact hinv.owner_odd a hsta
              owner_notS_sing := fun a hnotS v hv => by
                dsimp only [inS'] at hnotS
                dsimp only [owner'] at hv
                by_cases hvo : st.owner v ∈ cyc
                · rw [if_pos hvo] at hv
                  rw [← hv, if_pos hb_mem, beq_self_eq_true] at hnotS; cases hnotS
                · rw [if_neg hvo] at hv
                  have hanot : a ∉ cyc := fun hm => hvo (hv.symm ▸ hm)
                  rw [if_neg hanot] at hnotS
                  exact hinv.owner_notS_sing a hnotS v hv
              owner_edge := fun x y hxy hne => by
                have hne_old : st.owner x ≠ st.owner y := fun heq => hne (by simp [owner', heq])
                have he := hinv.owner_edge x y hxy hne_old
                dsimp only [owner'] at hne ⊢
                unfold cadj' contractAdj
                by_cases hx : st.owner x ∈ cyc <;> by_cases hy : st.owner y ∈ cyc
                · rw [if_pos hx, if_pos hy] at hne; exact absurd rfl hne
                · rw [if_pos hx, if_neg hy] at hne ⊢
                  rw [beq_false_of_ne hne, beq_self_eq_true]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  exact ⟨⟨List.any_eq_true.mpr ⟨st.owner x, hx, he⟩, hy⟩, hinv.owner_act y⟩
                · rw [if_neg hx, if_pos hy] at hne ⊢
                  rw [beq_false_of_ne hne, beq_self_eq_true]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  exact ⟨⟨List.any_eq_true.mpr ⟨st.owner y, hy, he⟩, hx⟩, hinv.owner_act x⟩
                · rw [if_neg hx, if_neg hy] at hne ⊢
                  have hxb : st.owner x ≠ b := fun h => hx (h ▸ hb_mem)
                  have hyb : st.owner y ≠ b := fun h => hy (h ▸ hb_mem)
                  rw [beq_false_of_ne hne, beq_false_of_ne hxb, beq_false_of_ne hyb]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not]
                  exact ⟨⟨⟨⟨he, hx⟩, hy⟩, hinv.owner_act x⟩, hinv.owner_act y⟩
              exp_eq := by
                have hset : (Finset.univ.filter fun x => act' x = true ∧ cmate' x = x) =
                    (Finset.univ.filter fun x => st.act x = true ∧ st.cmate x = x) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hact'_iff, cmate']
                  constructor
                  · rintro ⟨⟨ha, rfl | hxnot⟩, hfix⟩
                    · simp at hfix; exact ⟨ha, hfix⟩
                    · rw [if_neg (fun h => hxnot h.1)] at hfix; exact ⟨ha, hfix⟩
                  · rintro ⟨ha, hfix⟩
                    by_cases hx : x ∈ cyc
                    · by_cases hxb : x = b
                      · subst hxb; simp [ha, hfix]
                      · exfalso
                        have hS := hinv.exp_inS x ha hfix
                        have hd0 := (hinv.root_spec x hS hfix).1
                        have hle : st.depth b ≤ st.depth x := (hcyc_all x hx).2.1
                        have hdb0 : st.depth b = 0 := by omega
                        have hbfix : st.cmate b = b := by
                          by_contra hnb; have := (hinv.S_forest b hbS hnb).2.1; omega
                        have hrt_x := (hinv.root_spec x hS hfix).2.2
                        have hrt_b := (hinv.root_spec b hbS hbfix).2.2
                        have hrt_eq := (hcyc_all x hx).2.2
                        rw [hrt_x, hrt_b] at hrt_eq; exact hxb hrt_eq
                    · rw [if_neg (fun h => hx h.1)]; exact ⟨⟨ha, Or.inr hx⟩, hfix⟩
                rw [hset, hinv.exp_eq]
              lift_ok := fun cm hcm_v hcm_inact hcm_card => by
                have hcm_out : ∀ x, x ∈ B.cyc → x ≠ b → cm x = x := by
                  intro x hx hxb
                  apply hcm_inact x
                  rw [hBcyc'] at hx
                  dsimp only [act']
                  rw [beq_false_of_ne hxb]
                  simp [hx]
                have hcm_v' : ValidMatching (contractAdj st.act st.cadj B.cyc b) cm := by
                  dsimp only [cadj'] at hcm_v; rwa [hBcyc]
                have hl := liftOneBlossom_spec hinv.cadj_si.1 B cm b hb0 hcm_v' hcm_out
                have hl_inact : ∀ x, st.act x = false → liftOneBlossom st.cadj cyc b cm x = x := by
                  intro x hfx
                  have hxnot : x ∉ cyc := fun hm => by have := hcyc_act x hm; rw [hfx] at this; cases this
                  have hnot_act' : act' x = false := by simp [act', hfx]
                  have hcm_x : cm x = x := hcm_inact x hnot_act'
                  have hne_p : x ≠ cm b := by
                    intro heq
                    by_cases hpb : cm b = b
                    · rw [hpb] at heq; exact hxnot (heq ▸ hb_mem)
                    · have hce := hcm_v.edge b hpb
                      have hax := (hcadj'_act b (cm b) hce).2
                      rw [← heq, hnot_act'] at hax; cases hax
                  unfold liftOneBlossom
                  rw [if_neg hxnot, if_neg (fun h => hne_p h.2), hcm_x]
                have hl_card : matchedCard (liftOneBlossom st.cadj cyc b cm) = matchedCard st.cmate + 2 := by
                  have h2 : matchedCard (liftOneBlossom st.cadj cyc b cm) = matchedCard cm + (cyc.length - 1) := by
                    simpa only [hBcyc] using hl.2
                  dsimp only at hcm_card
                  omega
                exact hinv.lift_ok (liftOneBlossom st.cadj cyc b cm) (by simpa [hBcyc] using hl.1)
                  hl_inact hl_card }
        -- The active set and the sum `|S| + |T|` both decrease by
        -- `cyc.length - 1`, which is at least two.
        have hpot : blossomPot
            { st with act := act', cadj := cadj', cmate := cmate', inS := inS', inT := inT',
                      parent := parent', owner := owner', blossoms := ⟨b, cyc, st.cadj⟩ :: st.blossoms } <
            blossomPot st := by
          unfold blossomPot; dsimp only
          have hact_sub : (Finset.univ.filter fun x => act' x = true) =
              (Finset.univ.filter fun x => st.act x = true) \ (cyc.toFinset.erase b) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_erase, List.mem_toFinset, hact'_iff]
            tauto
          have her_sub : cyc.toFinset.erase b ⊆ Finset.univ.filter fun x => st.act x = true := by
            intro x hx; simp only [Finset.mem_erase, List.mem_toFinset] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hcyc_act x hx.2
          have hact_card : (Finset.univ.filter fun x => act' x = true).card + (cyc.length - 1) =
              (Finset.univ.filter fun x => st.act x = true).card := by
            rw [hact_sub, Finset.card_sdiff_of_subset her_sub, Finset.card_erase_of_mem (List.mem_toFinset.mpr hb_mem),
                List.toFinset_card_of_nodup hcyc_nd]
            have hle : cyc.length - 1 ≤ (Finset.univ.filter fun x => st.act x = true).card := by
              have := Finset.card_le_card her_sub
              rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hb_mem), List.toFinset_card_of_nodup hcyc_nd] at this
              exact this
            omega
          have hST_drop : ((Finset.univ.filter fun x => st.inS x = true).card +
                           (Finset.univ.filter fun x => st.inT x = true).card) -
                          ((Finset.univ.filter fun x => inS' x = true).card +
                           (Finset.univ.filter fun x => inT' x = true).card) ≤ cyc.length - 1 := by
            have hS_sub : (Finset.univ.filter fun x => st.inS x = true) ⊆
                (Finset.univ.filter fun x => inS' x = true) ∪ (cyc.toFinset.erase b) := by
              intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, List.mem_toFinset, inS']
              by_cases hxc : x ∈ cyc
              · by_cases hxb : x = b
                · subst hxb; left; simp [hxc]
                · right; exact ⟨hxb, hxc⟩
              · left; rw [if_neg hxc]; exact hx
            have hT_sub : (Finset.univ.filter fun x => st.inT x = true) ⊆
                (Finset.univ.filter fun x => inT' x = true) ∪ (cyc.toFinset.erase b) := by
              intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, List.mem_toFinset, inT']
              by_cases hxc : x ∈ cyc
              · right; exact ⟨fun hxb => hinv.ST_disj b ⟨hbS, hxb ▸ hx⟩, hxc⟩
              · left; rw [if_neg hxc]; exact hx
            have hU_sub : (Finset.univ.filter fun x => st.inS x = true) ∪ (Finset.univ.filter fun x => st.inT x = true) ⊆
                ((Finset.univ.filter fun x => inS' x = true) ∪ (Finset.univ.filter fun x => inT' x = true)) ∪ (cyc.toFinset.erase b) := by
              intro x hx
              rcases Finset.mem_union.mp hx with hS | hT
              · rcases Finset.mem_union.mp (hS_sub hS) with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
                · exact Finset.mem_union_right _ h2
              · rcases Finset.mem_union.mp (hT_sub hT) with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
                · exact Finset.mem_union_right _ h2
            have hdisj_old : Disjoint (Finset.univ.filter fun x => st.inS x = true) (Finset.univ.filter fun x => st.inT x = true) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hinv.ST_disj x ⟨h1, h2⟩
            have hdisj_new : Disjoint (Finset.univ.filter fun x => inS' x = true) (Finset.univ.filter fun x => inT' x = true) := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hinv'.ST_disj x ⟨h1, h2⟩
            have hle := (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
            rw [Finset.card_union_of_disjoint hdisj_old, Finset.card_union_of_disjoint hdisj_new,
                Finset.card_erase_of_mem (List.mem_toFinset.mpr hb_mem), List.toFinset_card_of_nodup hcyc_nd] at hle
            omega
          have hST_le := ST_card_le hinv
          have hST'_le := ST_card_le hinv'
          omega
        rw [hrun] at hinv' hpot
        exact ⟨hinv', hpot⟩
    · -- Case 1: `v ∉ S` (and `v ∉ T`), so `v` is matched to `w = st.cmate v` with `w ∉ S ∪ T`!
      have hvS_false : st.inS v = false := by cases h : st.inS v <;> simp_all
      rw [hvS_false]; simp only [Bool.not_false, ↓reduceIte]
      set w := st.cmate v
      have hvw_ne : w ≠ v := fun hfix => by
        have := hinv.exp_inS v hav hfix; rw [hvS_false] at this; cases this
      have hvw_edge : st.cadj v w = true := hinv.cmate_valid.edge v hvw_ne
      have haw : st.act w = true := (hinv.cadj_act v w hvw_edge).2
      have hwS_false : st.inS w = false := by
        cases h : st.inS w
        · rfl
        · have hne' : st.cmate w ≠ w := by rw [hinv.cmate_valid.inv]; exact hvw_ne.symm
          have hT := hinv.S_matched_T w h hne'
          rw [hinv.cmate_valid.inv, hvT] at hT; cases hT
      have hwT_false : st.inT w = false := by
        cases h : st.inT w
        · rfl
        · have hS := (hinv.T_matched_S w h).2
          rw [hinv.cmate_valid.inv, hvS_false] at hS; cases hS
      have hdu_even : st.depth u % 2 = 0 := by
        by_cases huf : st.cmate u = u
        · rw [(hinv.root_spec u huS huf).1]
        · exact (hinv.S_forest u huS huf).1
      let inT' : Fin m → Bool := fun x => if x = v then true else st.inT x
      let inS' : Fin m → Bool := fun x => if x = w then true else st.inS x
      let parent' : Fin m → Fin m := fun x => if x = v then u else if x = w then v else st.parent x
      let root' : Fin m → Fin m := fun x => if x = v || x = w then st.root u else st.root x
      let depth' : Fin m → ℕ := fun x => if x = v then st.depth u + 1 else if x = w then st.depth u + 2 else st.depth x
      have hinv' : BlossomInv adj mate0 (D + 2)
          { st with inT := inT', inS := inS', parent := parent', root := root', depth := depth' } := by
        refine
          { cadj_si := hinv.cadj_si
            cadj_act := hinv.cadj_act
            cmate_valid := hinv.cmate_valid
            cmate_inact := hinv.cmate_inact
            S_act := fun x hS => by
              dsimp only [inS'] at hS; split_ifs at hS with hxw
              · subst hxw; exact haw
              · exact hinv.S_act x hS
            T_act := fun x hT => by
              dsimp only [inT'] at hT; split_ifs at hT with hxv
              · subst hxv; exact hav
              · exact hinv.T_act x hT
            ST_disj := fun x ⟨hS, hT⟩ => by
              dsimp only [inS', inT'] at hS hT
              by_cases hxw : x = w
              · subst hxw; rw [if_neg hvw_ne] at hT; rw [hwT_false] at hT; cases hT
              · by_cases hxv : x = v
                · subst hxv; rw [if_neg hvw_ne.symm] at hS; rw [hvS_false] at hS; cases hS
                · rw [if_neg hxw] at hS; rw [if_neg hxv] at hT; exact hinv.ST_disj x ⟨hS, hT⟩
            exp_inS := fun x ha hf => by
              dsimp only [inS']; split_ifs
              · rfl
              · exact hinv.exp_inS x ha hf
            T_matched_S := fun x hT => by
              dsimp only [inT'] at hT; split_ifs at hT with hxv
              · subst hxv; refine ⟨hvw_ne, ?_⟩; simp [inS', w]
              · obtain ⟨hne, hS⟩ := hinv.T_matched_S x hT
                refine ⟨hne, ?_⟩; dsimp only [inS']; split_ifs
                · rfl
                · exact hS
            S_matched_T := fun x hS hne => by
              dsimp only [inS'] at hS; split_ifs at hS with hxw
              · subst hxw; dsimp only [inT']; rw [show st.cmate w = v from hinv.cmate_valid.inv v, if_pos rfl]
              · have hT := hinv.S_matched_T x hS hne
                dsimp only [inT']; split_ifs
                · rfl
                · exact hT
            depth_le := fun x => by
              have hdu := hinv.depth_le u
              have hdx := hinv.depth_le x
              dsimp only [depth']; split_ifs <;> omega
            root_spec := fun x hS hf => by
              have hxw : x ≠ w := fun heq => by
                subst heq; have := hinv.cmate_valid.inv v; rw [hf] at this; exact hvw_ne this
              have hxv : x ≠ v := fun heq => by subst heq; exact hvw_ne hf
              dsimp only [inS'] at hS; rw [if_neg hxw] at hS
              dsimp only [depth', parent', root']
              simp only [hxv, hxw, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              exact hinv.root_spec x hS hf
            T_forest := fun x hT => by
              dsimp only [inT'] at hT
              by_cases hxv : x = v
              · subst hxv
                have hu_nev : u ≠ x := fun heq => by subst heq; rw [hinv.cadj_si.2] at huv; cases huv
                have hu_new : u ≠ w := fun heq => by subst heq; rw [hwS_false] at huS; cases huS
                dsimp only [depth', parent', root', inS']
                simp only [hu_nev, hu_new, decide_true, decide_false, Bool.true_or, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte]
                exact ⟨by omega, huS, by omega, trivial, huv⟩
              · rw [if_neg hxv] at hT
                have htf := hinv.T_forest x hT
                have hxw : x ≠ w := fun heq => by subst heq; rw [hwT_false] at hT; cases hT
                have hp_nev : st.parent x ≠ v := fun heq => by rw [heq, hvS_false] at htf; exact Bool.false_ne_true htf.2.1
                have hp_new : st.parent x ≠ w := fun heq => by rw [heq, hwS_false] at htf; exact Bool.false_ne_true htf.2.1
                dsimp only [depth', parent', root', inS']
                simp only [hxv, hxw, hp_nev, hp_new, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                exact htf
            S_forest := fun x hS hne => by
              dsimp only [inS'] at hS
              by_cases hxw : x = w
              · subst hxw
                have hmw : st.cmate w = v := hinv.cmate_valid.inv v
                dsimp only [depth', parent', root']
                simp only [hvw_ne, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte, hmw]
                exact ⟨by omega, by omega, trivial, by omega, trivial⟩
              · rw [if_neg hxw] at hS
                have hxv : x ≠ v := fun heq => by subst heq; rw [hvS_false] at hS; cases hS
                have hsf := hinv.S_forest x hS hne
                have hp_nev : st.parent x ≠ v := fun heq => by
                  have hT := hinv.S_matched_T x hS hne
                  rw [← hsf.2.2.1, heq, hvT] at hT; cases hT
                have hp_new : st.parent x ≠ w := fun heq => by
                  have hT := hinv.S_matched_T x hS hne
                  rw [← hsf.2.2.1, heq, hwT_false] at hT; cases hT
                dsimp only [depth', parent', root']
                simp only [hxv, hxw, hp_nev, hp_new, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                exact hsf
            owner_act := hinv.owner_act
            owner_odd := hinv.owner_odd
            owner_notS_sing := fun a hnotS x hx => by
              dsimp only [inS'] at hnotS
              by_cases haw' : a = w
              · rw [if_pos haw'] at hnotS; cases hnotS
              · rw [if_neg haw'] at hnotS
                exact hinv.owner_notS_sing a hnotS x hx
            owner_edge := hinv.owner_edge
            exp_eq := hinv.exp_eq
            lift_ok := hinv.lift_ok }
      have hpot : blossomPot { st with inT := inT', inS := inS', parent := parent', root := root', depth := depth' } <
          blossomPot st := by
        unfold blossomPot; dsimp only
        have hS_ins : (Finset.univ.filter fun x => inS' x = true) =
            insert w (Finset.univ.filter fun x => st.inS x = true) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, inS']
          by_cases hxw : x = w <;> simp [hxw]
        have hT_ins : (Finset.univ.filter fun x => inT' x = true) =
            insert v (Finset.univ.filter fun x => st.inT x = true) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, inT']
          by_cases hxv : x = v <;> simp [hxv]
        have hw_not : w ∉ Finset.univ.filter fun x => st.inS x = true := by simp [hwS_false]
        have hv_not : v ∉ Finset.univ.filter fun x => st.inT x = true := by simp [hvT]
        rw [hS_ins, hT_ins, Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hv_not]
        have hST_le := ST_card_le hinv'
        rw [hS_ins, hT_ins, Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hv_not] at hST_le
        omega
      rw [hrun] at hinv' hpot
      exact ⟨hinv', hpot⟩

/-! ## 4. Termination, Optimality on `.stuck`, and Main Theorems -/

private theorem stuck_implies_max {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st)
    (hno_edge : ∀ u v : Fin m, st.act u = true → st.inS u = true → st.act v = true →
      st.inT v = false → st.cadj u v = false)
    (mate : Fin m → Fin m) (hm : ValidMatching adj mate) :
    matchedCard mate ≤ matchedCard mate0 := by
  let S : Finset (Fin m) := Finset.univ.filter fun x => st.inS x = true
  let T : Finset (Fin m) := Finset.univ.filter fun x => st.inT x = true
  let fib : Fin m → Finset (Fin m) := fun s => Finset.univ.filter fun v => st.owner v = s
  let F : Finset (Finset (Fin m)) := S.image fib
  have hfib_nonempty : ∀ s ∈ S, (fib s).Nonempty := by
    intro s hs
    have hact : st.act s = true := hinv.S_act s (by simpa [S] using hs)
    have hodd := hinv.owner_odd s hact
    exact Finset.card_pos.mp (by dsimp only [fib]; omega)
  have hfib_inj : Set.InjOn fib (S : Set (Fin m)) := by
    intro s1 hs1 s2 hs2 heq
    obtain ⟨v, hv⟩ := hfib_nonempty s1 hs1
    have hv1 : st.owner v = s1 := by simpa [fib] using hv
    have hv2 : st.owner v = s2 := by have : v ∈ fib s2 := heq ▸ hv; simpa [fib] using this
    exact hv1.symm.trans hv2
  have hF_card : F.card = S.card := Finset.card_image_of_injOn hfib_inj
  have hdisj : (F : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro C1 hC1 C2 hC2 hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC1) with ⟨s1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC2) with ⟨s2, _, rfl⟩
    have hsne : s1 ≠ s2 := fun h => hne (by subst h; rfl)
    change Disjoint (fib s1) (fib s2); rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hsne (hv1.symm.trans hv2)
  have hsub : ∀ C ∈ F, Disjoint C T := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨s, hs, rfl⟩
    rw [Finset.disjoint_left]
    intro v hv hT
    simp only [fib, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hv hs hT
    have hnotS : st.inS v = false := by
      cases h : st.inS v
      · rfl
      · exact absurd ⟨h, hT⟩ (hinv.ST_disj v)
    have hveq : v = s := by
      -- For an active vertex in `T`, `owner_odd` supplies a vertex owned by `v`;
      -- `owner_notS_sing` identifies that vertex with `v`.
      have hactv : st.act v = true := hinv.T_act v hT
      have hoddv := hinv.owner_odd v hactv
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun x => st.owner x = v).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxv : x = v := hinv.owner_notS_sing v hnotS x hx
      rw [hxv] at hx
      exact hx.symm.trans hv
    exact hinv.ST_disj v ⟨hveq ▸ hs, hT⟩
  have hodd : ∀ C ∈ F, C.card % 2 = 1 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨s, hs, rfl⟩
    exact hinv.owner_odd s (hinv.S_act s (by simpa [S] using hs))
  have hsep : ∀ C ∈ F, ∀ x ∈ C, ∀ y, adj x y = true → y ∈ C ∨ y ∈ T := by
    intro C hC x hx y hxy
    rcases Finset.mem_image.mp hC with ⟨s, hs, rfl⟩
    simp only [fib, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hs ⊢
    by_cases hy : st.owner y = s
    · exact Or.inl hy
    · right
      have he := hinv.owner_edge x y hxy (by rw [hx]; exact Ne.symm hy)
      rw [hx] at he
      have hTy : st.inT (st.owner y) = true := by
        cases h : st.inT (st.owner y)
        · have hno := hno_edge s (st.owner y) (hinv.S_act s hs) hs (hinv.owner_act y) h
          rw [hno] at he; cases he
        · exact rfl
      have hnotS : st.inS (st.owner y) = false := by
        cases h : st.inS (st.owner y)
        · rfl
        · exact absurd ⟨h, hTy⟩ (hinv.ST_disj _)
      have hy_eq : y = st.owner y := hinv.owner_notS_sing (st.owner y) hnotS y rfl
      rw [hy_eq]; exact hTy
  have htb := tutte_berge_upper adj T F hdisj hsub hodd hsep mate hm
  have hST := S_card_eq_T_add_exp hinv
  have hm1 := matchedCard_add_exposedCard mate
  have hm0 := matchedCard_add_exposedCard mate0
  dsimp only [S, T] at hF_card htb
  omega

/-- Running `k` steps of `blossomStep` preserves `BlossomInv` with depth bound `2 * k`,
and if still `.running`, decreases `blossomPot` by at least `k`. -/
private theorem blossomStep_iter {m : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    (hsi : SymmIrrefl adj) (hm : ValidMatching adj mate0) :
    ∀ k ≤ 3 * m + 1,
      let st := blossomStep^[k] (initBlossomState adj mate0)
      BlossomInv adj mate0 (2 * k) st ∧
      match st.status with
      | .running => blossomPot st + k ≤ 3 * m
      | .augment u v =>
        st.inS u = true ∧ st.inS v = true ∧ st.cadj u v = true ∧ st.root u ≠ st.root v
      | .stuck =>
        ∀ u v : Fin m, st.act u = true → st.inS u = true → st.act v = true →
          st.inT v = false → st.cadj u v = false := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨initBlossomState_inv hsi hm, by change blossomPot (initBlossomState adj mate0) + 0 ≤ 3 * m; rw [add_zero]; exact blossomPot_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨hinv_k, hst_k⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := blossomStep^[k] (initBlossomState adj mate0)
    cases hstat : st.status with
    | running =>
      rw [hstat] at hst_k
      obtain ⟨hinv', hnext⟩ := blossomStep_preserves hinv_k (by omega) hstat
      refine ⟨hinv', ?_⟩
      cases hstat' : (blossomStep st).status with
      | running =>
        rw [hstat'] at hnext; omega
      | augment u v =>
        rw [hstat'] at hnext; exact hnext
      | stuck =>
        rw [hstat'] at hnext; exact hnext
    | augment u v =>
      rw [hstat] at hst_k
      have hfix : blossomStep st = st := by unfold blossomStep; rw [hstat]
      change BlossomInv adj mate0 (2 * (k + 1)) (blossomStep st) ∧ _
      rw [hfix, hstat]
      exact ⟨{ hinv_k with depth_le := fun x => (hinv_k.depth_le x).trans (by omega) }, hst_k⟩
    | stuck =>
      rw [hstat] at hst_k
      have hfix : blossomStep st = st := by unfold blossomStep; rw [hstat]
      change BlossomInv adj mate0 (2 * (k + 1)) (blossomStep st) ∧ _
      rw [hfix, hstat]
      exact ⟨{ hinv_k with depth_le := fun x => (hinv_k.depth_le x).trans (by omega) }, hst_k⟩

/-- Main specification of one augmentation phase `edmondsAugment`. -/
theorem edmondsAugment_spec {m : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    (hsi : SymmIrrefl adj) (hm : ValidMatching adj mate0) :
    match edmondsAugment adj mate0 with
    | some mate' => ValidMatching adj mate' ∧ matchedCard mate' = matchedCard mate0 + 2
    | none => ∀ mate : Fin m → Fin m, ValidMatching adj mate → matchedCard mate ≤ matchedCard mate0 := by
  obtain ⟨hinv, hstat⟩ := blossomStep_iter hsi hm (3 * m + 1) le_rfl
  set st := blossomStep^[3 * m + 1] (initBlossomState adj mate0)
  unfold edmondsAugment
  dsimp only
  cases hs : st.status with
  | running =>
    rw [hs] at hstat; omega
  | augment u v =>
    rw [hs] at hstat
    rcases hstat with ⟨huS, hvS, huv, hdiff⟩
    -- The final augmenting state inherits the depth bound `6 * m` from the
    -- state at iteration `3 * m`.
    have hD6 : ∀ x, st.depth x ≤ 6 * m := by
      have hstep3m := blossomStep_iter hsi hm (3 * m) (by omega)
      rcases hstep3m with ⟨hinv3m, hstat3m⟩
      set st3m := blossomStep^[3 * m] (initBlossomState adj mate0)
      have hst_eq : st = blossomStep st3m := by
        dsimp only [st, st3m]; rw [Function.iterate_succ_apply']
      intro x
      cases hs3m : st3m.status with
      | running =>
        rw [hst_eq] at hs ⊢
        unfold blossomStep at hs ⊢; rw [hs3m] at hs ⊢; dsimp only at hs ⊢
        cases hfe : findActiveEdge st3m with
        | none => rw [hfe] at hs; cases hs
        | some uv' =>
          rw [hfe] at hs; dsimp only at hs ⊢
          by_cases h1 : (!st3m.inS uv'.2) = true
          · rw [if_pos h1] at hs; cases hs
          · rw [if_neg h1] at hs ⊢
            by_cases h2 : st3m.root uv'.1 ≠ st3m.root uv'.2
            · rw [if_pos h2]; dsimp only; have := hinv3m.depth_le x; omega
            · rw [if_neg h2] at hs; cases hs
      | augment u' v' =>
        have hfix : st = st3m := by rw [hst_eq]; unfold blossomStep; rw [hs3m]
        rw [hfix]; have := hinv3m.depth_le x; omega
      | stuck =>
        have hfix : st = st3m := by rw [hst_eq]; unfold blossomStep; rw [hs3m]
        rw [hfix]; have := hinv3m.depth_le x; omega
    have hinv6 : BlossomInv adj mate0 (6 * m) st := { hinv with depth_le := hD6 }
    obtain ⟨hcm_v, hcm_inact, hcm_card⟩ := augmentAlongPaths_spec hinv6 le_rfl u v huS hvS huv hdiff
    exact hinv.lift_ok _ hcm_v hcm_inact hcm_card
  | stuck =>
    rw [hs] at hstat
    exact stuck_implies_max hinv hstat

/-- `edmondsMaxMatching` returns a valid maximum matching on `(Fin m, adj)`. -/
theorem edmondsMaxMatching_spec {m : ℕ} {adj : Fin m → Fin m → Bool} (hsi : SymmIrrefl adj) :
    ValidMatching adj (edmondsMaxMatching adj) ∧
    ∀ mate : Fin m → Fin m, ValidMatching adj mate →
      matchedCard mate ≤ matchedCard (edmondsMaxMatching adj) := by
  let step : (Fin m → Fin m) → (Fin m → Fin m) := fun mate =>
    match edmondsAugment adj mate with | some mate' => mate' | none => mate
  have hiter : ∀ k : ℕ,
      ValidMatching adj (step^[k] id) ∧
      ((∀ mate, ValidMatching adj mate → matchedCard mate ≤ matchedCard (step^[k] id)) ∨
       2 * k ≤ matchedCard (step^[k] id)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨fun _ => rfl, fun _ h => absurd rfl h⟩, Or.inr (Nat.zero_le _)⟩
    | succ k ih =>
      rcases ih with ⟨hv, hmax | hcard⟩
      · rw [Function.iterate_succ_apply']
        have haug := edmondsAugment_spec hsi hv
        dsimp only [step]
        cases ha : edmondsAugment adj (step^[k] id) with
        | none => exact ⟨hv, Or.inl hmax⟩
        | some mate' =>
          rw [ha] at haug
          exact ⟨haug.1, Or.inl fun mate hm => (hmax mate hm).trans (by dsimp only; have := haug.2; omega)⟩
      · rw [Function.iterate_succ_apply']
        have haug := edmondsAugment_spec hsi hv
        dsimp only [step]
        cases ha : edmondsAugment adj (step^[k] id) with
        | none =>
          rw [ha] at haug
          exact ⟨hv, Or.inl haug⟩
        | some mate' =>
          rw [ha] at haug
          exact ⟨haug.1, Or.inr (by dsimp only; have := haug.2; omega)⟩
  obtain ⟨hv, hmax | hcard⟩ := hiter m
  · exact ⟨hv, hmax⟩
  · refine ⟨hv, fun mate _ => ?_⟩
    have hle : matchedCard mate ≤ m := by
      unfold matchedCard
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun x => mate x ≠ x)
    change matchedCard mate ≤ matchedCard (step^[m] id)
    omega

/-- Exact soundness and completeness of deterministic Edmonds' Blossom Algorithm. -/
theorem edmondsHasPerfectMatching_iff {m : ℕ} {adj : Fin m → Fin m → Bool} (hsi : SymmIrrefl adj) :
    edmondsHasPerfectMatching adj = true ↔
      ∃ mate : Fin m → Fin m, ValidMatching adj mate ∧ ∀ x, mate x ≠ x := by
  obtain ⟨hv, hmax⟩ := edmondsMaxMatching_spec hsi
  unfold edmondsHasPerfectMatching
  simp only [List.all_eq_true, List.mem_finRange, bne_iff_ne, ne_eq, forall_const]
  constructor
  · intro hall
    exact ⟨edmondsMaxMatching adj, hv, hall⟩
  · rintro ⟨mate, hm, hall⟩
    have hm_card : matchedCard mate = m := by
      have h := matchedCard_add_exposedCard mate
      have h0 : exposedCard mate = 0 := (perfect_iff_exposedCard_zero mate).mp hall
      omega
    have hge := hmax mate hm
    have hle : matchedCard (edmondsMaxMatching adj) ≤ m := by
      have := matchedCard_add_exposedCard (edmondsMaxMatching adj); omega
    have h0 : exposedCard (edmondsMaxMatching adj) = 0 := by
      have := matchedCard_add_exposedCard (edmondsMaxMatching adj); omega
    exact (perfect_iff_exposedCard_zero _).mpr h0

/-! ## 5. Bridge to `MMN.MatchingOracleFamily` -/

/-- Deterministic Edmonds' Blossom Oracle Family for `MMN.constructOriginal` / `constructTranslated`. -/
def edmondsOracle (k n : ℕ) : MatchingOracle k n := fun G active =>
  let actList := (List.finRange (k + n)).filter fun x => decide (finSumFinEquiv.symm x ∈ active)
  let adjSub : Fin actList.length → Fin actList.length → Bool := fun i j =>
    if i == j then false
    else G.adjacent (finSumFinEquiv.symm actList[i.val]) (finSumFinEquiv.symm actList[j.val])
  edmondsHasPerfectMatching adjSub

def edmondsOracleFamily (k : ℕ) : MatchingOracleFamily k := fun n => edmondsOracle k n

theorem edmondsOracleFamily_correct (k : ℕ) :
    MatchingOracleFamilyCorrect (edmondsOracleFamily k) := by
  intro n G active
  unfold edmondsOracleFamily edmondsOracle
  set actList := (List.finRange (k + n)).filter fun x => decide (finSumFinEquiv.symm x ∈ active)
  let adjSub : Fin actList.length → Fin actList.length → Bool := fun i j =>
    if i == j then false
    else G.adjacent (finSumFinEquiv.symm actList[i.val]) (finSumFinEquiv.symm actList[j.val])
  have hsi : SymmIrrefl adjSub := by
    constructor
    · intro i j
      dsimp only [adjSub]
      by_cases hij : i = j
      · subst hij; simp
      · rw [beq_false_of_ne hij, beq_false_of_ne (Ne.symm hij)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.eq_iff_iff.mpr (by rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, SimpleGraph.adj_comm])
    · intro i; simp [adjSub]
  rw [edmondsHasPerfectMatching_iff hsi]
  have hnd : actList.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  have hmem_act : ∀ x : Fin (k + n), x ∈ actList ↔ finSumFinEquiv.symm x ∈ active := by
    intro x; simp [actList]
  constructor
  · rintro ⟨mate, hvm, hall⟩
    -- Lift `mate` on `Fin actList.length` to a `MatchingOn G.toGraph active`
    let f : Vertex k n → Vertex k n := fun v =>
      match actList.idxOf? (finSumFinEquiv v) with
      | some i =>
        if hi : i < actList.length then
          finSumFinEquiv.symm (actList[(mate ⟨i, hi⟩).val])
        else v
      | none => v
    refine ⟨f, ?_, ?_⟩
    · intro v
      cases hidx : actList.idxOf? (finSumFinEquiv v) with
      | none => simp [f, hidx]
      | some i =>
        have ⟨hi, hget, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        have hfv : f v = finSumFinEquiv.symm (actList[(mate ⟨i, hi⟩).val]) := by
          simp [f, hidx, hi]
        rw [hfv]
        have hidx2 : actList.idxOf? (finSumFinEquiv (finSumFinEquiv.symm (actList[(mate ⟨i, hi⟩).val]))) =
            some (mate ⟨i, hi⟩).val := by
          rw [Equiv.apply_symm_apply, List.idxOf?_eq_some_iff]
          refine ⟨(mate ⟨i, hi⟩).isLt, rfl, fun j hj heq => ?_⟩
          have := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨j, hj.trans (mate ⟨i, hi⟩).isLt⟩) (a₂ := mate ⟨i, hi⟩) heq
          have hval := congrArg Fin.val this; dsimp only at hval; omega
        dsimp only [f]; rw [hidx2]; dsimp only; rw [dif_pos (mate ⟨i, hi⟩).isLt]
        have hm2 : mate ⟨(mate ⟨i, hi⟩).val, (mate ⟨i, hi⟩).isLt⟩ = ⟨i, hi⟩ := by rw [Fin.eta, hvm.inv]
        exact (congrArg (fun k : Fin actList.length => finSumFinEquiv.symm actList[k.val]) hm2).trans (by rw [hget, Equiv.symm_apply_apply])
    · intro v hv
      have hmem : finSumFinEquiv v ∈ actList := (hmem_act _).mpr (by simpa using hv)
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
      have hidx : actList.idxOf? (finSumFinEquiv v) = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hi, hget, fun j hj heq => ?_⟩
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨j, hj.trans hi⟩) (a₂ := ⟨i, hi⟩) (heq.trans hget.symm)
        simp at this; omega
      have hfv : f v = finSumFinEquiv.symm (actList[(mate ⟨i, hi⟩).val]) := by
        simp [f, hidx, hi]
      rw [hfv]
      have hne_idx : mate ⟨i, hi⟩ ≠ ⟨i, hi⟩ := hall ⟨i, hi⟩
      have hadj := hvm.edge ⟨i, hi⟩ hne_idx
      dsimp only [adjSub] at hadj
      rw [beq_false_of_ne hne_idx.symm] at hadj
      simp only [Bool.false_eq_true, ↓reduceIte] at hadj
      have hv_eq : finSumFinEquiv.symm actList[i] = v := by rw [hget, Equiv.symm_apply_apply]
      rw [hv_eq] at hadj
      have hne_v : v ≠ finSumFinEquiv.symm actList[(mate ⟨i, hi⟩).val] := by
        intro heq
        have h1 := congrArg finSumFinEquiv heq
        rw [Equiv.apply_symm_apply, ← hget] at h1
        have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := mate ⟨i, hi⟩) h1
        exact hne_idx this.symm
      refine ⟨?_, ?_⟩
      · exact (EdgeListGraph.adjacent_eq_true G v _).mp hadj
      · exact (hmem_act _).mp (List.getElem_mem _)
  · rintro ⟨f, hfinv, hfspec⟩
    -- Project `f` from `active` onto `Fin actList.length`
    let mate : Fin actList.length → Fin actList.length := fun i =>
      let v := finSumFinEquiv.symm actList[i.val]
      let fv := finSumFinEquiv (f v)
      match actList.idxOf? fv with
      | some j => if hj : j < actList.length then ⟨j, hj⟩ else i
      | none => i
    have hmate_get : ∀ i : Fin actList.length,
        actList[(mate i).val] = finSumFinEquiv (f (finSumFinEquiv.symm actList[i.val])) := by
      intro i
      have hv_act : finSumFinEquiv.symm actList[i.val] ∈ active := (hmem_act _).mp (List.getElem_mem _)
      have hfv_act : f (finSumFinEquiv.symm actList[i.val]) ∈ active := (hfspec _ hv_act).2
      have hfv_mem : finSumFinEquiv (f (finSumFinEquiv.symm actList[i.val])) ∈ actList := by
        rw [hmem_act, Equiv.symm_apply_apply]; exact hfv_act
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hfv_mem
      have hidx : actList.idxOf? (finSumFinEquiv (f (finSumFinEquiv.symm actList[i.val]))) = some j := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hj, hget, fun l hl heq => ?_⟩
        have := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨l, hl.trans hj⟩) (a₂ := ⟨j, hj⟩) (heq.trans hget.symm)
        simp at this; omega
      have hmeq : mate i = ⟨j, hj⟩ := by dsimp only [mate]; rw [hidx]; dsimp only; rw [dif_pos hj]
      exact (congrArg (fun k : Fin actList.length => actList[k.val]) hmeq).trans hget
    refine ⟨mate, ⟨?_, ?_⟩, ?_⟩
    · intro i
      apply (List.nodup_iff_injective_getElem.mp hnd)
      change actList[(mate (mate i)).val] = actList[i.val]
      rw [hmate_get (mate i), hmate_get i, Equiv.symm_apply_apply, hfinv, Equiv.apply_symm_apply]
    · intro i hne
      dsimp only [adjSub]
      rw [beq_false_of_ne hne.symm]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmate_get i, Equiv.symm_apply_apply]
      have hv_act : finSumFinEquiv.symm actList[i.val] ∈ active := (hmem_act _).mp (List.getElem_mem _)
      have hadj := (hfspec _ hv_act).1
      exact (EdgeListGraph.adjacent_eq_true G _ _).mpr hadj
    · intro i heq
      have h1 : actList[i.val] = finSumFinEquiv (f (finSumFinEquiv.symm actList[i.val])) := by
        exact (congrArg (fun k : Fin actList.length => actList[k.val]) heq).symm.trans (hmate_get i)
      have hv_act : finSumFinEquiv.symm actList[i.val] ∈ active := (hmem_act _).mp (List.getElem_mem _)
      have hadj := (hfspec _ hv_act).1
      have hfix : f (finSumFinEquiv.symm actList[i.val]) = finSumFinEquiv.symm actList[i.val] := by
        have := congrArg finSumFinEquiv.symm h1
        simpa using this.symm
      exact hadj.ne hfix.symm

end Edmonds
end MMN
