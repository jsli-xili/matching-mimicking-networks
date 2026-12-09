/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterministicSearchCorrectness
import MMN.PairWitnessSearch
import MMN.SafePairDeletion

/-! # Correctness of local reductions 
-/

namespace MMN.RandomizedQuartic
namespace DeterministicReductionCorrectness

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases DetConstructMachine
open DeterministicPhaseCorrectness DeterministicSearchCorrectness MMN.Edmonds

/-! ## 1. Internal perfect matching & `e : Fin p × Bool ≃ Fin n` -/

theorem edmondsMaxMatching_perfect_of_feasible_empty {k n : ℕ} (G : EdgeListGraph k n)
    (hnorm : Feasible G.toGraph ∅) :
    let adjInt : Fin n → Fin n → Bool := fun i j => G.adjacent (.inr i) (.inr j)
    let mate := Edmonds.edmondsMaxMatching adjInt
    (∀ i : Fin n, mate (mate i) = i) ∧
    (∀ i : Fin n, mate i ≠ i) ∧
    (∀ i : Fin n, G.toGraph.Adj (.inr i) (.inr (mate i))) := by
  intro adjInt mate
  have hsym : ∀ i j : Fin n, adjInt i j = adjInt j i := by
    intro i j; apply Bool.eq_iff_iff.mpr
    rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hirr : ∀ i : Fin n, adjInt i i = false := by
    intro i
    cases h : adjInt i i
    · rfl
    · exfalso; exact G.toGraph.loopless.irrefl _ ((EdgeListGraph.adjacent_eq_true G _ _).mp h)
  -- `hnorm` yields a perfect matching on `retained ∅ = {Sum.inr i | i : Fin n}`
  have hm_exist : ∃ mf : Fin n → Fin n,
      Edmonds.ValidMatching adjInt mf ∧ Edmonds.matchedCard mf = n := by
    obtain ⟨M, hM⟩ := hnorm
    have hex : ∀ i : Fin n, ∃ j : Fin n, G.toGraph.Adj (.inr i) (.inr j) ∧
        M.Adj ⟨.inr i, trivial⟩ ⟨.inr j, trivial⟩ := by
      intro i
      obtain ⟨w, hw, _⟩ := hM.1 (hM.2 ⟨.inr i, trivial⟩)
      rcases w with ⟨v, hv⟩
      cases v with
      | inl t => simp [retained] at hv
      | inr j => exact ⟨j, M.adj_sub hw, hw⟩
    classical
    let mf : Fin n → Fin n := fun i => Classical.choose (hex i)
    have hmf : ∀ i, G.toGraph.Adj (.inr i) (.inr (mf i)) ∧
        M.Adj ⟨.inr i, trivial⟩ ⟨.inr (mf i), trivial⟩ :=
      fun i => Classical.choose_spec (hex i)
    have hinv : ∀ i, mf (mf i) = i := by
      intro i
      have h1 : M.Adj ⟨.inr (mf i), trivial⟩ ⟨.inr (mf (mf i)), trivial⟩ := (hmf (mf i)).2
      have h2 : M.Adj ⟨.inr (mf i), trivial⟩ ⟨.inr i, trivial⟩ := (hmf i).2.symm
      obtain ⟨_, _, huniq⟩ := hM.1 (hM.2 ⟨.inr (mf i), trivial⟩)
      have heq1 := huniq ⟨.inr (mf (mf i)), trivial⟩ h1
      have heq2 := huniq ⟨.inr i, trivial⟩ h2
      have heq : (⟨.inr (mf (mf i)), trivial⟩ : retained (n := n) ∅) = ⟨.inr i, trivial⟩ := heq1.trans heq2.symm
      exact Sum.inr.inj (congrArg Subtype.val heq)
    have hedge : ∀ i, mf i ≠ i → adjInt i (mf i) = true := by
      intro i _; exact (EdgeListGraph.adjacent_eq_true G _ _).mpr (hmf i).1
    refine ⟨mf, ⟨hinv, hedge⟩, ?_⟩
    unfold Edmonds.matchedCard
    have hall : Finset.univ.filter (fun i : Fin n => mf i ≠ i) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h; have ha := (hmf i).1; rw [h] at ha; exact G.toGraph.loopless.irrefl _ ha
    rw [hall, Finset.card_univ, Fintype.card_fin]
  obtain ⟨mf0, hval0, hM0⟩ := hm_exist
  obtain ⟨hval, hmax⟩ := Edmonds.edmondsMaxMatching_spec (adj := adjInt) ⟨hsym, hirr⟩
  have hcnt_le : Edmonds.matchedCard mate ≤ n := by
    unfold Edmonds.matchedCard
    calc (Finset.univ.filter fun x : Fin n => mate x ≠ x).card
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hcnt_ge : n ≤ Edmonds.matchedCard mate := le_of_eq_of_le hM0.symm (hmax mf0 hval0)
  have hcnt_eq : Edmonds.matchedCard mate = n := le_antisymm hcnt_le hcnt_ge
  have hne : ∀ i : Fin n, mate i ≠ i := by
    have hall : (Finset.univ.filter fun x : Fin n => mate x ≠ x) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin]; exact hcnt_eq.ge
    intro i
    have hi : i ∈ (Finset.univ.filter fun x : Fin n => mate x ≠ x) := by rw [hall]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  refine ⟨hval.inv, hne, fun i => (EdgeListGraph.adjacent_eq_true G _ _).mp (hval.edge i (hne i))⟩

/-- Given a fixed-point-free involution `mate : Fin n → Fin n`, the filtered list of
representatives `i < mate i` induces an explicit pairing equivalence `Fin p × Bool ≃ Fin n`. -/
noncomputable def pairingEquivOfInvolution {n : ℕ} (mate : Fin n → Fin n)
    (hinv : ∀ i, mate (mate i) = i) (hne : ∀ i, mate i ≠ i) :
    let reps := (List.finRange n).filter (fun i => decide (i.val < (mate i).val))
    { e : Fin reps.length × Bool ≃ Fin n //
      (∀ f : Fin reps.length, e (f, false) = reps[f.val]'f.isLt) ∧
      (∀ f : Fin reps.length, e (f, true) = mate (reps[f.val]'f.isLt)) } := by
  intro reps
  have hnodup : reps.Nodup := (List.nodup_finRange n).filter _
  have hmem_reps : ∀ i : Fin n, i ∈ reps ↔ i.val < (mate i).val := by
    intro i; simp [reps, List.mem_filter, List.mem_finRange]
  -- Forward map
  let toFun : Fin reps.length × Bool → Fin n := fun ⟨f, b⟩ =>
    if b then mate (reps[f.val]'f.isLt) else reps[f.val]'f.isLt
  have hlt_rep : ∀ f : Fin reps.length, (reps[f.val]'f.isLt).val < (mate (reps[f.val]'f.isLt)).val := by
    intro f; exact (hmem_reps _).mp (List.getElem_mem f.isLt)
  have hinj : Function.Injective toFun := by
    rintro ⟨f1, b1⟩ ⟨f2, b2⟩ h
    cases b1 <;> cases b2 <;> simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h
    · have hf : f1.val = f2.val := (List.Nodup.getElem_inj_iff hnodup).mp h
      exact Prod.ext (Fin.ext hf) rfl
    · exfalso
      have h1 := hlt_rep f1
      have h2 := hlt_rep f2
      rw [h, hinv] at h1; omega
    · exfalso
      have h1 := hlt_rep f1
      have h2 := hlt_rep f2
      rw [← h, hinv] at h2; omega
    · have hm : reps[f1.val]'f1.isLt = reps[f2.val]'f2.isLt := by
        have := congrArg mate h; simpa only [hinv] using this
      have hf : f1.val = f2.val := (List.Nodup.getElem_inj_iff hnodup).mp hm
      exact Prod.ext (Fin.ext hf) rfl
  have hsurj : Function.Surjective toFun := by
    intro x
    by_cases hlt : x.val < (mate x).val
    · have hx : x ∈ reps := (hmem_reps x).mpr hlt
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx
      exact ⟨(⟨idx, hidx⟩, false), by simp [toFun, hget]⟩
    · have hgt : (mate x).val < x.val := by
        have hne' : x.val ≠ (mate x).val := fun h => hne x (Fin.ext h).symm
        omega
      have hmx : mate x ∈ reps := (hmem_reps (mate x)).mpr (by rw [hinv]; exact hgt)
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmx
      exact ⟨(⟨idx, hidx⟩, true), by simp [toFun, hget, hinv]⟩
  exact ⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩, fun f => rfl, fun f => rfl⟩

/-! ## 2. Helper: `readPaddedIdx` on filtered lists with transformed entries -/

private theorem readPaddedIdx_filterConcat_map {n : ℕ} (p : Fin n → Bool) (v : ℕ)
    (f : Fin n → ℕ) (hf : ∀ i : Fin n, p i = true → f i ≤ v) (idx : ℕ)
    (hidx : idx < ((List.finRange n).filter p).length) :
    readPaddedIdx (encNat v)
      (concatRows (fun i_u =>
        iteBits (nthBit (encMask n p) i_u)
          (padFalse (encNat v) (if h : i_u.length < n then encNat (f ⟨i_u.length, h⟩) else []))
          []) (encNat n))
      (encNat idx) =
    encNat (f (((List.finRange n).filter p)[idx]'hidx)) := by
  have hcat : concatRows (fun i_u =>
      iteBits (nthBit (encMask n p) i_u)
        (padFalse (encNat v) (if h : i_u.length < n then encNat (f ⟨i_u.length, h⟩) else []))
        []) (encNat n) =
      ((List.finRange n).filter p).flatMap (fun i => padFalse (encNat v) (encNat (f i))) := by
    rw [BitPolyEdmondsCorrect.concatRows_eq_flatMap]
    have hfm : ∀ (l : List (Fin n)),
        (l.filter p).flatMap (fun i => padFalse (encNat v) (encNat (f i))) =
        l.flatMap (fun i => if p i then padFalse (encNat v) (encNat (f i)) else []) := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => cases hp : p a <;> simp [hp, ih]
    rw [hfm]
    have hrange : (List.finRange n).flatMap (fun i => if p i then padFalse (encNat v) (encNat (f i)) else []) =
        (List.range n).flatMap (fun i => if hi : i < n then
          if p ⟨i, hi⟩ then padFalse (encNat v) (encNat (f ⟨i, hi⟩)) else [] else []) := by
      have hgen : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < n),
          (l.pmap (fun i hi => (⟨i, hi⟩ : Fin n)) hl).flatMap (fun i => if p i then padFalse (encNat v) (encNat (f i)) else []) =
          l.flatMap (fun i => if hi : i < n then if p ⟨i, hi⟩ then padFalse (encNat v) (encNat (f ⟨i, hi⟩)) else [] else []) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as ih =>
          have ha : a < n := hl a (by simp)
          simp only [List.pmap, List.flatMap_cons, dif_pos ha]
          rw [ih (fun x hx => hl x (by simp [hx]))]
      rw [List.finRange_eq_pmap_range, hgen]
    rw [hrange]
    apply List.flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [dif_pos hi, nthBit_encMask p ⟨i, hi⟩]
    simp only [DeterministicPhaseCorrectness.encNat_length, hi, ↓reduceDIte]
    cases p ⟨i, hi⟩ <;> rfl
  rw [hcat]
  unfold readPaddedIdx
  rw [sliceAt_flatMap_const v _ ((List.finRange n).filter p)
    (fun i hi => by
      have hpa : p i = true := (List.mem_filter.mp hi).2
      rw [padFalse_length, DeterministicPhaseCorrectness.encNat_length]) idx hidx]
  have hpa : p (((List.finRange n).filter p)[idx]'hidx) = true :=
    (List.mem_filter.mp (List.getElem_mem hidx)).2
  exact countTrue_padFalse_encNat v _ (hf _ hpa)

/-! ## 3. `scanAndSearchRepairsBits_spec` -/

theorem scanAndSearchRepairsBits_spec {k n : ℕ} (G : EdgeListGraph k n)
    (hnorm : Feasible G.toGraph ∅)
    (hlarge : internalBound k < n)
    (witValid : Fin (k + n) → Fin (k + n) → Bool)
    (witMasks : Fin (k + n) → Fin (k + n) → Finset (Fin k))
    (hvalid : ∀ a b : Fin (k + n), witValid a b = true →
      ¬ Feasible G.toGraph (witMasks a b) ∧
      Feasible (G.addEdge (finSumFinEquiv.symm a, finSumFinEquiv.symm b)).toGraph (witMasks a b))
    (hcover : ∀ a b : Fin (k + n), a.val < b.val →
      ¬ G.toGraph.Adj (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) → witValid a b = true) :
    let res := scanAndSearchRepairsBits (encNat k) (encNat n) (encEdgeListAdj G)
      (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks)
    (∃ i j : Fin n, i ≠ j ∧
      G.toGraph.Adj (.inr i) (.inr j) ∧
      (∀ a b : Vertex k n, CrossAdj G.toGraph (.inr i) (.inr j) a b → G.toGraph.Adj a b) ∧
      res = packPair [true] (packPair (encNat (k + i.val)) (encNat (k + j.val)))) ∨
    (∃ (X : Finset (Fin k)) (p : ℕ) (e : Fin p × Bool ≃ Fin n),
      (∀ f : Fin p, G.toGraph.Adj (.inr (e (f, false))) (.inr (e (f, true)))) ∧
      ¬ Feasible G.toGraph X ∧
      repairBound k < (bypassRepairSet G.toGraph e X).card ∧
      res = packPair [] (encMask k (fun t => decide (t ∈ X)))) := by
  classical
  dsimp only
  let adjInt : Fin n → Fin n → Bool := fun i j => G.adjacent (.inr i) (.inr j)
  let mate := Edmonds.edmondsMaxMatching adjInt
  obtain ⟨hinv, hne, hedgeM⟩ := edmondsMaxMatching_perfect_of_feasible_empty G hnorm
  let reps := (List.finRange n).filter (fun i => decide (i.val < (mate i).val))
  let p := reps.length
  obtain ⟨e, heF, heT⟩ := pairingEquivOfInvolution mate hinv hne
  have h2p : 2 * p = n := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    change p * 2 = n at hcard
    omega
  have hplarge : k.choose 2 * repairBound k < p := by
    unfold internalBound at hlarge; omega
  have hedge : ∀ f : Fin p, G.toGraph.Adj (.inr (e (f, false))) (.inr (e (f, true))) := by
    intro f; rw [heF f, heT f]; exact hedgeM _
  -- Align `adjInt`, `mateInt`, `repMask`, `p_u`, `pairU`, `pairV`
  have hadjInt : concatRows (fun i_u =>
      buildRow (fun j_u =>
        match adjGetBits (encNat (k + n)) (encEdgeListAdj G) (encNat k ++ i_u) (encNat k ++ j_u) with
        | true :: _ => true | _ => false) (encNat n)) (encNat n) = encAdj n adjInt := by
    unfold encAdj
    apply concatRows_congr; intro i hi
    apply buildRow_congr; intro j hj
    rw [encNat_add, encNat_add, encEdgeListAdj_eq_encAdj,
      adjGetBits_encAdj _ ⟨k + i, by omega⟩ ⟨k + j, by omega⟩]
    simp only [DeterministicPhaseCorrectness.encNat_length, hi, hj, ↓reduceDIte]
    have h1 : finSumFinEquiv.symm (⟨k + i, by omega⟩ : Fin (k + n)) = Sum.inr ⟨i, hi⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
    have h2 : finSumFinEquiv.symm (⟨k + j, by omega⟩ : Fin (k + n)) = Sum.inr ⟨j, hj⟩ := by
      apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
    rw [h1, h2]
    cases h : G.adjacent (.inr ⟨i, hi⟩) (.inr ⟨j, hj⟩) <;> simp [adjInt, h]
  have hsymInt : SymmIrrefl adjInt := by
    refine ⟨?_, ?_⟩
    · intro i j; apply Bool.eq_iff_iff.mpr
      rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · intro i
      cases h : adjInt i i
      · rfl
      · exfalso; exact G.toGraph.loopless.irrefl _ ((EdgeListGraph.adjacent_eq_true G _ _).mp h)
  have hmateInt : edmondsMaxMatchingBits (encNat n) (encAdj n adjInt) = encTable n mate :=
    edmondsMaxMatchingBits_enc hsymInt
  have hrepMask : buildRow (fun i_u =>
      match unaryLt i_u (readPaddedIdx (encNat n) (encTable n mate) i_u) with
      | true :: _ => true | _ => false) (encNat n) =
      encMask n (fun i => decide (i.val < (mate i).val)) := by
    unfold encMask
    apply buildRow_congr; intro i hi
    dsimp only
    rw [readPaddedIdx_encTable mate ⟨i, hi⟩, unaryLt_encNat]
    simp only [DeterministicPhaseCorrectness.encNat_length, hi, ↓reduceDIte]
    by_cases hlt : i < (mate ⟨i, hi⟩).val <;> simp [hlt]
  have hp_u : countTrue (encMask n (fun i => decide (i.val < (mate i).val))) = encNat p := by
    rw [countTrue_encMask_eq_filter_length]
  have hpairU : ∀ f : Fin p,
      readPaddedIdx (encNat (k + n))
        (concatRows (fun i_u =>
          iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
            (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n))
        (encNat f.val) = encNat (k + (e (f, false)).val) := by
    intro f
    have h1 := readPaddedIdx_filterConcat_map (fun i : Fin n => decide (i.val < (mate i).val))
      (k + n) (fun i => k + i.val) (fun i _ => by omega) f.val f.isLt
    rw [heF f]
    convert h1 using 2
    apply concatRows_congr; intro i hi
    simp only [DeterministicPhaseCorrectness.encNat_length, hi, ↓reduceDIte, encNat_add]
  have hpairV : ∀ f : Fin p,
      readPaddedIdx (encNat (k + n))
        (concatRows (fun i_u =>
          iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
            (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n))
        (encNat f.val) = encNat (k + (e (f, true)).val) := by
    intro f
    have h1 := readPaddedIdx_filterConcat_map (fun i : Fin n => decide (i.val < (mate i).val))
      (k + n) (fun i => k + (mate i).val) (fun i _ => by omega) f.val f.isLt
    rw [heT f]
    convert h1 using 2
    apply concatRows_congr; intro i hi
    simp only [DeterministicPhaseCorrectness.encNat_length, hi, ↓reduceDIte, readPaddedIdx_encTable mate ⟨i, hi⟩, encNat_add]
  -- Define the witness predicate for each pair `f : Fin p`
  let hasWit : Fin p → Prop := fun f =>
    ∃ a b : Fin (k + n), witValid a b = true ∧
      crossBool G (.inr (e (f, false))) (.inr (e (f, true)))
        (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = true
  have hsymU : ∀ f : Fin p, finSumFinEquiv.symm (⟨k + (e (f, false)).val, by omega⟩ : Fin (k + n)) = .inr (e (f, false)) := by
    intro f; apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
  have hsymV : ∀ f : Fin p, finSumFinEquiv.symm (⟨k + (e (f, true)).val, by omega⟩ : Fin (k + n)) = .inr (e (f, true)) := by
    intro f; apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
  -- Evaluate `safeRes`
  let pSafe : ℕ → Bool := fun f => if hf : f < p then !decide (hasWit ⟨f, hf⟩) else false
  have hsafeRes :
      firstIdxAux (fun f_u =>
        boolNot (unpackFst (findCrossWitnessBits (encNat k) (encNat (k + n)) (encEdgeListAdj G)
          (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks)
          (readPaddedIdx (encNat (k + n))
            (concatRows (fun i_u =>
              iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n)) f_u)
          (readPaddedIdx (encNat (k + n))
            (concatRows (fun i_u =>
              iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n)) f_u))))
        (encNat p) =
      match (List.range p).find? pSafe with
      | some f => packPair [true] (encNat f)
      | none => packPair [] [] := by
    apply firstIdxAux_encNat; intro f hf
    rw [hpairU ⟨f, hf⟩, hpairV ⟨f, hf⟩]
    have hfcw := findCrossWitnessBits_spec G witValid witMasks
      ⟨k + (e (⟨f, hf⟩, false)).val, by omega⟩ ⟨k + (e (⟨f, hf⟩, true)).val, by omega⟩
    dsimp only at hfcw
    rw [hsymU ⟨f, hf⟩, hsymV ⟨f, hf⟩] at hfcw
    simp only [pSafe, hf, ↓reduceDIte]
    by_cases hw : hasWit ⟨f, hf⟩
    · rw [if_pos hw] at hfcw
      obtain ⟨a, b, _, _, hres⟩ := hfcw
      rw [hres, unpackFst_packPair]; simp [hw, boolNot]
    · rw [if_neg hw] at hfcw
      rw [hfcw, unpackFst_packPair]; simp [hw, boolNot]
  -- Split on whether `safeRes` found a safe pair
  cases hfind : (List.range p).find? pSafe with
  | some fi =>
    left
    obtain ⟨hfi, hps, _⟩ := (range_find?_eq_some_iff p pSafe fi).mp hfind
    simp only [pSafe, hfi, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at hps
    refine ⟨e (⟨fi, hfi⟩, false), e (⟨fi, hfi⟩, true), ?_, hedge ⟨fi, hfi⟩, ?_, ?_⟩
    · intro heq; have h := hedge ⟨fi, hfi⟩; rw [heq] at h; exact G.toGraph.loopless.irrefl _ h
    · intro a b hcross
      by_contra hna
      have hne_ab : (finSumFinEquiv a).val ≠ (finSumFinEquiv b).val :=
        fun h => hcross.2.2.1 (finSumFinEquiv.injective (Fin.ext h))
      rcases Nat.lt_or_gt_of_ne hne_ab with hlt | hgt
      · have hwv : witValid (finSumFinEquiv a) (finSumFinEquiv b) = true := by
          apply hcover _ _ hlt
          simpa only [Equiv.symm_apply_apply] using hna
        have hcb : crossBool G (.inr (e (⟨fi, hfi⟩, false))) (.inr (e (⟨fi, hfi⟩, true)))
            (finSumFinEquiv.symm (finSumFinEquiv a)) (finSumFinEquiv.symm (finSumFinEquiv b)) = true := by
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (crossBool_eq_true ..).mpr hcross
        exact hps ⟨finSumFinEquiv a, finSumFinEquiv b, hwv, hcb⟩
      · have hwv : witValid (finSumFinEquiv b) (finSumFinEquiv a) = true := by
          apply hcover _ _ hgt
          simpa only [Equiv.symm_apply_apply] using fun h => hna h.symm
        have hcross' : CrossAdj G.toGraph (.inr (e (⟨fi, hfi⟩, false))) (.inr (e (⟨fi, hfi⟩, true))) b a := by
          refine ⟨hcross.2.1, hcross.1, hcross.2.2.1.symm, ?_⟩
          rcases hcross.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2.symm, h1.symm⟩
          · exact Or.inl ⟨h2.symm, h1.symm⟩
        have hcb : crossBool G (.inr (e (⟨fi, hfi⟩, false))) (.inr (e (⟨fi, hfi⟩, true)))
            (finSumFinEquiv.symm (finSumFinEquiv b)) (finSumFinEquiv.symm (finSumFinEquiv a)) = true := by
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (crossBool_eq_true ..).mpr hcross'
        exact hps ⟨finSumFinEquiv b, finSumFinEquiv a, hwv, hcb⟩
    · unfold scanAndSearchRepairsBits; dsimp only
      simp only [encNat_add]
      erw [hadjInt]; rw [hmateInt]; erw [hrepMask]; rw [hp_u]; erw [hsafeRes]
      rw [hfind, unpackFst_packPair, unpackSnd_packPair]; dsimp only [iteBits]
      erw [hpairU ⟨fi, hfi⟩, hpairV ⟨fi, hfi⟩]
  | none =>
    right
    -- Every pair `f : Fin p` has a cross witness `witX f`
    have hall_wit : ∀ f : Fin p, hasWit f := by
      intro f
      have h0 := (range_find?_eq_none_iff p pSafe).mp hfind f.val f.isLt
      simp only [pSafe, f.isLt, ↓reduceDIte, Bool.not_eq_false', decide_eq_true_eq] at h0
      exact h0
    have hwit_each : ∀ f : Fin p,
        ∃ a b : Fin (k + n), witValid a b = true ∧
          crossBool G (.inr (e (f, false))) (.inr (e (f, true)))
            (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = true ∧
          findCrossWitnessBits (encNat k) (encNat (k + n)) (encEdgeListAdj G)
            (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks)
            (encNat (k + (e (f, false)).val)) (encNat (k + (e (f, true)).val)) =
            packPair [true] (encMask k (fun t => decide (t ∈ witMasks a b))) := by
      intro f
      have hfcw := findCrossWitnessBits_spec G witValid witMasks
        ⟨k + (e (f, false)).val, by omega⟩ ⟨k + (e (f, true)).val, by omega⟩
      dsimp only at hfcw
      rw [hsymU f, hsymV f, if_pos (hall_wit f)] at hfcw
      exact hfcw
    let witA : Fin p → Fin (k + n) := fun f => Classical.choose (hwit_each f)
    let witB : Fin p → Fin (k + n) := fun f => Classical.choose (Classical.choose_spec (hwit_each f))
    let witX : Fin p → Finset (Fin k) := fun f => witMasks (witA f) (witB f)
    have hwit_spec : ∀ f : Fin p,
        witValid (witA f) (witB f) = true ∧
        crossBool G (.inr (e (f, false))) (.inr (e (f, true)))
          (finSumFinEquiv.symm (witA f)) (finSumFinEquiv.symm (witB f)) = true ∧
        findCrossWitnessBits (encNat k) (encNat (k + n)) (encEdgeListAdj G)
          (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks)
          (encNat (k + (e (f, false)).val)) (encNat (k + (e (f, true)).val)) =
          packPair [true] (encMask k (fun t => decide (t ∈ witX f))) :=
      fun f => Classical.choose_spec (Classical.choose_spec (hwit_each f))
    -- Apply `exists_many_repairs_of_stored_witnesses` to `Finset.univ.image witX`
    have hclone : ∀ f : Fin p,
        ¬ Feasible G.toGraph (witX f) ∧
        MatchingOn (clonePair G.toGraph (.inr (e (f, false))) (.inr (e (f, true))))
          (cloneState (retained (n := n) (witX f))) := by
      intro f
      obtain ⟨hwv, hcb, _⟩ := hwit_spec f
      obtain ⟨hbad, hadd⟩ := hvalid (witA f) (witB f) hwv
      obtain ⟨ha, hb, hne_ab, hcross⟩ := (crossBool_eq_true ..).mp hcb
      have hb' : ¬ MatchingOn G.toGraph (retained (witX f)) :=
        fun hm => hbad ((feasible_iff_matchingOn _ _).mpr hm)
      have hg : MatchingOn (G.toGraph ⊔ SimpleGraph.edge (finSumFinEquiv.symm (witA f)) (finSumFinEquiv.symm (witB f)))
          (retained (witX f)) := by
        have hm := (feasible_iff_matchingOn _ _).mp hadd
        simpa only [EdgeListGraph.toGraph_addEdge] using hm
      refine ⟨hbad, ?_⟩
      rcases hcross with ⟨hau, hvb⟩ | ⟨hav, hub⟩
      · exact matchingOn_clone_of_rejected_cross_edge _ _ ha hb hne_ab hau hvb.symm hb' hg
      · have hg' : MatchingOn (G.toGraph ⊔ SimpleGraph.edge (finSumFinEquiv.symm (witB f)) (finSumFinEquiv.symm (witA f)))
            (retained (witX f)) := by
          rw [SimpleGraph.edge_comm]; exact hg
        exact matchingOn_clone_of_rejected_cross_edge _ _ hb ha hne_ab.symm hub.symm hav hb' hg'
    obtain ⟨X0, hX0mem, _, hX0rep⟩ := exists_many_repairs_of_stored_witnesses G.toGraph e hnorm hedge
      (Finset.univ.image witX)
      (fun f => ⟨witX f, Finset.mem_image_of_mem witX (Finset.mem_univ f), hclone f⟩)
      hplarge
    obtain ⟨f0, _, hf0eq⟩ := Finset.mem_image.mp hX0mem
    -- Relate the inner repair count for `witX f` to `(bypassRepairSet G.toGraph e (witX f)).card`
    have hcnt_eq : ∀ f : Fin p,
        countTrue (buildRow (fun g_u =>
          match repairTestBits (encNat k) (encNat n) (encEdgeListAdj G)
            (encMask k (fun t => decide (t ∈ witX f)))
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n)) g_u)
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n)) g_u) with
          | true :: _ => true | _ => false) (encNat p)) =
        encNat (bypassRepairSet G.toGraph e (witX f)).card := by
      intro f
      have hbr : buildRow (fun g_u =>
          match repairTestBits (encNat k) (encNat n) (encEdgeListAdj G)
            (encMask k (fun t => decide (t ∈ witX f)))
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n)) g_u)
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n)) g_u) with
          | true :: _ => true | _ => false) (encNat p) =
          encMask p (fun g => decide (g ∈ bypassRepairSet G.toGraph e (witX f))) := by
        unfold encMask
        apply buildRow_congr; intro g hg
        dsimp only
        erw [hpairU ⟨g, hg⟩, hpairV ⟨g, hg⟩]
        erw [repairTestBits_spec G (witX f)
          ⟨k + (e (⟨g, hg⟩, false)).val, by omega⟩ ⟨k + (e (⟨g, hg⟩, true)).val, by omega⟩]
        rw [hsymU ⟨g, hg⟩, hsymV ⟨g, hg⟩]
        simp only [DeterministicPhaseCorrectness.encNat_length, hg, ↓reduceDIte]
        have hcor := repairOracleOf_correct (Edmonds.edmondsOracle k n) (Edmonds.edmondsOracleFamily_correct k n) G e (witX f) ⟨g, hg⟩
        have hmem : (⟨g, hg⟩ : Fin p) ∈ bypassRepairSet G.toGraph e (witX f) ↔
            Edmonds.edmondsOracle k n (bypassGraph G (.inr (e (⟨g, hg⟩, false))) (.inr (e (⟨g, hg⟩, true))))
              (bypassVertices (witX f) (.inr (e (⟨g, hg⟩, false))) (.inr (e (⟨g, hg⟩, true)))) = true := by
          unfold bypassRepairSet
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcor.symm
        cases hor : Edmonds.edmondsOracle k n (bypassGraph G (.inr (e (⟨g, hg⟩, false))) (.inr (e (⟨g, hg⟩, true))))
            (bypassVertices (witX f) (.inr (e (⟨g, hg⟩, false))) (.inr (e (⟨g, hg⟩, true)))) <;>
          simp [hmem, hor]
      rw [hbr, countTrue_encMask_finset]
    -- Evaluate `goodRes`
    let pGood : ℕ → Bool := fun f =>
      if hf : f < p then decide (repairBound k < (bypassRepairSet G.toGraph e (witX ⟨f, hf⟩)).card) else false
    have hgoodRes :
        firstIdxAux (fun f_u =>
          let xMask := unpackSnd (findCrossWitnessBits (encNat k) (encNat (k + n)) (encEdgeListAdj G)
            (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks)
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n)) f_u)
            (readPaddedIdx (encNat (k + n))
              (concatRows (fun i_u =>
                iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                  (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n)) f_u))
          let cnt := countTrue (buildRow (fun g_u =>
            match repairTestBits (encNat k) (encNat n) (encEdgeListAdj G) xMask
              (readPaddedIdx (encNat (k + n))
                (concatRows (fun i_u =>
                  iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                    (padFalse (encNat (k + n)) (encNat k ++ i_u)) []) (encNat n)) g_u)
              (readPaddedIdx (encNat (k + n))
                (concatRows (fun i_u =>
                  iteBits (nthBit (encMask n (fun i => decide (i.val < (mate i).val))) i_u)
                    (padFalse (encNat (k + n)) (encNat k ++ readPaddedIdx (encNat n) (encTable n mate) i_u)) []) (encNat n)) g_u) with
            | true :: _ => true | _ => false) (encNat p))
          unaryLt (repairBoundBits (encNat k)) cnt) (encNat p) =
        match (List.range p).find? pGood with
        | some f => packPair [true] (encNat f)
        | none => packPair [] [] := by
      apply firstIdxAux_encNat; intro f hf
      dsimp only
      rw [hpairU ⟨f, hf⟩, hpairV ⟨f, hf⟩, (hwit_spec ⟨f, hf⟩).2.2, unpackSnd_packPair]
      erw [hcnt_eq ⟨f, hf⟩]
      rw [unaryLt_eq, repairBoundBits_spec k, DeterministicPhaseCorrectness.encNat_length]
      simp only [pGood, hf, ↓reduceDIte]
      by_cases hlt : repairBound k < (bypassRepairSet G.toGraph e (witX ⟨f, hf⟩)).card <;> simp [hlt]
    have hgood_ne : (List.range p).find? pGood ≠ none := by
      intro hnone
      have h0 := (range_find?_eq_none_iff p pGood).mp hnone f0.val f0.isLt
      simp only [pGood, f0.isLt, ↓reduceDIte, Fin.eta, hf0eq] at h0
      exact absurd hX0rep (by simpa using h0)
    cases hfg : (List.range p).find? pGood with
    | none => exact absurd hfg hgood_ne
    | some fi =>
      obtain ⟨hfi, hpg, _⟩ := (range_find?_eq_some_iff p pGood fi).mp hfg
      simp only [pGood, hfi, ↓reduceDIte, decide_eq_true_eq] at hpg
      refine ⟨witX ⟨fi, hfi⟩, p, e, hedge, (hclone ⟨fi, hfi⟩).1, hpg, ?_⟩
      unfold scanAndSearchRepairsBits; dsimp only
      simp only [encNat_add]
      erw [hadjInt]; rw [hmateInt]; erw [hrepMask]; rw [hp_u]; erw [hsafeRes]
      rw [hfind, unpackFst_packPair]; dsimp only [iteBits]
      erw [hgoodRes]
      rw [hfg, unpackSnd_packPair]
      erw [hpairU ⟨fi, hfi⟩, hpairV ⟨fi, hfi⟩]
      rw [(hwit_spec ⟨fi, hfi⟩).2.2, unpackSnd_packPair]

/-! ## 4. `exists_safe_block_of_maximal`: Safe root candidate from any maximal completion `C` -/

theorem exists_safe_block_of_maximal {k n : ℕ} (G C : EdgeListGraph k n)
    {p : ℕ} (e : Fin p × Bool ≃ Fin n)
    (hedge : ∀ f, G.toGraph.Adj (.inr (e (f, false))) (.inr (e (f, true))))
    (X : Finset (Fin k)) (hbad : ¬ Feasible G.toGraph X)
    (hrepair : repairBound k < (bypassRepairSet G.toGraph e X).card)
    (hle : G.toGraph ≤ C.toGraph)
    (hnomatch : ¬ MatchingOn C.toGraph ((retainedVertices (n := n) X : Finset (Vertex k n)) : Set (Vertex k n)))
    (hmax : ∀ a b : Vertex k n, a ≠ b → ¬ C.toGraph.Adj a b →
      MatchingOn (C.addEdge (a, b)).toGraph ((retainedVertices (n := n) X : Finset (Vertex k n)) : Set (Vertex k n))) :
    ∃ r : Fin (k + n),
      let S := retainedVertices (n := n) X
      let B := universalOn C S
      let D := blockAround C S B (finSumFinEquiv.symm r)
      finSumFinEquiv.symm r ∈ D ∧
      (D : Set (Vertex k n)) ⊆ retained ∅ ∧
      Odd D.card ∧
      D.card ≠ 1 ∧
      (rootKeep D (finSumFinEquiv.symm r)).card + 2 ≤ n ∧
      Equivalent G.toGraph (materializeRoot (Edmonds.edmondsOracle k n) G D (finSumFinEquiv.symm r)).toGraph := by
  classical
  let S := retainedVertices (n := n) X
  obtain ⟨OB⟩ := exists_oddBarrier_of_no_matching C.toGraph (S : Set (Vertex k n)) hnomatch
  let OB0 := OB.ofLE hle
  have hS : (S : Set (Vertex k n)) = retained X := coe_retainedVertices X
  let OB' := OB0.changeSet hS
  have hB : OB'.B.Nonempty := by
    have hp : 0 < (bypassRepairSet G.toGraph e X).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    have hj' := (Finset.mem_filter.mp hj).2
    rcases bypass_repair_meets_barrier OB' (hedge j) (by trivial) (by trivial) hj' with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hm : 2 ≤ OB.m := by
    have hb : 0 < OB.B.card := Finset.card_pos.mpr hB
    have hd := OB.defect
    omega
  have hu := universalOn_eq_barrier C S OB hm hmax
  obtain ⟨c, a, _, hr, hD, hlarge, hsafe⟩ := exists_safe_candidate_of_many_repairs
    G.toGraph e hedge X OB' hrepair
  let rv := fixedPairMate e a
  have he : OB'.D c.val = OB.D c.val := rfl
  have hr' : rv ∈ OB.D c.val := by rw [← he]; exact hr
  have hd := blockAround_eq C S OB hmax c.val rv hr'
  refine ⟨finSumFinEquiv rv, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply, hu, hd, ← he]
  refine ⟨hr, hD, OB'.Dodd c.val, hlarge,
    rootKeep_card_add_two_le (OB'.D c.val) rv hr hD (OB'.Dodd c.val) hlarge, ?_⟩
  intro Z
  exact (hsafe Z).trans (feasible_materializeRoot (Edmonds.edmondsOracle k n) (Edmonds.edmondsOracleFamily_correct k n)
    G (OB'.D c.val) rv hr hD Z).symm

end DeterministicReductionCorrectness
end MMN.RandomizedQuartic
