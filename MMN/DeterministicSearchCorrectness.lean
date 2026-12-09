/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterministicPhaseCorrectness

/-!
# Deterministic repair and block search

Correctness of terminal twisting, pair deletion, repair tests and root replacement.
-/

namespace MMN.RandomizedQuartic
namespace DeterministicSearchCorrectness

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines BitPolyEdmonds
open BitPolyEdmondsCorrect BoundedSubsetEnum BitPolyDetPhases DetConstructMachine
open DeterministicPhaseCorrectness MMN.Edmonds
open scoped symmDiff

/-! ## 1. Filtered Index List Helpers -/

theorem filterConcat_eq_flatMap {m : ℕ} (p : Fin m → Bool) :
    concatRows (fun i_u => iteBits (nthBit (encMask m p) i_u) (padFalse (encNat m) i_u) []) (encNat m) =
      ((List.finRange m).filter p).flatMap (fun i => padFalse (encNat m) (encNat i.val)) := by
  rw [BitPolyEdmondsCorrect.concatRows_eq_flatMap]
  have hfm : ∀ (l : List (Fin m)),
      (l.filter p).flatMap (fun i => padFalse (encNat m) (encNat i.val)) =
      l.flatMap (fun i => if p i then padFalse (encNat m) (encNat i.val) else []) := by
    intro l; induction l with
    | nil => rfl
    | cons a as ih => cases hp : p a <;> simp [List.filter_cons, hp, ih]
  rw [hfm]
  have hrange : (List.finRange m).flatMap (fun i => if p i then padFalse (encNat m) (encNat i.val) else []) =
      (List.range m).flatMap (fun i => if hi : i < m then
        if p ⟨i, hi⟩ then padFalse (encNat m) (encNat i) else [] else []) := by
    have hgen : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < m),
        (l.pmap (fun i hi => (⟨i, hi⟩ : Fin m)) hl).flatMap (fun i => if p i then padFalse (encNat m) (encNat i.val) else []) =
        l.flatMap (fun i => if hi : i < m then if p ⟨i, hi⟩ then padFalse (encNat m) (encNat i) else [] else []) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : a < m := hl a (by simp)
        simp only [List.pmap, List.flatMap_cons, dif_pos ha]
        rw [ih (fun x hx => hl x (by simp [hx]))]
    rw [List.finRange_eq_pmap_range, hgen]
  rw [hrange]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [dif_pos hi, nthBit_encMask p ⟨i, hi⟩]
  cases p ⟨i, hi⟩ <;> rfl

theorem readPaddedIdx_filterConcat {m : ℕ} (p : Fin m → Bool)
    (j : ℕ) (hj : j < ((List.finRange m).filter p).length) :
    readPaddedIdx (encNat m)
      (concatRows (fun i_u => iteBits (nthBit (encMask m p) i_u) (padFalse (encNat m) i_u) []) (encNat m))
      (encNat j) = encNat (((List.finRange m).filter p)[j]'hj).val := by
  rw [filterConcat_eq_flatMap p]
  unfold readPaddedIdx
  rw [sliceAt_flatMap_const m _ ((List.finRange m).filter p)
    (fun i _ => by rw [padFalse_length, DeterministicPhaseCorrectness.encNat_length]) j hj]
  exact countTrue_padFalse_encNat m _ (le_of_lt (((List.finRange m).filter p)[j]'hj).isLt)

theorem countTrue_encMask_eq_filter_length {m : ℕ} (p : Fin m → Bool) :
    countTrue (encMask m p) = encNat ((List.finRange m).filter p).length := by
  rw [countTrue_eq_encNat]
  congr 1
  rw [countTrue_length]
  have heq : encMask m p = (List.finRange m).map p := by
    apply List.ext_getElem (by rw [encMask_length, List.length_map, List.length_finRange])
    intro i h1 h2
    rw [encMask_length] at h1
    rw [encMask_getElem p i h1, List.getElem_map, List.getElem_finRange]; rfl
  rw [heq, List.count_eq_length_filter, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro x _; simp

private theorem list_eq_of_pairwise_lt_mem {α : Type*} [LinearOrder α] :
    ∀ {l1 l2 : List α}, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: as, b :: bs, h1, h2, hmem => by
    have hab : a = b := le_antisymm
      (by rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with rfl | h
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp h1).1 b h))
      (by rcases List.mem_cons.mp ((hmem a).mp (by simp)) with rfl | h
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp h2).1 a h))
    subst hab; congr 1
    exact list_eq_of_pairwise_lt_mem (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      (fun x => by
        have hx := hmem x; simp only [List.mem_cons] at hx
        constructor
        · intro h; rcases hx.mp (Or.inr h) with rfl | h'
          · exact absurd ((List.pairwise_cons.mp h1).1 x h) (lt_irrefl _)
          · exact h'
        · intro h; rcases hx.mpr (Or.inr h) with rfl | h'
          · exact absurd ((List.pairwise_cons.mp h2).1 x h) (lt_irrefl _)
          · exact h')

theorem filter_finRange_getElem_eq_orderIso {n : ℕ} (S : Finset (Fin n)) :
    (List.finRange n).filter (fun i => decide (i ∈ S)) = S.sort (· ≤ ·) := by
  have hsort1 : ((List.finRange n).filter (fun i => decide (i ∈ S))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have hnd2 := S.sort_nodup (· ≤ ·)
  have hp2 := S.pairwise_sort (· ≤ ·)
  have hsort2' : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hp2 i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd2).mp heq))
  exact list_eq_of_pairwise_lt_mem hsort1 hsort2' (fun x => by simp)

theorem filter_finRange_length_eq_card {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).filter (fun i => decide (i ∈ S))).length = S.card := by
  rw [filter_finRange_getElem_eq_orderIso S, Finset.length_sort]

theorem filter_finRange_getElem_eq_orderIso_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin S.card) :
    ((List.finRange n).filter (fun i => decide (i ∈ S)))[j.val]'(by rw [filter_finRange_length_eq_card]; exact j.isLt) =
      (S.orderIsoOfFin rfl j).1 := by
  have h := Finset.orderEmbOfFin_apply S rfl j
  change ((List.finRange n).filter (fun i => decide (i ∈ S)))[j.val]'_ = (S.orderEmbOfFin rfl) j
  rw [h]
  simp only [filter_finRange_getElem_eq_orderIso]; rfl

/-! ## 2. `flipAdjBits_spec` -/

private theorem flipAdjLoop_is_packPair_encNat (k_u flipBits n_u adj cl : List Bool)
    (hn : n_u = encNat n_u.length) :
    ∃ (n' : ℕ) (adj' : List Bool),
      BitPolyAlgebra.flipAdjLoop k_u flipBits (packPair n_u adj) cl = packPair (encNat n') adj' := by
  induction cl with
  | nil => exact ⟨n_u.length, adj, by unfold BitPolyAlgebra.flipAdjLoop; rw [← hn]⟩
  | cons _ cs ih =>
    obtain ⟨n', adj', hst⟩ := ih
    dsimp only [BitPolyAlgebra.flipAdjLoop]
    rw [hst]
    cases nthBit flipBits (k_u.drop (cs.length + 1)) with
    | nil => exact ⟨n', adj', rfl⟩
    | cons b _ =>
      cases b with
      | false => exact ⟨n', adj', rfl⟩
      | true =>
        unfold BitPolyAlgebra.flipAdjStep
        dsimp only
        rw [unpackFst_packPair, unpackSnd_packPair]
        exact ⟨n' + 1, _, by rw [encNat_succ]⟩

theorem decodeFlipSet_encMask {k : ℕ} (Y : Finset (Fin k)) :
    BitProgram.decodeFlipSet k (encMask k (fun t => decide (t ∈ Y))) = Y := by
  ext t
  unfold BitProgram.decodeFlipSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.getElem?_eq_getElem (by rw [encMask_length]; exact t.isLt), encMask_getElem _ t.val t.isLt]
  simp

theorem flipAdjBits_spec {k n : ℕ} (G : EdgeListGraph k n) (Y : Finset (Fin k)) :
    flipAdjBits (encNat k) (encNat n) (encEdgeListAdj G) (encMask k (fun t => decide (t ∈ Y))) =
      packPair (encNat (n + Y.sort.length)) (encEdgeListAdj (flipEdgeListSet G Y)) := by
  unfold flipAdjBits
  have hrep := RandomizedRestoration.flipAdjLoop_rep G (encEdgeListAdj G) (encNat k) (encNat n)
    (encMask k (fun t => decide (t ∈ Y))) (encNat k)
    (adjRep_encEdgeListAdj G) (DeterministicPhaseCorrectness.encNat_length k) (DeterministicPhaseCorrectness.encNat_length n) (le_of_eq (DeterministicPhaseCorrectness.encNat_length k))
  dsimp only at hrep
  rw [decodeFlipSet_encMask Y] at hrep
  have hts : (Y.sort (· ≤ ·)).filter (fun x : Fin k => decide (k - (encNat k).length ≤ x.val)) = Y.sort (· ≤ ·) := by
    rw [DeterministicPhaseCorrectness.encNat_length, Nat.sub_self]
    exact List.filter_eq_self.mpr (fun _ _ => decide_eq_true (Nat.zero_le _))
  rw [hts] at hrep
  obtain ⟨n', adj', heq⟩ := flipAdjLoop_is_packPair_encNat (encNat k)
    (encMask k (fun t => decide (t ∈ Y))) (encNat n) (encEdgeListAdj G) (encNat k)
    (by simp [DeterministicPhaseCorrectness.encNat_length])
  rw [heq] at hrep ⊢
  rw [unpackFst_packPair, unpackSnd_packPair] at hrep
  have hn' : n' = n + (Y.sort (· ≤ ·)).length := by
    simpa [DeterministicPhaseCorrectness.encNat_length] using hrep.1
  subst hn'
  have hadj' : adj' = encEdgeListAdj (flipEdgeListSet G Y) :=
    eq_encEdgeListAdj_of_adjRep hrep.2
  rw [hadj']

/-! ## 3. `deleteInternalPairAdjBits_spec` -/

theorem deleteInternalPairAdjBits_spec {k n : ℕ} (G : EdgeListGraph k n) (i j : Fin n) (hne : i ≠ j) :
    deleteInternalPairAdjBits (encNat k) (encNat n) (encEdgeListAdj G)
      (encNat (k + i.val)) (encNat (k + j.val)) =
      packPair (encNat (pairKeep i j).card) (encEdgeListAdj (deleteInternalPair G i j)) := by
  let p : Fin (k + n) → Bool := fun x => decide (x.val ≠ k + i.val ∧ x.val ≠ k + j.val)
  have hkeepMask : buildRow (fun x_u =>
      match boolAnd (boolNot (unaryEq x_u (encNat (k + i.val))))
              (boolNot (unaryEq x_u (encNat (k + j.val)))) with
      | true :: _ => true | _ => false) (encNat (k + n)) = encMask (k + n) p := by
    unfold encMask
    apply buildRow_congr
    intro x hx
    change (match boolAnd (boolNot (unaryEq (encNat x) (encNat (k + i.val))))
              (boolNot (unaryEq (encNat x) (encNat (k + j.val)))) with
            | true :: _ => true | _ => false) =
            if h : (encNat x).length < k + n then p ⟨(encNat x).length, h⟩ else false
    rw [unaryEq_encNat, unaryEq_encNat]
    simp only [DeterministicPhaseCorrectness.encNat_length, hx, ↓reduceDIte]
    have hbool : ∀ (a b : Bool),
        (match boolAnd (boolNot (if a then [true] else [])) (boolNot (if b then [true] else [])) with
         | true :: _ => true | _ => false) = (!a && !b) := by decide
    have h1 := hbool (decide (x = k + i.val)) (decide (x = k + j.val))
    simp only [decide_eq_true_eq] at h1
    rw [h1]; apply Bool.eq_iff_iff.mpr; simp [p]
  -- Relating `(List.finRange (k + n)).filter p` to `keepMap k (pairKeep i j)`
  have hsplit : (List.finRange (k + n)).filter p =
      (List.finRange k).map (Fin.castAdd n) ++
      ((List.finRange n).filter (fun t => decide (t ∈ pairKeep i j))).map (Fin.natAdd k) := by
    have hfr : List.finRange (k + n) =
        (List.finRange k).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd k) := by
      apply List.ext_getElem (by simp)
      intro idx h1 h2
      rw [List.getElem_finRange]
      by_cases hlt : idx < k
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; ext; simp
      · have hge : ((List.finRange k).map (Fin.castAdd n)).length ≤ idx := by simp; omega
        rw [List.getElem_append_right hge, List.getElem_map, List.getElem_finRange]
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, List.length_map, List.length_finRange]; omega
    rw [hfr, List.filter_append, List.filter_map, List.filter_map]
    congr 1
    · have : (List.finRange k).filter (p ∘ Fin.castAdd n) = List.finRange k :=
        List.filter_eq_self.mpr (fun t _ => by simp [p]; omega)
      rw [this]
    · congr 1; apply List.filter_congr
      intro t _; simp only [Function.comp_apply, p, pairKeep, Finset.mem_erase, Finset.mem_univ, and_true]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Fin.val_natAdd, Fin.ext_iff]
      omega
  have hfilt_len : ((List.finRange (k + n)).filter p).length = k + (pairKeep i j).card := by
    rw [hsplit, List.length_append, List.length_map, List.length_map, List.length_finRange,
      filter_finRange_length_eq_card]
  have hfilt_get : ∀ (x : Fin (k + (pairKeep i j).card)),
      (((List.finRange (k + n)).filter p)[x.val]'(by rw [hfilt_len]; exact x.isLt)).val =
        (finSumFinEquiv (keepMap k (pairKeep i j) (finSumFinEquiv.symm x))).val := by
    intro x
    have hlenK : ((List.finRange k).map (Fin.castAdd n)).length = k := by simp
    by_cases hx : x.val < k
    · have hsym : finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
      rw [hsym]
      have hlhs : ((List.finRange (k + n)).filter p)[x.val]'(by rw [hfilt_len]; exact x.isLt) =
          Fin.castAdd n ⟨x.val, hx⟩ := by
        have h1 : (((List.finRange k).map (Fin.castAdd n) ++
            ((List.finRange n).filter (fun t => decide (t ∈ pairKeep i j))).map (Fin.natAdd k))[x.val]'(by rw [← hsplit, hfilt_len]; exact x.isLt)) =
            Fin.castAdd n ⟨x.val, hx⟩ := by
          rw [List.getElem_append_left (by rw [hlenK]; exact hx), List.getElem_map, List.getElem_finRange]; rfl
        exact (List.getElem_of_eq hsplit _).trans h1
      rw [hlhs]; rfl
    · have hsym : finSumFinEquiv.symm x = Sum.inr ⟨x.val - k, by omega⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]; omega
      rw [hsym]
      have hlhs : ((List.finRange (k + n)).filter p)[x.val]'(by rw [hfilt_len]; exact x.isLt) =
          Fin.natAdd k (((List.finRange n).filter (fun t => decide (t ∈ pairKeep i j)))[x.val - k]'(by rw [filter_finRange_length_eq_card]; omega)) := by
        have h1 : (((List.finRange k).map (Fin.castAdd n) ++
            ((List.finRange n).filter (fun t => decide (t ∈ pairKeep i j))).map (Fin.natAdd k))[x.val]'(by rw [← hsplit, hfilt_len]; exact x.isLt)) =
            Fin.natAdd k (((List.finRange n).filter (fun t => decide (t ∈ pairKeep i j)))[x.val - k]'(by rw [filter_finRange_length_eq_card]; omega)) := by
          rw [List.getElem_append_right (by rw [hlenK]; omega)]
          simp only [hlenK, List.getElem_map]
        exact (List.getElem_of_eq hsplit _).trans h1
      rw [hlhs, Fin.val_natAdd, filter_finRange_getElem_eq_orderIso_apply (pairKeep i j) ⟨x.val - k, by omega⟩]
      rfl
  unfold deleteInternalPairAdjBits; dsimp only
  simp only [encNat_add]
  erw [hkeepMask]
  rw [countTrue_encMask_eq_filter_length p, hfilt_len, unarySub_encNat, Nat.add_sub_cancel_left]
  congr 1
  rw [encEdgeListAdj_eq_encAdj]
  unfold encAdj
  apply concatRows_congr
  intro x hx
  apply buildRow_congr
  intro y hy
  dsimp only
  rw [readPaddedIdx_filterConcat p x (by rw [hfilt_len]; exact hx),
    readPaddedIdx_filterConcat p y (by rw [hfilt_len]; exact hy)]
  rw [hfilt_get ⟨x, hx⟩, hfilt_get ⟨y, hy⟩]
  erw [adjGetBits_encAdj (fun a b => G.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm b))
    (finSumFinEquiv _) (finSumFinEquiv _)]
  simp only [DeterministicPhaseCorrectness.encNat_length, hx, hy, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  -- `deleteInternalPair G i j = restrictInternal G (pairKeep i j) = fromAdjacency (fun a b => G.adjacent (keepMap a) (keepMap b))`
  have hadj : (deleteInternalPair G i j).adjacent
      (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) =
      G.adjacent (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩))
        (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨y, hy⟩)) := by
    apply Bool.eq_iff_iff.mpr
    rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, deleteInternalPair,
      restrictInternal_toGraph, SimpleGraph.comap_adj]
  rw [hadj]
  by_cases hxy : x = y
  · subst hxy
    have hna : G.adjacent (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩))
        (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩)) = false := by
      cases h : G.adjacent (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩))
          (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩))
      · rfl
      · exfalso; exact G.toGraph.loopless.irrefl _ ((EdgeListGraph.adjacent_eq_true G _ _).mp h)
    rw [hna]; simp
  · have hbeq : ((⟨x, hx⟩ : Fin (k + (pairKeep i j).card)) == ⟨y, hy⟩) = false := by
      simp [Fin.ext_iff, hxy]
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases G.adjacent (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨x, hx⟩))
        (keepMap k (pairKeep i j) (finSumFinEquiv.symm ⟨y, hy⟩)) <;> rfl

/-! ## 4. `crossBoolBits`, `repairTestBits`, Witness Table & `findCrossWitnessBits` -/

theorem crossBoolBits_spec {k n : ℕ} (G : EdgeListGraph k n) (u v x y : Fin (k + n)) :
    crossBoolBits (encNat (k + n)) (encEdgeListAdj G)
      (encNat u.val) (encNat v.val) (encNat x.val) (encNat y.val) =
      if crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
        (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) then [true] else [] := by
  unfold crossBoolBits
  rw [encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ x u, adjGetBits_encAdj _ v y,
    adjGetBits_encAdj _ x v, adjGetBits_encAdj _ u y,
    unaryEq_encNat, unaryEq_encNat, unaryEq_encNat, unaryEq_encNat, unaryEq_encNat]
  have hbool : ∀ (p1 p2 p3 p4 p5 a1 a2 a3 a4 : Bool),
      boolAnd (boolAnd (boolAnd (boolNot (if p1 then [true] else [])) (boolNot (if p2 then [true] else [])))
                       (boolAnd (boolNot (if p3 then [true] else [])) (boolNot (if p4 then [true] else []))))
              (boolAnd (boolNot (if p5 then [true] else []))
                (boolOr (boolAnd (if a1 then [true] else []) (if a2 then [true] else []))
                        (boolAnd (if a3 then [true] else []) (if a4 then [true] else [])))) =
      if (!p1 && !p2 && !p3 && !p4 && !p5 && ((a1 && a2) || (a3 && a4))) then [true] else [] := by
    decide
  have h1 := hbool (decide (x.val = u.val)) (decide (x.val = v.val))
    (decide (y.val = u.val)) (decide (y.val = v.val)) (decide (x.val = y.val))
    (G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm u))
    (G.adjacent (finSumFinEquiv.symm v) (finSumFinEquiv.symm y))
    (G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm v))
    (G.adjacent (finSumFinEquiv.symm u) (finSumFinEquiv.symm y))
  simp only [decide_eq_true_eq] at h1
  rw [h1]
  have heq : (!decide (x.val = u.val) && !decide (x.val = v.val) && !decide (y.val = u.val) &&
      !decide (y.val = v.val) && !decide (x.val = y.val) &&
      ((G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm u) &&
        G.adjacent (finSumFinEquiv.symm v) (finSumFinEquiv.symm y)) ||
       (G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm v) &&
        G.adjacent (finSumFinEquiv.symm u) (finSumFinEquiv.symm y)))) =
      crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
        (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
    apply Bool.eq_iff_iff.mpr
    rw [crossBool_eq_true]
    unfold CrossAdj away
    have hinj : ∀ a b : Fin (k + n), finSumFinEquiv.symm a ≠ finSumFinEquiv.symm b ↔ a.val ≠ b.val := by
      intro a b; simp [Fin.ext_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      EdgeListGraph.adjacent_eq_true, Set.mem_setOf_eq, hinj]
    tauto
  rw [heq]

theorem repairTestBits_spec {k n : ℕ} (G : EdgeListGraph k n) (X : Finset (Fin k))
    (u v : Fin (k + n)) :
    repairTestBits (encNat k) (encNat n) (encEdgeListAdj G)
      (encMask k (fun t => decide (t ∈ X))) (encNat u.val) (encNat v.val) =
      if edmondsOracle k n (bypassGraph G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v))
          (bypassVertices X (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)) then [true] else [] := by
  unfold repairTestBits; dsimp only
  simp only [encNat_add, retainedMaskBits_spec X]
  have hbAdj : concatRows (fun x_u => buildRow (fun y_u =>
      match boolOr (adjGetBits (encNat (k + n)) (encEdgeListAdj G) x_u y_u)
        (crossBoolBits (encNat (k + n)) (encEdgeListAdj G) (encNat u.val) (encNat v.val) x_u y_u) with
      | true :: _ => true | _ => false) (encNat (k + n))) (encNat (k + n)) =
      encEdgeListAdj (bypassGraph G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)) := by
    rw [encEdgeListAdj_eq_encAdj (bypassGraph G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v))]
    unfold encAdj
    apply concatRows_congr
    intro x hx
    apply buildRow_congr
    intro y hy
    dsimp only
    erw [crossBoolBits_spec G u v ⟨x, hx⟩ ⟨y, hy⟩]
    rw [encEdgeListAdj_eq_encAdj G]
    erw [adjGetBits_encAdj _ ⟨x, hx⟩ ⟨y, hy⟩]
    simp only [DeterministicPhaseCorrectness.encNat_length, hx, hy, ↓reduceDIte]
    have hiff : (bypassGraph G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)).adjacent
        (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) = true ↔
        (G.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) = true ∨
         crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
           (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) = true) := by
      rw [EdgeListGraph.adjacent_eq_true, toGraph_bypassGraph, EdgeListGraph.adjacent_eq_true, crossBool_eq_true]
      rfl
    apply Bool.eq_iff_iff.mpr
    rw [hiff]
    cases G.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) <;>
    cases crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
      (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) <;> simp [boolOr]
  have hact : buildRow (fun x_u =>
      match boolAnd (nthBit (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ retainedVertices X))) x_u)
              (boolAnd (boolNot (unaryEq x_u (encNat u.val))) (boolNot (unaryEq x_u (encNat v.val)))) with
      | true :: _ => true | _ => false) (encNat (k + n)) =
      encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ bypassVertices X (finSumFinEquiv.symm u) (finSumFinEquiv.symm v))) := by
    unfold encMask
    apply buildRow_congr
    intro x hx
    change (match boolAnd (nthBit (encMask (k + n) (fun z => decide (finSumFinEquiv.symm z ∈ retainedVertices X))) (encNat x))
              (boolAnd (boolNot (unaryEq (encNat x) (encNat u.val))) (boolNot (unaryEq (encNat x) (encNat v.val)))) with
            | true :: _ => true | _ => false) = _
    rw [nthBit_encMask _ ⟨x, hx⟩, unaryEq_encNat, unaryEq_encNat]
    simp only [DeterministicPhaseCorrectness.encNat_length, hx, ↓reduceDIte]
    have hbool : ∀ (a b c : Bool),
        (match boolAnd (if a then [true] else []) (boolAnd (boolNot (if b then [true] else [])) (boolNot (if c then [true] else []))) with
         | true :: _ => true | _ => false) = (a && !b && !c) := by decide
    have h1 := hbool (decide (finSumFinEquiv.symm ⟨x, hx⟩ ∈ retainedVertices X)) (decide (x = u.val)) (decide (x = v.val))
    simp only [decide_eq_true_eq] at h1 ⊢
    rw [h1]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      bypassVertices, Finset.mem_filter]
    have hinj : ∀ a b : Fin (k + n), finSumFinEquiv.symm a ≠ finSumFinEquiv.symm b ↔ a.val ≠ b.val := by
      intro a b; simp [Fin.ext_iff]
    simp only [hinj]; tauto
  erw [hbAdj, hact]
  exact edmondsActiveMatchingBits_spec _ _

/-- Canonical encoding of the `v × v` witness mask table (each entry is a `k`-bit mask). -/
def encWitMasks (k v : ℕ) (tbl : Fin v → Fin v → Finset (Fin k)) : List Bool :=
  (List.range (v * v)).flatMap (fun idx =>
    if hv : 0 < v then
      if h : idx < v * v then
        encMask k (fun t => decide (t ∈ tbl ⟨idx / v, Nat.div_lt_of_lt_mul h⟩ ⟨idx % v, Nat.mod_lt _ hv⟩))
      else encNat k
    else [])

theorem encWitMasks_length (k v : ℕ) (tbl : Fin v → Fin v → Finset (Fin k)) :
    (encWitMasks k v tbl).length = v * v * k := by
  unfold encWitMasks
  by_cases hv : 0 < v
  · have hlen : ∀ idx ∈ List.range (v * v),
        (if hv' : 0 < v then
          if h : idx < v * v then
            encMask k (fun t => decide (t ∈ tbl ⟨idx / v, Nat.div_lt_of_lt_mul h⟩ ⟨idx % v, Nat.mod_lt _ hv'⟩))
          else encNat k else []).length = k := by
      intro idx hi; rw [List.mem_range] at hi; rw [dif_pos hv, dif_pos hi, encMask_length]
    rw [List.length_flatMap, List.map_congr_left hlen, List.map_const', List.sum_replicate,
      List.length_range, smul_eq_mul]
  · have hv0 : v = 0 := by omega
    subst hv0; simp

theorem readWitMaskBits_spec {k v : ℕ} (tbl : Fin v → Fin v → Finset (Fin k)) (a b : Fin v) :
    readWitMaskBits (encNat k) (encNat v) (encWitMasks k v tbl) (encNat a.val) (encNat b.val) =
      encMask k (fun t => decide (t ∈ tbl a b)) := by
  unfold readWitMaskBits encWitMasks
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a)
  have hab : a.val * v + b.val < v * v := by nlinarith [a.isLt, b.isLt]
  have hidx : List.replicate ((encNat a.val).length * (encNat v).length) true ++ encNat b.val =
      encNat (a.val * v + b.val) := by
    simp only [DeterministicPhaseCorrectness.encNat_length]; exact encNat_add (a.val * v) b.val
  rw [hidx]
  rw [sliceAt_flatMap_const k _ (List.range (v * v))
    (fun idx hi => by rw [List.mem_range] at hi; rw [dif_pos hv, dif_pos hi, encMask_length])
    (a.val * v + b.val) (by rw [List.length_range]; exact hab)]
  rw [List.getElem_range, dif_pos hv, dif_pos hab]
  have hdiv : (a.val * v + b.val) / v = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hv, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  have hmod : (a.val * v + b.val) % v = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have ha : (⟨(a.val * v + b.val) / v, Nat.div_lt_of_lt_mul hab⟩ : Fin v) = a := Fin.ext hdiv
  have hb : (⟨(a.val * v + b.val) % v, Nat.mod_lt _ hv⟩ : Fin v) = b := Fin.ext hmod
  rw [ha, hb]

theorem setWitMaskBits_spec {k v : ℕ} (tbl : Fin v → Fin v → Finset (Fin k)) (a b : Fin v)
    (X : Finset (Fin k)) :
    setWitMaskBits (encNat k) (encNat v) (encWitMasks k v tbl) (encNat a.val) (encNat b.val)
      (encMask k (fun t => decide (t ∈ X))) =
      encWitMasks k v (fun x y => if x = a ∧ y = b then X else tbl x y) := by
  unfold setWitMaskBits
  dsimp only
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a)
  simp only [DeterministicPhaseCorrectness.encNat_length]
  change concatRows _ (encNat (v * v)) = _
  rw [BitPolyEdmondsCorrect.concatRows_eq_flatMap]
  unfold encWitMasks
  apply List.flatMap_congr
  intro idx hi
  rw [List.mem_range] at hi
  rw [dif_pos hv, dif_pos hi]
  have htgt : (List.replicate (a.val * v) true ++ encNat b.val) = encNat (a.val * v + b.val) :=
    encNat_add (a.val * v) b.val
  rw [htgt, unaryEq_encNat]
  let x : Fin v := ⟨idx / v, Nat.div_lt_of_lt_mul hi⟩
  let y : Fin v := ⟨idx % v, Nat.mod_lt _ hv⟩
  have hxy : x.val * v + y.val = idx := by
    have := Nat.div_add_mod idx v; dsimp only [x, y]; rw [Nat.mul_comm]; exact this
  by_cases heq : idx = a.val * v + b.val
  · have hxa : x = a := by
      ext; dsimp only [x]; rw [heq, Nat.mul_comm, Nat.mul_add_div hv, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hyb : y = b := by
      ext; dsimp only [y]; rw [heq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    change iteBits (if idx = a.val * v + b.val then [true] else []) _ _ =
      encMask k (fun t => decide (t ∈ if x = a ∧ y = b then X else tbl x y))
    rw [if_pos heq, hxa, hyb]; simp [iteBits, padFalse_encMask]
  · have hne : ¬ (x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩; exact heq hxy.symm
    change iteBits (if idx = a.val * v + b.val then [true] else []) _ _ =
      encMask k (fun t => decide (t ∈ if x = a ∧ y = b then X else tbl x y))
    rw [if_neg heq, if_neg hne]; dsimp only [iteBits]
    have hread := readWitMaskBits_spec tbl x y
    unfold readWitMaskBits encWitMasks at hread
    have hidx' : List.replicate ((encNat x.val).length * (encNat v).length) true ++ encNat y.val = encNat idx := by
      simp only [DeterministicPhaseCorrectness.encNat_length]
      change encNat (x.val * v) ++ encNat y.val = encNat idx
      rw [encNat_add, hxy]
    rw [hidx'] at hread
    exact hread

theorem findCrossWitnessBits_spec {k n : ℕ} (G : EdgeListGraph k n)
    (witValid : Fin (k + n) → Fin (k + n) → Bool)
    (witMasks : Fin (k + n) → Fin (k + n) → Finset (Fin k))
    (u v : Fin (k + n)) :
    let res := findCrossWitnessBits (encNat k) (encNat (k + n)) (encEdgeListAdj G)
      (encAdj (k + n) witValid) (encWitMasks k (k + n) witMasks) (encNat u.val) (encNat v.val)
    if ∃ a b : Fin (k + n), witValid a b = true ∧
        crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
          (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = true then
      ∃ a b : Fin (k + n), witValid a b = true ∧
        crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
          (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = true ∧
        res = packPair [true] (encMask k (fun t => decide (t ∈ witMasks a b)))
    else
      res = packPair [] [] := by
  dsimp only
  let pInner : Fin (k + n) → ℕ → Bool := fun a b =>
    if hb : b < k + n then
      witValid a ⟨b, hb⟩ && crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v)
        (finSumFinEquiv.symm a) (finSumFinEquiv.symm ⟨b, hb⟩)
    else false
  have hinner_eq : ∀ a : Fin (k + n),
      firstIdxAux (fun b_u =>
        boolAnd (adjGetBits (encNat (k + n)) (encAdj (k + n) witValid) (encNat a.val) b_u)
          (crossBoolBits (encNat (k + n)) (encEdgeListAdj G) (encNat u.val) (encNat v.val) (encNat a.val) b_u)) (encNat (k + n)) =
      match (List.range (k + n)).find? (pInner a) with
      | some b => packPair [true] (encNat b)
      | none => packPair [] [] := by
    intro a
    apply firstIdxAux_encNat
    intro b hb
    rw [adjGetBits_encAdj witValid a ⟨b, hb⟩, crossBoolBits_spec G u v a ⟨b, hb⟩]
    simp only [pInner, hb, ↓reduceDIte]
    cases witValid a ⟨b, hb⟩ <;>
    cases crossBool G (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) (finSumFinEquiv.symm a) (finSumFinEquiv.symm ⟨b, hb⟩) <;>
    simp [boolAnd]
  let pOuter : ℕ → Bool := fun a =>
    if ha : a < k + n then ((List.range (k + n)).find? (pInner ⟨a, ha⟩)).isSome else false
  have houter_eq :
      firstIdxAux (fun a_u =>
        unpackFst (firstIdxAux (fun b_u =>
          boolAnd (adjGetBits (encNat (k + n)) (encAdj (k + n) witValid) a_u b_u)
            (crossBoolBits (encNat (k + n)) (encEdgeListAdj G) (encNat u.val) (encNat v.val) a_u b_u)) (encNat (k + n)))) (encNat (k + n)) =
      match (List.range (k + n)).find? pOuter with
      | some a => packPair [true] (encNat a)
      | none => packPair [] [] := by
    apply firstIdxAux_encNat
    intro a ha
    rw [hinner_eq ⟨a, ha⟩]
    simp only [pOuter, ha, ↓reduceDIte]
    cases (List.range (k + n)).find? (pInner ⟨a, ha⟩) <;> simp [unpackFst_packPair]
  split_ifs with hex
  · obtain ⟨a0, b0, hw0, hc0⟩ := hex
    have hne : (List.range (k + n)).find? pOuter ≠ none := by
      intro hnone
      have hall := (range_find?_eq_none_iff (k + n) pOuter).mp hnone a0.val a0.isLt
      simp only [pOuter, a0.isLt, ↓reduceDIte, Fin.eta] at hall
      cases hf : (List.range (k + n)).find? (pInner a0) with
      | some _ => rw [hf] at hall; cases hall
      | none =>
        have h0 := (range_find?_eq_none_iff (k + n) (pInner a0)).mp hf b0.val b0.isLt
        simp [pInner, b0.isLt, Fin.eta, hw0, hc0] at h0
    cases hfa : (List.range (k + n)).find? pOuter with
    | none => exact absurd hfa hne
    | some ai =>
      obtain ⟨hai, hpa, _⟩ := (range_find?_eq_some_iff (k + n) pOuter ai).mp hfa
      simp only [pOuter, hai, ↓reduceDIte] at hpa
      cases hfb : (List.range (k + n)).find? (pInner ⟨ai, hai⟩) with
      | none => rw [hfb] at hpa; cases hpa
      | some bi =>
        obtain ⟨hbi, hpb, _⟩ := (range_find?_eq_some_iff (k + n) (pInner ⟨ai, hai⟩) bi).mp hfb
        simp only [pInner, hbi, ↓reduceDIte, Bool.and_eq_true] at hpb
        refine ⟨⟨ai, hai⟩, ⟨bi, hbi⟩, hpb.1, hpb.2, ?_⟩
        unfold findCrossWitnessBits; dsimp only
        erw [houter_eq]
        rw [hfa, unpackFst_packPair, unpackSnd_packPair]
        erw [hinner_eq ⟨ai, hai⟩]
        rw [hfb, unpackSnd_packPair]; dsimp only [iteBits]
        rw [readWitMaskBits_spec witMasks ⟨ai, hai⟩ ⟨bi, hbi⟩]
  · have hnone : (List.range (k + n)).find? pOuter = none := by
      rw [range_find?_eq_none_iff]
      intro ai hai
      simp only [pOuter, hai, ↓reduceDIte]
      cases hfb : (List.range (k + n)).find? (pInner ⟨ai, hai⟩) with
      | none => rfl
      | some bi =>
        exfalso
        obtain ⟨hbi, hpb, _⟩ := (range_find?_eq_some_iff (k + n) (pInner ⟨ai, hai⟩) bi).mp hfb
        simp only [pInner, hbi, ↓reduceDIte, Bool.and_eq_true] at hpb
        exact hex ⟨⟨ai, hai⟩, ⟨bi, hbi⟩, hpb.1, hpb.2⟩
    unfold findCrossWitnessBits; dsimp only
    erw [houter_eq]
    rw [hnone, unpackFst_packPair]; rfl

/-! ## 5. `completeStateBits_spec` -/

/-- `completeStateBits` produces an edge-maximal nonmatching supergraph `C` of `G` on `retained X`. -/
theorem completeStateBits_spec {k n : ℕ} (G : EdgeListGraph k n) (X : Finset (Fin k))
    (hbad : ¬ MatchingOn G.toGraph ((retainedVertices (n := n) X : Finset (Vertex k n)) : Set (Vertex k n))) :
    ∃ C : EdgeListGraph k n,
      completeStateBits (encNat k) (encNat n) (encEdgeListAdj G) (encMask k (fun t => decide (t ∈ X))) =
        encEdgeListAdj C ∧
      G.toGraph ≤ C.toGraph ∧
      ¬ MatchingOn C.toGraph ((retainedVertices (n := n) X : Finset (Vertex k n)) : Set (Vertex k n)) ∧
      ∀ a b : Vertex k n, a ≠ b → ¬ C.toGraph.Adj a b →
        MatchingOn (C.addEdge (a, b)).toGraph ((retainedVertices (n := n) X : Finset (Vertex k n)) : Set (Vertex k n)) := by
  set v := k + n
  let env := packPair (encNat k) (packPair (encNat n) (encMask k (fun t => decide (t ∈ X))))
  let S := retainedVertices (n := n) X
  have hunaryDiv_all : ∀ (a b : List Bool), ∀ c ∈ unaryDiv a b, c = true := by
    intro a b
    unfold unaryDiv
    cases b with
    | nil => intro c hc; cases hc
    | cons b0 bs =>
      let stp : List Bool → List Bool → List Bool := fun _ acc =>
        let next := true :: acc
        iteBits (unaryLe (List.replicate (next.length * (b0 :: bs).length) true) a) next acc
      have hfl : ∀ (cl : List Bool), ∀ c ∈ fixedLoop a [] stp cl, c = true := by
        intro cl; induction cl with
        | nil => intro c hc; exact absurd (List.mem_of_mem_take hc) (by simp)
        | cons _ cs ih =>
          intro c hc
          have hc' := List.mem_of_mem_take hc
          dsimp only [fixedLoop, stp] at hc'
          generalize unaryLe (List.replicate ((true :: fixedLoop a [] stp cs).length * (b0 :: bs).length) true) a = cond at hc'
          cases cond with
          | nil => exact ih c hc'
          | cons b _ =>
            cases b with
            | false => exact ih c hc'
            | true =>
              dsimp only [iteBits] at hc'
              rcases List.mem_cons.mp hc' with rfl | hc''
              · rfl
              · exact ih c hc''
      exact hfl a
  have hstep : ∀ (hv : 0 < v) (t : ℕ) (ht : t < v * v) (H : EdgeListGraph k n),
      ¬ MatchingOn H.toGraph (S : Set (Vertex k n)) →
      ∃ H' : EdgeListGraph k n,
        completeStateStepBits env (packPair (encNat t) (encEdgeListAdj H)) =
          packPair (encNat (t + 1)) (encEdgeListAdj H') ∧
        H.toGraph ≤ H'.toGraph ∧
        ¬ MatchingOn H'.toGraph (S : Set (Vertex k n)) ∧
        (let a := finSumFinEquiv.symm ⟨t / v, Nat.div_lt_of_lt_mul ht⟩
         let b := finSumFinEquiv.symm ⟨t % v, Nat.mod_lt _ hv⟩
         a ≠ b → ¬ H'.toGraph.Adj a b → MatchingOn (H'.addEdge (a, b)).toGraph (S : Set (Vertex k n))) := by
    intro hv t ht H hHbad
    let aF : Fin v := ⟨t / v, Nat.div_lt_of_lt_mul ht⟩
    let bF : Fin v := ⟨t % v, Nat.mod_lt _ hv⟩
    have hdiv : unaryDiv (encNat t) (encNat v) = encNat aF.val := by
      have hlen : (unaryDiv (encNat t) (encNat v)).length = aF.val := by
        rw [unaryDiv_length, DeterministicPhaseCorrectness.encNat_length, DeterministicPhaseCorrectness.encNat_length]
      apply List.ext_getElem (by rw [hlen, DeterministicPhaseCorrectness.encNat_length])
      intro idx h1 _; rw [hunaryDiv_all _ _ _ (List.getElem_mem h1)]; simp [encNat]
    have hmod : unarySub (encNat t) (List.replicate ((encNat aF.val).length * (encNat v).length) true) =
        encNat bF.val := by
      rw [DeterministicPhaseCorrectness.encNat_length, DeterministicPhaseCorrectness.encNat_length]
      change unarySub (encNat t) (encNat (aF.val * v)) = encNat bF.val
      rw [unarySub_encNat]
      congr 1; have hdm := Nat.div_add_mod t v; dsimp only [aF, bF]; rw [Nat.mul_comm] at hdm; omega
    unfold completeStateStepBits
    simp only [env, unpackFst_packPair, unpackSnd_packPair, encNat_add, retainedMaskBits_spec X]
    rw [show encNat (k + n) = encNat v from rfl, hdiv, hmod]
    rw [unaryEq_encNat, encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ aF bF, ← encNat_succ]
    by_cases hskip : aF.val = bF.val ∨ H.adjacent (finSumFinEquiv.symm aF) (finSumFinEquiv.symm bF) = true
    · have hcond : boolOr (if aF.val = bF.val then [true] else [])
          (if H.adjacent (finSumFinEquiv.symm aF) (finSumFinEquiv.symm bF) = true then [true] else []) = [true] := by
        rcases hskip with h1 | h2
        · simp [h1, boolOr]
        · by_cases h1 : aF.val = bF.val <;> simp [h1, h2, boolOr]
      rw [hcond]; dsimp only [iteBits]
      refine ⟨H, by rw [encEdgeListAdj_eq_encAdj], le_rfl, hHbad, fun hne hna => ?_⟩
      rcases hskip with h1 | h2
      · exact absurd (congrArg finSumFinEquiv.symm (Fin.ext h1)) hne
      · exact absurd ((EdgeListGraph.adjacent_eq_true H _ _).mp h2) hna
    · push_neg at hskip
      have hcond : boolOr (if aF.val = bF.val then [true] else [])
          (if H.adjacent (finSumFinEquiv.symm aF) (finSumFinEquiv.symm bF) = true then [true] else []) = [] := by
        simp [hskip.1, hskip.2, boolOr]
      rw [hcond]; dsimp only [iteBits]
      rw [← encEdgeListAdj_eq_encAdj, addEdgeAdjBits_spec H aF bF, edmondsActiveMatchingBits_spec]
      cases hm : edmondsOracle k n (H.addEdge (finSumFinEquiv.symm aF, finSumFinEquiv.symm bF)) S with
      | true =>
        have hM := (edmondsOracleFamily_correct k n (H.addEdge (finSumFinEquiv.symm aF, finSumFinEquiv.symm bF)) S).mp hm
        exact ⟨H, rfl, le_rfl, hHbad, fun _ _ => hM⟩
      | false =>
        have hnoM : ¬ MatchingOn (H.addEdge (finSumFinEquiv.symm aF, finSumFinEquiv.symm bF)).toGraph (S : Set (Vertex k n)) := by
          intro h; have h1 : edmondsOracle k n (H.addEdge (finSumFinEquiv.symm aF, finSumFinEquiv.symm bF)) S = true :=
            (edmondsOracleFamily_correct k n _ S).mpr h
          rw [hm] at h1; cases h1
        refine ⟨H.addEdge (finSumFinEquiv.symm aF, finSumFinEquiv.symm bF), rfl, H.le_addEdge _, hnoM, fun hne hna => ?_⟩
        exact absurd (H.addEdge_adj _ hne) hna
  -- Induction on `t ≤ v * v`
  have hind : ∀ t (htle : t ≤ v * v), ∃ H : EdgeListGraph k n,
      (completeStateStepBits env)^[t] (packPair (encNat 0) (encEdgeListAdj G)) =
        packPair (encNat t) (encEdgeListAdj H) ∧
      G.toGraph ≤ H.toGraph ∧
      ¬ MatchingOn H.toGraph (S : Set (Vertex k n)) ∧
      ∀ (hv : 0 < v) (idx : ℕ) (hidx : idx < t),
        let a := finSumFinEquiv.symm ⟨idx / v, Nat.div_lt_of_lt_mul (lt_of_lt_of_le hidx htle)⟩
        let b := finSumFinEquiv.symm ⟨idx % v, Nat.mod_lt _ hv⟩
        a ≠ b → ¬ H.toGraph.Adj a b → MatchingOn (H.addEdge (a, b)).toGraph (S : Set (Vertex k n)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨G, rfl, le_rfl, hbad, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro hlt
      have hv : 0 < v := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hlt; simp at hlt)
      obtain ⟨H, hst, hle, hHbad, hmax⟩ := ih (Nat.le_of_succ_le hlt)
      obtain ⟨H', hst', hle', hH'bad, hnew⟩ := hstep hv t (Nat.lt_of_succ_le hlt) H hHbad
      refine ⟨H', ?_, hle.trans hle', hH'bad, ?_⟩
      · rw [Function.iterate_succ_apply', hst, hst']
      · intro hv' idx hidx; dsimp only; intro hne hna
        by_cases heq : idx = t
        · subst heq; exact hnew hne hna
        · have hM := hmax hv' idx (by omega) hne (fun ha => hna (hle' ha))
          obtain ⟨f, hf, hfm⟩ := hM
          refine ⟨f, hf, fun z hz => ⟨?_, (hfm z hz).2⟩⟩
          have hsup : (H.addEdge (finSumFinEquiv.symm ⟨idx / v, Nat.div_lt_of_lt_mul (lt_of_lt_of_le hidx hlt)⟩,
              finSumFinEquiv.symm ⟨idx % v, Nat.mod_lt _ hv'⟩)).toGraph ≤
              (H'.addEdge (finSumFinEquiv.symm ⟨idx / v, Nat.div_lt_of_lt_mul (lt_of_lt_of_le hidx hlt)⟩,
              finSumFinEquiv.symm ⟨idx % v, Nat.mod_lt _ hv'⟩)).toGraph := by
            rw [EdgeListGraph.toGraph_addEdge, EdgeListGraph.toGraph_addEdge]
            exact sup_le_sup hle' le_rfl
          exact hsup (hfm z hz).1
  obtain ⟨C, hst, hle, hCbad, hmax⟩ := hind (v * v) le_rfl
  refine ⟨C, ?_, hle, hCbad, fun a b hne hna => ?_⟩
  · dsimp only [completeStateBits]
    rw [encNat_add, DeterministicPhaseCorrectness.encNat_length]
    change unpackSnd (iterBits completeStateStepBits (encNat (v * v)) env (packPair (encNat 0) (encEdgeListAdj G))) = _
    rw [iterBits_eq_iterate, hst, unpackSnd_packPair]
  · have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) (finSumFinEquiv a).isLt
    let aF := finSumFinEquiv a
    let bF := finSumFinEquiv b
    let idx := aF.val * v + bF.val
    have hidx : idx < v * v := by
      have ha1 : aF.val + 1 ≤ v := aF.isLt
      have hb1 : bF.val < v := bF.isLt
      dsimp only [idx]; nlinarith
    have hdiv : idx / v = aF.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_div hv, Nat.div_eq_of_lt bF.isLt, Nat.add_zero]
    have hmod : idx % v = bF.val := by
      dsimp only [idx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bF.isLt]
    have ha : finSumFinEquiv.symm ⟨idx / v, Nat.div_lt_of_lt_mul hidx⟩ = a := by
      have : (⟨idx / v, Nat.div_lt_of_lt_mul hidx⟩ : Fin v) = aF := Fin.ext hdiv
      rw [this]; exact Equiv.symm_apply_apply _ a
    have hb : finSumFinEquiv.symm ⟨idx % v, Nat.mod_lt _ hv⟩ = b := by
      have : (⟨idx % v, Nat.mod_lt _ hv⟩ : Fin v) = bF := Fin.ext hmod
      rw [this]; exact Equiv.symm_apply_apply _ b
    have hM := hmax hv idx hidx
    rw [ha, hb] at hM
    exact hM hne hna

/-! ## 6. `rootCandidateAtBits_spec` & `materializeRootBits_spec` -/

open Classical in
theorem rootCandidateAtBits_spec {k n : ℕ} (C : EdgeListGraph k n) (X : Finset (Fin k))
    (r : Fin (k + n)) :
    let S := retainedVertices (n := n) X
    let B := universalOn C S
    let D := blockAround C S B (finSumFinEquiv.symm r)
    rootCandidateAtBits (encNat k) (encNat n) (encEdgeListAdj C)
      (encMask k (fun t => decide (t ∈ X))) (encNat r.val) =
      packPair
        (if finSumFinEquiv.symm r ∈ D ∧ (D : Set (Vertex k n)) ⊆ retained ∅ ∧ Odd D.card ∧ D.card ≠ 1
         then [true] else [])
        (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ D))) := by
  classical
  dsimp only
  let v := k + n
  let S := retainedVertices (n := n) X
  let B := universalOn C S
  let D := blockAround C S B (finSumFinEquiv.symm r)
  have hbMask : buildRow (fun x_u =>
      let isUniv := boolAnd (nthBit (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ S))) x_u)
        (boolNot (unpackFst (firstIdxAux (fun y_u =>
          boolAnd (nthBit (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ S))) y_u)
            (boolAnd (boolNot (unaryEq x_u y_u)) (boolNot (adjGetBits (encNat v) (encEdgeListAdj C) x_u y_u)))) (encNat v))))
      match isUniv with | true :: _ => true | _ => false) (encNat v) =
      encMask v (fun x => decide (finSumFinEquiv.symm x ∈ B)) := by
    unfold encMask
    apply buildRow_congr
    intro x hx
    let pBad : ℕ → Bool := fun y =>
      if hy : y < v then
        decide (finSumFinEquiv.symm ⟨y, hy⟩ ∈ S) && decide (x ≠ y) &&
          !C.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩)
      else false
    have hfi : firstIdxAux (fun y_u =>
        boolAnd (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ S))) y_u)
          (boolAnd (boolNot (unaryEq (encNat x) y_u)) (boolNot (adjGetBits (encNat v) (encEdgeListAdj C) (encNat x) y_u)))) (encNat v) =
        match (List.range v).find? pBad with
        | some i => packPair [true] (encNat i)
        | none => packPair [] [] := by
      apply firstIdxAux_encNat
      intro y hy
      rw [nthBit_encMask _ ⟨y, hy⟩, unaryEq_encNat, encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ ⟨x, hx⟩ ⟨y, hy⟩]
      simp only [pBad, hy, ↓reduceDIte]
      by_cases h1 : finSumFinEquiv.symm ⟨y, hy⟩ ∈ S <;>
      by_cases h2 : x = y <;>
      cases h3 : C.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) <;>
      simp [h1, h2, h3, boolAnd, boolNot]
    change (match boolAnd (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ S))) (encNat x))
              (boolNot (unpackFst (firstIdxAux _ (encNat v)))) with
            | true :: _ => true | _ => false) = _
    rw [nthBit_encMask _ ⟨x, hx⟩]
    have hfi' : firstIdxAux (fun y_u =>
        boolAnd (nthBit (encMask v fun x => decide (finSumFinEquiv.symm x ∈ S)) y_u)
          (boolAnd (boolNot (unaryEq (encNat x) y_u))
            (boolNot (adjGetBits (encNat v) (encEdgeListAdj C) (encNat x) y_u)))) (encNat v) =
        match (List.range v).find? pBad with
        | some i => packPair [true] (encNat i)
        | none => packPair [] [] := hfi
    erw [hfi']
    simp only [DeterministicPhaseCorrectness.encNat_length, hx, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    conv_rhs => rw [decide_eq_true_eq, mem_universalOn]
    cases hf : (List.range v).find? pBad with
    | none =>
      rw [unpackFst_packPair]
      have hall := (range_find?_eq_none_iff v pBad).mp hf
      by_cases hxS : finSumFinEquiv.symm ⟨x, hx⟩ ∈ S
      · simp only [hxS, decide_true, ↓reduceIte, boolAnd, boolNot, true_and, true_iff]
        intro y hyS hne
        have hy := hall (finSumFinEquiv y).val (finSumFinEquiv y).isLt
        have hylt : (finSumFinEquiv y).val < v := (finSumFinEquiv y).isLt
        simp only [pBad, hylt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
          hyS, decide_true, Bool.true_and] at hy
        have hne' : x ≠ (finSumFinEquiv y).val := fun h => hne (by
          apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h)
        have hadj : C.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) y = true := by
          cases hc : C.adjacent (finSumFinEquiv.symm ⟨x, hx⟩) y
          · rw [hc] at hy; simp [hne'] at hy
          · rfl
        exact (EdgeListGraph.adjacent_eq_true C _ _).mp hadj
      · simp [hxS, decide_false, boolAnd, boolNot]
    | some yi =>
      rw [unpackFst_packPair]
      obtain ⟨hyi, hpy, _⟩ := (range_find?_eq_some_iff v pBad yi).mp hf
      simp only [pBad, hyi, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpy
      have hne : finSumFinEquiv.symm ⟨x, hx⟩ ≠ finSumFinEquiv.symm ⟨yi, hyi⟩ :=
        fun h => hpy.1.2 (congrArg Fin.val (finSumFinEquiv.symm.injective h))
      have hna : ¬ C.toGraph.Adj (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨yi, hyi⟩) := by
        rw [← EdgeListGraph.adjacent_eq_true, hpy.2]; simp
      by_cases hxS : finSumFinEquiv.symm ⟨x, hx⟩ ∈ S
      · simp only [hxS, decide_true, ↓reduceIte, boolAnd, boolNot, Bool.false_eq_true, false_iff]
        rintro ⟨_, hall⟩; exact hna (hall (finSumFinEquiv.symm ⟨yi, hyi⟩) hpy.1.1 hne)
      · simp [hxS, decide_false, boolAnd, boolNot]
  have hdMask : buildRow (fun y_u =>
      let inD := boolAnd (boolAnd (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ S))) y_u)
          (boolNot (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ B))) y_u)))
        (boolOr (unaryEq y_u (encNat r.val)) (adjGetBits (encNat v) (encEdgeListAdj C) (encNat r.val) y_u))
      match inD with | true :: _ => true | _ => false) (encNat v) =
      encMask v (fun y => decide (finSumFinEquiv.symm y ∈ D)) := by
    unfold encMask
    apply buildRow_congr
    intro y hy
    change (match boolAnd (boolAnd (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ S))) (encNat y))
              (boolNot (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ B))) (encNat y))))
            (boolOr (unaryEq (encNat y) (encNat r.val))
              (adjGetBits (encNat v) (encEdgeListAdj C) (encNat r.val) (encNat y))) with
            | true :: _ => true | _ => false) = _
    rw [nthBit_encMask _ ⟨y, hy⟩, nthBit_encMask _ ⟨y, hy⟩, unaryEq_encNat,
      encEdgeListAdj_eq_encAdj, adjGetBits_encAdj _ r ⟨y, hy⟩]
    simp only [DeterministicPhaseCorrectness.encNat_length, hy, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    have hbool : ∀ (a b c d : Bool),
        (match boolAnd (boolAnd (if a then [true] else []) (boolNot (if b then [true] else [])))
                (boolOr (if c then [true] else []) (if d then [true] else [])) with
         | true :: _ => true | _ => false) = (a && !b && (c || d)) := by decide
    have h1 := hbool (decide (finSumFinEquiv.symm ⟨y, hy⟩ ∈ S)) (decide (finSumFinEquiv.symm ⟨y, hy⟩ ∈ B))
      (decide (y = r.val)) (C.adjacent (finSumFinEquiv.symm r) (finSumFinEquiv.symm ⟨y, hy⟩))
    simp only [decide_eq_true_eq] at h1 ⊢
    rw [h1]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, D, blockAround, Finset.mem_filter, Finset.mem_sdiff,
      EdgeListGraph.adjacent_eq_true]
    have hyeq : finSumFinEquiv.symm ⟨y, hy⟩ = finSumFinEquiv.symm r ↔ y = r.val := by simp [Fin.ext_iff]
    rw [hyeq]
  have hdCard : countTrue (encMask v (fun y => decide (finSumFinEquiv.symm y ∈ D))) = encNat D.card := by
    classical
    have h := countTrue_encMask_finset (Finset.univ.filter (fun y : Fin v => finSumFinEquiv.symm y ∈ D))
    have hcard : (Finset.univ.filter (fun y : Fin v => finSumFinEquiv.symm y ∈ D)).card = D.card := by
      have heq : Finset.univ.filter (fun y : Fin v => finSumFinEquiv.symm y ∈ D) = D.map finSumFinEquiv.toEmbedding := by
        ext y; simp
      rw [heq, Finset.card_map]
    rw [hcard] at h
    convert h using 2
    unfold encMask; apply buildRow_congr; intro y hy; simp [hy]
  have hhasTerm : unpackFst (firstIdxAux (fun t_u =>
      nthBit (encMask v (fun y => decide (finSumFinEquiv.symm y ∈ D))) t_u) (encNat k)) =
      if (D : Set (Vertex k n)) ⊆ retained ∅ then [] else [true] := by
    let pT : ℕ → Bool := fun t =>
      if ht : t < k then decide ((Sum.inl ⟨t, ht⟩ : Vertex k n) ∈ D) else false
    have hfi : firstIdxAux (fun t_u =>
        nthBit (encMask v (fun y => decide (finSumFinEquiv.symm y ∈ D))) t_u) (encNat k) =
        match (List.range k).find? pT with
        | some i => packPair [true] (encNat i)
        | none => packPair [] [] := by
      apply firstIdxAux_encNat
      intro t ht
      rw [nthBit_encMask _ ⟨t, by omega⟩]
      have hsym : finSumFinEquiv.symm (⟨t, by omega⟩ : Fin v) = Sum.inl ⟨t, ht⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
      rw [hsym]; simp only [pT, ht, ↓reduceDIte]
      by_cases hm : (Sum.inl ⟨t, ht⟩ : Vertex k n) ∈ D <;> simp [hm]
    rw [hfi]
    cases hf : (List.range k).find? pT with
    | none =>
      rw [unpackFst_packPair]
      have hsub : (D : Set (Vertex k n)) ⊆ retained ∅ := by
        intro w hw
        cases w with
        | inr i => simp [retained]
        | inl t =>
          have h0 := (range_find?_eq_none_iff k pT).mp hf t.val t.isLt
          simp [pT, t.isLt] at h0
          exact absurd hw h0
      rw [if_pos hsub]
    | some ti =>
      rw [unpackFst_packPair]
      obtain ⟨hti, hpt, _⟩ := (range_find?_eq_some_iff k pT ti).mp hf
      simp only [pT, hti, ↓reduceDIte, decide_eq_true_eq] at hpt
      have hnsub : ¬ (D : Set (Vertex k n)) ⊆ retained ∅ := by
        intro hsub; have := hsub hpt; simpa [retained] using this
      rw [if_neg hnsub]
  have hodd : unaryIsOddBits (encNat D.card) = if Odd D.card then [true] else [] := by
    have hlen : ∀ m, unaryIsOddBits (encNat m) = if m % 2 = 1 then [true] else [] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        unfold unaryIsOddBits at ih ⊢
        rw [encNat_succ]
        change boolNot (recBits (fun _ => []) (fun w => boolNot (w 1)) (fun w => boolNot (w 1)) (encNat m) Fin.elim0) = _
        rw [ih]
        by_cases hm : m % 2 = 1 <;> simp [hm, boolNot] <;> omega
    rw [hlen D.card]
    by_cases ho : Odd D.card
    · rw [if_pos ho, if_pos (Nat.odd_iff.mp ho)]
    · rw [if_neg ho, if_neg (fun h => ho (Nat.odd_iff.mpr h))]
  unfold rootCandidateAtBits
  dsimp only
  simp only [encNat_add, retainedMaskBits_spec X]
  change packPair _ _ = _
  have hbMask' : buildRow (fun x_u =>
      match boolAnd (nthBit (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ S))) x_u)
        (boolNot (unpackFst (firstIdxAux (fun y_u =>
          boolAnd (nthBit (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ S))) y_u)
            (boolAnd (boolNot (unaryEq x_u y_u)) (boolNot (adjGetBits (encNat (k + n)) (encEdgeListAdj C) x_u y_u)))) (encNat (k + n))))) with
      | true :: _ => true | _ => false) (encNat (k + n)) =
      encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ B)) := hbMask
  have hdMask' : buildRow (fun y_u =>
      match boolAnd (boolAnd (nthBit (encMask (k + n) (fun z => decide (finSumFinEquiv.symm z ∈ S))) y_u)
          (boolNot (nthBit (encMask (k + n) (fun z => decide (finSumFinEquiv.symm z ∈ B))) y_u)))
        (boolOr (unaryEq y_u (encNat r.val)) (adjGetBits (encNat (k + n)) (encEdgeListAdj C) (encNat r.val) y_u)) with
      | true :: _ => true | _ => false) (encNat (k + n)) =
      encMask (k + n) (fun y => decide (finSumFinEquiv.symm y ∈ D)) := hdMask
  erw [hbMask']
  erw [hdMask']
  have h1eq : unaryEq (encNat D.card) [true] = if D.card = 1 then [true] else [] := unaryEq_encNat D.card 1
  rw [hdCard, hhasTerm, hodd, nthBit_encMask _ r, h1eq]
  congr 1
  by_cases h1 : finSumFinEquiv.symm r ∈ D <;>
  by_cases h2 : (D : Set (Vertex k n)) ⊆ retained ∅ <;>
  by_cases h3 : Odd D.card <;>
  by_cases h4 : D.card = 1 <;>
  simp [h1, h2, h3, h4, D, S, B, boolAnd, boolNot, decide_eq_true_eq]

theorem materializeRootBits_spec {k n : ℕ} (G : EdgeListGraph k n)
    (D : Finset (Vertex k n)) (r : Fin (k + n))
    (hD : (D : Set (Vertex k n)) ⊆ retained ∅) :
    materializeRootBits (encNat k) (encNat n) (encEdgeListAdj G)
      (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ D))) (encNat r.val) =
      packPair (encNat (rootKeep D (finSumFinEquiv.symm r)).card)
        (encEdgeListAdj (materializeRoot (edmondsOracle k n) G D (finSumFinEquiv.symm r))) := by
  let v := k + n
  let rv := finSumFinEquiv.symm r
  let neigh := rootNeighbors (edmondsOracle k n) G D
  let keep := rootKeep D rv
  have hneighMask : buildRow (fun y_u =>
      let isN := boolAnd (boolNot (nthBit (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ D))) y_u))
        (edmondsActiveMatchingBits (encNat v) (encEdgeListAdj G)
          (maskWithBit (encNat v) (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ D))) y_u))
      match isN with | true :: _ => true | _ => false) (encNat v) =
      encMask v (fun y => decide (finSumFinEquiv.symm y ∈ neigh)) := by
    unfold encMask
    apply buildRow_congr
    intro y hy
    change (match boolAnd (boolNot (nthBit (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ D))) (encNat y)))
              (edmondsActiveMatchingBits (encNat v) (encEdgeListAdj G)
                (maskWithBit (encNat v) (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ D))) (encNat y))) with
            | true :: _ => true | _ => false) = _
    rw [nthBit_encMask _ ⟨y, hy⟩, maskWithBit_encMask _ ⟨y, hy⟩]
    have hmask : encMask v (fun x => if x = ⟨y, hy⟩ then true else decide (finSumFinEquiv.symm x ∈ D)) =
        encMask v (fun x => decide (finSumFinEquiv.symm x ∈ insert (finSumFinEquiv.symm ⟨y, hy⟩) D)) := by
      unfold encMask; apply buildRow_congr; intro z hz
      simp only [DeterministicPhaseCorrectness.encNat_length, hz, ↓reduceDIte]
      by_cases hzy : (⟨z, hz⟩ : Fin v) = ⟨y, hy⟩
      · rw [hzy]; simp [Finset.mem_insert]
      · simp [hzy, Finset.mem_insert]
    erw [hmask]
    rw [edmondsActiveMatchingBits_spec G (insert (finSumFinEquiv.symm ⟨y, hy⟩) D)]
    simp only [DeterministicPhaseCorrectness.encNat_length, hy, ↓reduceDIte]
    apply Bool.eq_iff_iff.mpr
    have hins : (D : Set (Vertex k n)) ∪ {finSumFinEquiv.symm ⟨y, hy⟩} =
        ((insert (finSumFinEquiv.symm ⟨y, hy⟩) D : Finset (Vertex k n)) : Set (Vertex k n)) := by ext z; simp [or_comm]
    conv_rhs =>
      rw [decide_eq_true_eq, mem_rootNeighbors (edmondsOracle k n) (edmondsOracleFamily_correct k n) G D,
        hins, ← edmondsOracleFamily_correct k n G (insert (finSumFinEquiv.symm ⟨y, hy⟩) D)]
    change _ ↔ finSumFinEquiv.symm ⟨y, hy⟩ ∉ D ∧ edmondsOracle k n G (insert (finSumFinEquiv.symm ⟨y, hy⟩) D) = true
    by_cases h1 : finSumFinEquiv.symm ⟨y, hy⟩ ∈ D <;>
    cases h2 : edmondsOracle k n G (insert (finSumFinEquiv.symm ⟨y, hy⟩) D) <;>
    simp [h1, h2, boolAnd, boolNot]
  let pKeep : Fin v → Bool := fun x => decide (finSumFinEquiv.symm x ∉ D ∨ x = r)
  have hkeepMask : buildRow (fun x_u =>
      match boolOr (boolNot (nthBit (encMask v (fun x => decide (finSumFinEquiv.symm x ∈ D))) x_u))
              (unaryEq x_u (encNat r.val)) with
      | true :: _ => true | _ => false) (encNat v) = encMask v pKeep := by
    unfold encMask
    apply buildRow_congr
    intro x hx
    change (match boolOr (boolNot (nthBit (encMask v (fun z => decide (finSumFinEquiv.symm z ∈ D))) (encNat x)))
              (unaryEq (encNat x) (encNat r.val)) with
            | true :: _ => true | _ => false) = _
    rw [nthBit_encMask _ ⟨x, hx⟩, unaryEq_encNat]
    simp only [DeterministicPhaseCorrectness.encNat_length, hx, ↓reduceDIte, pKeep]
    have hbool : ∀ (a b : Bool),
        (match boolOr (boolNot (if a then [true] else [])) (if b then [true] else []) with
         | true :: _ => true | _ => false) = (!a || b) := by decide
    have h1 := hbool (decide (finSumFinEquiv.symm ⟨x, hx⟩ ∈ D)) (decide (x = r.val))
    simp only [decide_eq_true_eq] at h1 ⊢
    rw [h1]; apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
  have hsplit : (List.finRange v).filter pKeep =
      (List.finRange k).map (Fin.castAdd n) ++
      ((List.finRange n).filter (fun i => decide (i ∈ keep))).map (Fin.natAdd k) := by
    have hfr : List.finRange v =
        (List.finRange k).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd k) := by
      apply List.ext_getElem (by simp [v])
      intro idx h1 h2
      rw [List.getElem_finRange]
      by_cases hlt : idx < k
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; ext; simp
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
        ext; simp; omega
    rw [hfr, List.filter_append, List.filter_map, List.filter_map]
    congr 1
    · have : (List.finRange k).filter (pKeep ∘ Fin.castAdd n) = List.finRange k :=
        List.filter_eq_self.mpr (fun t _ => by
          simp only [Function.comp_apply, pKeep, decide_eq_true_eq]
          left; intro hm
          have hsym : finSumFinEquiv.symm (Fin.castAdd n t) = Sum.inl t := by
            apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
          rw [hsym] at hm
          have := hD hm; simpa [retained] using this)
      rw [this]
    · congr 1; apply List.filter_congr
      intro i _
      simp only [Function.comp_apply, pKeep, keep, rootKeep, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsym : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; ext; simp [finSumFinEquiv]
      rw [hsym]
      have heq : Fin.natAdd k i = r ↔ Sum.inr i = rv := by
        rw [← hsym]; exact ⟨fun h => congrArg finSumFinEquiv.symm h, fun h => finSumFinEquiv.symm.injective h⟩
      simp [heq]
  have hfilt_len : ((List.finRange v).filter pKeep).length = k + keep.card := by
    rw [hsplit, List.length_append, List.length_map, List.length_map, List.length_finRange,
      filter_finRange_length_eq_card]
  have hfilt_get : ∀ (x : Fin (k + keep.card)),
      (((List.finRange v).filter pKeep)[x.val]'(by rw [hfilt_len]; exact x.isLt)).val =
        (finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm x))).val := by
    intro x
    have hlenK : ((List.finRange k).map (Fin.castAdd n)).length = k := by simp
    by_cases hx : x.val < k
    · have hsym : finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]
      rw [hsym]
      have hlhs : ((List.finRange v).filter pKeep)[x.val]'(by rw [hfilt_len]; exact x.isLt) =
          Fin.castAdd n ⟨x.val, hx⟩ := by
        have h1 : (((List.finRange k).map (Fin.castAdd n) ++
            ((List.finRange n).filter (fun i => decide (i ∈ keep))).map (Fin.natAdd k))[x.val]'(by rw [← hsplit, hfilt_len]; exact x.isLt)) =
            Fin.castAdd n ⟨x.val, hx⟩ := by
          rw [List.getElem_append_left (by rw [hlenK]; exact hx), List.getElem_map, List.getElem_finRange]; rfl
        exact (List.getElem_of_eq hsplit _).trans h1
      rw [hlhs]; rfl
    · have hsym : finSumFinEquiv.symm x = Sum.inr ⟨x.val - k, by omega⟩ := by
        apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; simp [finSumFinEquiv]; omega
      rw [hsym]
      have hlhs : ((List.finRange v).filter pKeep)[x.val]'(by rw [hfilt_len]; exact x.isLt) =
          Fin.natAdd k (((List.finRange n).filter (fun i => decide (i ∈ keep)))[x.val - k]'(by rw [filter_finRange_length_eq_card]; omega)) := by
        have h1 : (((List.finRange k).map (Fin.castAdd n) ++
            ((List.finRange n).filter (fun i => decide (i ∈ keep))).map (Fin.natAdd k))[x.val]'(by rw [← hsplit, hfilt_len]; exact x.isLt)) =
            Fin.natAdd k (((List.finRange n).filter (fun i => decide (i ∈ keep)))[x.val - k]'(by rw [filter_finRange_length_eq_card]; omega)) := by
          rw [List.getElem_append_right (by rw [hlenK]; omega)]
          simp only [hlenK, List.getElem_map]
        exact (List.getElem_of_eq hsplit _).trans h1
      rw [hlhs, Fin.val_natAdd, filter_finRange_getElem_eq_orderIso_apply keep ⟨x.val - k, by omega⟩]
      rfl
  unfold materializeRootBits; dsimp only
  simp only [encNat_add]
  have hneighMask' : buildRow (fun y_u =>
      match boolAnd (boolNot (nthBit (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ D))) y_u))
        (edmondsActiveMatchingBits (encNat (k + n)) (encEdgeListAdj G)
          (maskWithBit (encNat (k + n)) (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ D))) y_u)) with
      | true :: _ => true | _ => false) (encNat (k + n)) =
      encMask (k + n) (fun y => decide (finSumFinEquiv.symm y ∈ neigh)) := hneighMask
  have hkeepMask' : buildRow (fun x_u =>
      match boolOr (boolNot (nthBit (encMask (k + n) (fun x => decide (finSumFinEquiv.symm x ∈ D))) x_u))
        (unaryEq x_u (encNat r.val)) with
      | true :: _ => true | _ => false) (encNat (k + n)) = encMask (k + n) pKeep := hkeepMask
  erw [hneighMask']
  erw [hkeepMask']
  rw [countTrue_encMask_eq_filter_length pKeep, hfilt_len, unarySub_encNat, Nat.add_sub_cancel_left]
  congr 1
  rw [encEdgeListAdj_eq_encAdj]
  unfold encAdj
  apply concatRows_congr
  intro x hx
  apply buildRow_congr
  intro y hy
  dsimp only
  rw [readPaddedIdx_filterConcat pKeep x (by rw [hfilt_len]; exact hx),
    readPaddedIdx_filterConcat pKeep y (by rw [hfilt_len]; exact hy),
    hfilt_get ⟨x, hx⟩, hfilt_get ⟨y, hy⟩]
  let xiF := finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩))
  let yjF := finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩))
  rw [unaryEq_encNat, unaryEq_encNat, unaryEq_encNat,
    nthBit_encMask _ yjF, nthBit_encMask _ xiF]
  erw [adjGetBits_encAdj (fun a b => G.adjacent (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)) xiF yjF]
  simp only [DeterministicPhaseCorrectness.encNat_length, hx, hy, ↓reduceDIte, xiF, yjF, Equiv.symm_apply_apply]
  -- Match `materializeRoot`'s `rootAdjacency`
  have hadj : (materializeRoot (edmondsOracle k n) G D rv).adjacent
      (finSumFinEquiv.symm ⟨x, hx⟩) (finSumFinEquiv.symm ⟨y, hy⟩) =
      rootAdjacency G rv neigh (keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩))
        (keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩)) := by
    apply Bool.eq_iff_iff.mpr
    rw [EdgeListGraph.adjacent_eq_true, materializeRoot, fromAdjacency_adj]
    have hsym : ∀ a b, rootAdjacency G rv neigh a b = rootAdjacency G rv neigh b a := by
      intro a b; unfold rootAdjacency
      by_cases h1 : a = b
      · subst h1; simp
      · by_cases h2 : a = rv <;> by_cases h3 : b = rv
        · subst h2 h3; exact absurd rfl h1
        · rw [h2] at h1 ⊢; simp [h1, Ne.symm h1]
        · rw [h3] at h1 ⊢; simp [h1, Ne.symm h1]
        · simp only [h1, Ne.symm h1, h2, h3, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          rw [EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rw [hsym]; exact h
    · intro h
      refine ⟨fun he => by rw [he] at h; simp [rootAdjacency] at h, Or.inl h⟩
  rw [dif_pos hx, dif_pos hy]
  erw [hadj]
  unfold rootAdjacency
  have h1 : (finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩))).val =
      (finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩))).val ↔
      keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) = keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩) := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have h2 : (finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩))).val = r.val ↔
      keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) = rv := by
    constructor
    · intro h; apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
    · intro h; rw [h, Equiv.apply_symm_apply]
  have h3 : (finSumFinEquiv (keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩))).val = r.val ↔
      keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩) = rv := by
    constructor
    · intro h; apply finSumFinEquiv.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
    · intro h; rw [h, Equiv.apply_symm_apply]
  by_cases hxy : x = y
  · subst hxy
    have c1 : keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) = keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) := rfl
    simp [h1.mpr c1, iteBits]
  · have hbeq : ((⟨x, hx⟩ : Fin (k + keep.card)) == ⟨y, hy⟩) = false := by simp [Fin.ext_iff, hxy]
    have c1 : keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) ≠ keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩) := by
      intro h; apply hxy
      have hinj : Function.Injective (keepMap k keep) := by
        intro a b hab; unfold keepMap at hab
        exact (keepEquiv k keep).injective ((keptEmbedding keep).injective hab)
      exact congrArg Fin.val (finSumFinEquiv.symm.injective (hinj h))
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, h1.not.mpr c1, c1, iteBits]
    by_cases c2 : keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) = rv
    · simp only [h2.mpr c2, c2, ↓reduceIte, iteBits]
      by_cases hm : keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩) ∈ neigh <;> simp [hm, neigh, rv, decide_true, decide_false]
    · simp only [h2.not.mpr c2, c2, ↓reduceIte, iteBits]
      by_cases c3 : keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩) = rv
      · simp only [h3.mpr c3, c3, ↓reduceIte, iteBits]
        by_cases hm : keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩) ∈ neigh <;> simp [hm, neigh, rv, decide_true, decide_false]
      · simp only [h3.not.mpr c3, c3, ↓reduceIte, iteBits]
        cases G.adjacent (keepMap k keep (finSumFinEquiv.symm ⟨x, hx⟩))
          (keepMap k keep (finSumFinEquiv.symm ⟨y, hy⟩)) <;> rfl

end DeterministicSearchCorrectness
end MMN.RandomizedQuartic
