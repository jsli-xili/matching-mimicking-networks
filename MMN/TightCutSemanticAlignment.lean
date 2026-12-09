/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.TightCutSearchEncoding
import MMN.BitPolyAlignKit

/-! # Semantic alignment: Tight-cut search and cut contraction

Proves exact semantic equivalence between `evalTightCutQueryBits`, `findTightCutBits`,
and `contractReturnedCutBits` and their specification counterparts.
-/

namespace MMN.RandomizedQuartic
namespace TightCutSemanticAlignment

open scoped BigOperators
open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyCutSolver BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding
open WeightRecoveryAlignment TightCutSearchEncoding BitPolyAlignKit

/-! ## 1. `evalTightCutQueryBits_spec` and `findTightCutBits_spec` -/

private theorem quotientCap_total_eq {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (w : Vertex k n → Vertex k n → ℕ) (q : CutSearch.Query p) :
    let e := CutSearch.nodeEquiv p
    let C := CutSearch.quotientCapacity q (CutSearch.pairedCapacity pair w)
    ∑ x : Fin (p + 2), ∑ y : Fin (p + 2), C (e.symm x) (e.symm y) =
      ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, CutSearch.pairedCapacity pair w u v := by
  intro e C
  rw [Fintype.sum_equiv e.symm _ (fun x => ∑ y : CutSearch.Node p, C x y)
    (fun x => Fintype.sum_equiv e.symm _ (fun y => C (e.symm x) y) (fun _ => rfl))]
  dsimp only [C]; unfold CutSearch.quotientCapacity
  have h1 : ∀ x : CutSearch.Node p,
      (∑ y : CutSearch.Node p, ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
        if CutSearch.label q u = x ∧ CutSearch.label q v = y then CutSearch.pairedCapacity pair w u v else 0) =
      ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
        if CutSearch.label q u = x then CutSearch.pairedCapacity pair w u v else 0 := by
    intro x
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : CutSearch.label q u = x
    · rw [Finset.sum_eq_single (CutSearch.label q v)]
      · simp [hu]
      · intro y _ hy; simp [hu, Ne.symm hy]
      · simp
    · simp [hu]
  simp_rw [h1]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (CutSearch.label q u)]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

private theorem evalTightCutQueryBits_spec {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (f : EdgeLabel k n → ℕ) (q : CutSearch.Query p) (thresh : ℕ)
    (k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat qCross qOrient qInside : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hw : 2 ≤ w_u.length)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (hexp : ExpMatRep f (k_u ++ n_u) s1_u expMat)
    (hcr : qCross.length = q.crossing.val)
    (hori : qOrient = if q.orientation then [true] else [])
    (hins : qInside.length = q.inside.val)
    (hthresh_s : signedBitsVal thresh_s = (thresh : ℤ))
    (hbound : 2 * (∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
      CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v) + 2 < 2 ^ w_u.length)
    (hfuel : 1 + (∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
      CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v) ≤ fuel_u.length) :
    let cap := CutSearch.pairedCapacity pair (exponentEdgeWeights f)
    let ev := evalTightCutQueryBits k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat qCross qOrient qInside
    ∃ A : CutSearch.Node p → Bool,
      CutSearch.solveQuery q cap = some A ∧
      unpackFst ev = (if CutSearch.cutWeight (CutSearch.quotientCapacity q cap) A < thresh then []
        else if CutSearch.cutWeight (CutSearch.quotientCapacity q cap) A = thresh then [true]
        else [true, true]) ∧
      ∀ (x : CutSearch.Node p) (x_u : List Bool), x_u.length = (CutSearch.nodeEquiv p x).val →
        nthBit (unpackSnd ev) x_u = if A x then [true] else [] := by
  intro cap ev
  let e := CutSearch.nodeEquiv p
  let C := CutSearch.quotientCapacity q cap
  let c' : Fin (p + 2) → Fin (p + 2) → ℕ := fun x y => C (e.symm x) (e.symm y)
  have htot : ∑ x : Fin (p + 2), ∑ y : Fin (p + 2), c' x y =
      ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, cap u v :=
    quotientCap_total_eq pair (exponentEdgeWeights f) q
  have hcap_rep := buildQuotientCapMatBits_rep pair f q k_u n_u p_u s1_u w_u pairF pairT expMat
    qCross qOrient qInside hk hn hpair hexp hcr hori hins (by omega)
  have hrow_le : ∑ y : Fin (p + 2), c' (e CutSearch.source) y ≤ ∑ x : Fin (p + 2), ∑ y : Fin (p + 2), c' x y :=
    Finset.single_le_sum (f := fun x : Fin (p + 2) => ∑ y : Fin (p + 2), c' x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨a, ha_sol, hok_bits, hreach_bits⟩ :=
    solveCutBits_spec c' (e CutSearch.source) (e CutSearch.sink)
      (by simp [e, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.source, CutSearch.sink])
      (true :: true :: p_u) w_u
      (buildQuotientCapMatBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside)
      [] [true] fuel_u (by simp [hpair.2.1])
      (by simp [e, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.source])
      (by simp [e, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.sink])
      hw hcap_rep (by rw [htot]; exact hbound) (by dsimp only [cap] at htot; rw [htot] at hrow_le; omega)
  refine ⟨a.side.get ∘ e, ?_, ?_, fun x x_u hx => by
    dsimp only [ev]; unfold evalTightCutQueryBits; rw [unpackSnd_packPair]; exact hreach_bits (e x) x_u hx⟩
  · unfold CutSearch.solveQuery
    change (CutSearch.solveCut c' (e CutSearch.source) (e CutSearch.sink)).map _ = _
    rw [ha_sol]; rfl
  · dsimp only [ev]; unfold evalTightCutQueryBits; dsimp only
    rw [unpackFst_packPair, hok_bits, boolNot_true_cons, iteBits_false]
    have hcw := cutWeightBits_val c' a.side.get (true :: true :: p_u) w_u
      (buildQuotientCapMatBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside)
      (unpackSnd (solveCutBits (true :: true :: p_u) w_u _ [] [true] fuel_u))
      (by simp [hpair.2.1]) hcap_rep hreach_bits (by rw [htot]; dsimp only [cap]; omega)
    rw [signedLtBits_eq, signedEqBits_eq, hcw, CutSearch.cutWeight_reindex e C a.side.get, hthresh_s]
    simp only [Int.ofNat_lt, Int.ofNat_inj, iteBits_ite]; split_ifs <;> rfl

private theorem pairedCap_total_bound {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (f : EdgeLabel k n → ℕ) (B : ℕ) (hf : ∀ e, f e ≤ B) :
    ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
      CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v ≤
        (k + (p + p)) * (k + (p + p)) * (B + 1) := by
  have hcard : Fintype.card (CutSearch.Vertex k p) = k + (p + p) := by
    simpa using Fintype.card_congr (pvEquiv k p)
  have hcell : ∀ u v : CutSearch.Vertex k p,
      CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v ≤ B + 1 := by
    intro u v; unfold CutSearch.pairedCapacity exponentEdgeWeights
    have := hf s(CutSearch.pairedVertexEquiv pair u, CutSearch.pairedVertexEquiv pair v)
    cases u with
    | inl _ => change _ + 0 ≤ B + 1; omega
    | inr jb => rcases jb with ⟨j, b⟩; change _ + (if v = Sum.inr (j, !b) then 1 else 0) ≤ B + 1; split_ifs <;> omega
  calc ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
        CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v
      ≤ ∑ _u : CutSearch.Vertex k p, ∑ _v : CutSearch.Vertex k p, (B + 1) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hcell u v
    _ = (k + (p + p)) * (k + (p + p)) * (B + 1) := by simp [hcard]; ring

/-- Decode a slot index `idx < 2 * p * p` into `(i, orient, j)`. -/
private def slotToQuery {p : ℕ} (idx : ℕ) (hidx : idx < 2 * p * p) : CutSearch.Query p :=
  have hp : 0 < p := by cases p with | zero => simp at hidx | succ _ => exact Nat.succ_pos _
  have hqDiv_lt : idx / p < 2 * p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm p (2 * p)])
  ⟨⟨(idx / p) / 2, by omega⟩, decide (2 * ((idx / p) / 2) < idx / p), ⟨idx % p, Nat.mod_lt idx hp⟩⟩

private theorem finRange_mul_eq (a b : ℕ) :
    List.finRange (a * b) = (List.finRange a).flatMap (fun i =>
      (List.finRange b).map (fun j => ⟨i.val * b + j.val, by
        have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
        rw [Nat.succ_mul] at h1; omega⟩)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
    apply List.ext_getElem
    · simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]; ring
    · intro m hm1 hm2
      rw [List.getElem_finRange]
      have hlen_left : ((List.finRange a).flatMap (fun x : Fin a =>
          (List.finRange b).map (fun j : Fin b => (⟨x.val * b + j.val, by have h1 : (x.val + 1) * b ≤ (a + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ_of_le x.isLt); rw [Nat.succ_mul] at h1; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h1⟩ : Fin ((a + 1) * b))))).length = a * b := by
        rw [List.length_flatMap]; simp [List.sum_replicate, smul_eq_mul]
      by_cases hlt : m < a * b
      · rw [List.getElem_append_left (by rw [hlen_left]; exact hlt)]
        have hmap : (List.finRange a).flatMap (fun x : Fin a =>
            (List.finRange b).map (fun j : Fin b => (⟨x.val * b + j.val, by have h1 : (x.val + 1) * b ≤ (a + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ_of_le x.isLt); rw [Nat.succ_mul] at h1; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h1⟩ : Fin ((a + 1) * b)))) =
            (List.finRange (a * b)).map (Fin.castLE (Nat.mul_le_mul_right b (Nat.le_succ a))) := by
          rw [ih, List.map_flatMap]
          refine List.flatMap_congr fun i _ => ?_
          rw [List.map_map]; rfl
        have hopt := congrArg (fun l => l[m]?) hmap
        rw [List.getElem?_eq_getElem (by rw [hlen_left]; exact hlt), List.getElem?_eq_getElem (by simp [hlt])] at hopt
        have := Option.some.inj hopt
        rw [this]; simp
      · rw [List.getElem_append_right (by rw [hlen_left]; omega)]
        simp [hlen_left, Fin.ext_iff]; omega

private theorem queries_eq_filterMap_finRange (p : ℕ) :
    CutSearch.queries p =
      (List.finRange (2 * p * p)).filterMap (fun idx =>
        let q := slotToQuery idx.val idx.isLt
        if q.inside != q.crossing then some q else none) := by
  have h2 : List.finRange (2 * p) = (List.finRange p).flatMap (fun i =>
      ([false, true] : List Bool).map (fun b =>
        ⟨2 * i.val + if b then 1 else 0, by have := i.isLt; cases b <;> simp <;> omega⟩)) := by
    have hmul := finRange_mul_eq p 2
    have hcomm : p * 2 = 2 * p := Nat.mul_comm p 2
    have h2l : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    apply List.ext_getElem
    · rw [List.length_finRange, List.length_flatMap]; simp [List.sum_replicate]; omega
    · intro m hm1 hm2
      rw [List.getElem_finRange]
      have hcast : (List.finRange p).flatMap (fun i =>
          ([false, true] : List Bool).map (fun b =>
            (⟨2 * i.val + if b then 1 else 0, by have := i.isLt; cases b <;> simp <;> omega⟩ : Fin (2 * p)))) =
          (List.finRange (p * 2)).map (Fin.cast hcomm) := by
        rw [hmul, List.map_flatMap]; refine List.flatMap_congr fun i _ => ?_
        rw [h2l]; simp [Nat.mul_comm, Fin.ext_iff]
      have hopt := congrArg (fun l => l[m]?) hcast
      rw [List.getElem?_eq_getElem hm2, List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; simp at hm1; omega)] at hopt
      rw [Option.some.inj hopt]; simp
  have hfin2p : List.finRange (2 * p * p) =
      (List.finRange p).flatMap (fun i =>
        ([false, true] : List Bool).flatMap (fun b =>
          (List.finRange p).map (fun j =>
            ⟨(2 * i.val + if b then 1 else 0) * p + j.val, by
              have h1 : (2 * i.val + (if b then 1 else 0) + 1) * p ≤ (2 * p) * p :=
                Nat.mul_le_mul_right p (by have := i.isLt; cases b <;> simp <;> omega)
              rw [Nat.succ_mul] at h1; omega⟩))) := by
    rw [finRange_mul_eq (2 * p) p, h2, List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => by rw [List.flatMap_map]
  rw [hfin2p, List.filterMap_flatMap]
  unfold CutSearch.queries
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filterMap_flatMap]
  refine List.flatMap_congr fun b _ => ?_
  rw [List.filterMap_map]
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hslot_eq : ∀ j : Fin p,
      slotToQuery ((2 * i.val + if b then 1 else 0) * p + j.val)
        (by have h1 : (2 * i.val + (if b then 1 else 0) + 1) * p ≤ (2 * p) * p :=
              Nat.mul_le_mul_right p (by have := i.isLt; cases b <;> simp <;> omega)
            rw [Nat.succ_mul] at h1; omega) = ⟨i, b, j⟩ := by
    intro j; unfold slotToQuery
    have hdiv : ((2 * i.val + if b then 1 else 0) * p + j.val) / p = 2 * i.val + if b then 1 else 0 := by
      rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : ((2 * i.val + if b then 1 else 0) * p + j.val) % p = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hdiv hmod ⊢ <;>
      simp only [hdiv, hmod]
    · rw [show (⟨(2 * i.val) / 2, by omega⟩ : Fin p) = i from Fin.ext (by dsimp; omega),
          decide_eq_false (by omega)]
    · rw [show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i from Fin.ext (by dsimp; omega),
          decide_eq_true (by omega)]
  have hfm : ∀ l : List (Fin p),
      (l.filter (· != i)).map (fun j => (⟨i, b, j⟩ : CutSearch.Query p)) =
      l.filterMap (fun j => if (j != i) then some (⟨i, b, j⟩ : CutSearch.Query p) else none) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, List.filterMap_cons]; cases x != i <;> simp [ih]
  rw [hfm (List.finRange p)]
  exact List.filterMap_congr fun j _ => by simp only [Function.comp_apply, hslot_eq j]

theorem findTightCutBits_spec {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (f : EdgeLabel k n → ℕ)
    (k_u n_u p_u s1_u pairF pairT expMat : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (hexp : ExpMatRep f (k_u ++ n_u) s1_u expMat)
    (hf_le : ∀ e, f e + 1 ≤ s1_u.length) :
    let cap := CutSearch.pairedCapacity pair (exponentEdgeWeights f)
    let thresh := 2 * (k - 1) + 1
    let res := findTightCutBits k_u n_u p_u s1_u pairF pairT expMat
    match CutSearch.findTightCut cap thresh with
    | none => unpackFst res = []
    | some none => unpackFst res = [true] ∧ unpackFst (unpackSnd res) = []
    | some (some (q, B)) =>
      let c1 := unpackSnd res
      let c2 := unpackSnd c1
      let c3 := unpackSnd c2
      let c4 := unpackSnd c3
      unpackFst res = [true] ∧
      unpackFst c1 = [true] ∧
      (unpackFst c2).length = q.crossing.val ∧
      unpackFst c3 = (if q.orientation then [true] else []) ∧
      (unpackFst c4).length = q.inside.val ∧
      ∃ A : CutSearch.Node p → Bool,
        B = CutSearch.liftSide q A ∧
        ∀ (x : CutSearch.Node p) (x_u : List Bool), x_u.length = (CutSearch.nodeEquiv p x).val →
          nthBit (unpackSnd c4) x_u = if A x then [true] else [] := by
  intro cap thresh res
  have hp : p_u.length = p := hpair.2.1
  set pv_u := k_u ++ p_u ++ p_u
  set maxCap_u := List.replicate (pv_u.length * pv_u.length * s1_u.length + 4) true
  set w_u := true :: true :: boxWidthUnary maxCap_u
  set fuel_u := true :: maxCap_u
  set thresh_u := true :: (k_u.tail ++ k_u.tail)
  set thresh_s := padSignedOfUnary w_u thresh_u
  set qSlots := List.replicate (2 * p_u.length * p_u.length) true
  have hpv_len : pv_u.length = k + (p + p) := by simp [pv_u, hk, hp]
  have hmaxCap_len : maxCap_u.length = (k + (p + p)) * (k + (p + p)) * s1_u.length + 4 := by
    simp [maxCap_u, hpv_len]
  have hw_ge2 : 2 ≤ w_u.length := by simp [w_u]
  have hpow_box : maxCap_u.length + 1 < 2 ^ (boxWidthUnary maxCap_u).length := by
    rw [boxWidthUnary_length]; exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hpow_w : 4 * (maxCap_u.length + 1) ≤ 2 ^ w_u.length := by
    have : w_u.length = (boxWidthUnary maxCap_u).length + 2 := by simp [w_u]
    rw [this, pow_add]; omega
  have hcap_tot : ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, cap u v ≤
      (k + (p + p)) * (k + (p + p)) * s1_u.length := by
    have h1 := pairedCap_total_bound pair f (s1_u.length - 1) (fun e => by have := hf_le e; omega)
    by_cases hkn : k + n = 0
    · have hp0 : p = 0 := by have := Fintype.card_congr pair; simp at this; omega
      have hk0 : k = 0 := by omega
      subst hp0; subst hk0
      have : IsEmpty (CutSearch.Vertex 0 0) := ⟨fun v => match v with | .inl t => Fin.elim0 t | .inr ⟨j, _⟩ => Fin.elim0 j⟩
      simp [Fintype.sum_empty]
    · have hs1_pos : 1 ≤ s1_u.length := by
        have := hf_le s(finSumFinEquiv.symm ⟨0, by omega⟩, finSumFinEquiv.symm ⟨0, by omega⟩); omega
      rwa [show s1_u.length - 1 + 1 = s1_u.length by omega] at h1
  have hbound_w : 2 * (∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, cap u v) + 2 < 2 ^ w_u.length := by omega
  have hfuel_le : 1 + (∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, cap u v) ≤ fuel_u.length := by
    simp only [fuel_u, List.length_cons, hmaxCap_len]; omega
  have hthresh_u_len : thresh_u.length = thresh := by
    simp only [thresh_u, thresh, List.length_cons, List.length_append, List.length_tail, hk]; omega
  have hthresh_lt : thresh < 2 ^ w_u.length := by
    have h2 : k ≤ (k + (p + p)) * (k + (p + p)) * s1_u.length + 4 := by
      by_cases hk0 : k = 0
      · omega
      · have hs1 : 1 ≤ s1_u.length := by
          have := hf_le s(finSumFinEquiv.symm ⟨0, by omega⟩, finSumFinEquiv.symm ⟨0, by omega⟩); omega
        have hsq : k ≤ (k + (p + p)) * (k + (p + p)) :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        have := Nat.mul_le_mul_right s1_u.length hsq
        have := Nat.le_mul_of_pos_right k hs1; omega
    omega
  have hthresh_s_val : signedBitsVal thresh_s = (thresh : ℤ) := by
    rw [padSignedOfUnary_val w_u thresh_u (by rw [hthresh_u_len]; exact hthresh_lt), hthresh_u_len]
  have hslot_decode : ∀ (qIdx : List Bool) (hq : qIdx.length < 2 * p * p),
      let q := slotToQuery qIdx.length hq
      let qDivP := unaryDiv qIdx p_u
      let j_u := qIdx.drop (qDivP.length * p_u.length)
      let i_u := unaryDiv qDivP [true, true]
      let orient := unaryLt (i_u ++ i_u) qDivP
      i_u.length = q.crossing.val ∧
      orient = (if q.orientation then [true] else []) ∧
      j_u.length = q.inside.val := by
    intro qIdx hq; dsimp only [slotToQuery]
    have hdivP : (unaryDiv qIdx p_u).length = qIdx.length / p := by rw [unaryDiv_length, hp]
    have hj : (qIdx.drop ((unaryDiv qIdx p_u).length * p_u.length)).length = qIdx.length % p := by
      rw [List.length_drop, hdivP, hp]; have := Nat.div_add_mod qIdx.length p; rw [Nat.mul_comm] at this; omega
    have hi : (unaryDiv (unaryDiv qIdx p_u) [true, true]).length = (qIdx.length / p) / 2 := by
      rw [unaryDiv_length, hdivP]; rfl
    refine ⟨hi, ?_, hj⟩
    rw [unaryLt_eq, List.length_append, hi, hdivP]
    by_cases h : 2 * ((qIdx.length / p) / 2) < qIdx.length / p
    · rw [if_pos (by omega), decide_eq_true h, if_pos rfl]
    · rw [if_neg (by omega), decide_eq_false h, if_neg (by decide)]
  let qStatus : CutSearch.Query p → ℕ := fun q =>
    match CutSearch.solveQuery q cap with
    | none => 0
    | some A =>
      let cw := CutSearch.cutWeight (CutSearch.quotientCapacity q cap) A
      if cw < thresh then 0 else if cw = thresh then 1 else 2
  let p_stop : ℕ → Bool := fun idx =>
    if h : idx < 2 * p * p then
      let q := slotToQuery idx h
      if q.inside != q.crossing then decide (qStatus q ≠ 2) else false
    else false
  have hstop_sp := firstIdxAux_spec_eq (m := 2 * p * p)
    (fun qIdx =>
      let qDivP := unaryDiv qIdx p_u
      let j_u := qIdx.drop (qDivP.length * p_u.length)
      let i_u := unaryDiv qDivP [true, true]
      let orient := unaryLt (i_u ++ i_u) qDivP
      iteBits (unaryEq j_u i_u) []
        (let ev := evalTightCutQueryBits k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat i_u orient j_u
         boolNot (unaryEq (unpackFst ev) [true, true])))
    p_stop qSlots (by simp only [qSlots, List.length_replicate, hp]) (fun qIdx hq_lt => by
      rcases hslot_decode qIdx hq_lt with ⟨hi, hori, hj⟩
      let q := slotToQuery qIdx.length hq_lt
      dsimp only [p_stop]; rw [dif_pos hq_lt, unaryEq_eq, hj, hi, iteBits_ite]
      by_cases hji : q.inside = q.crossing
      · simp [q, hji]
      · have hval_ne : q.inside.val ≠ q.crossing.val := fun h => hji (Fin.ext h)
        rw [if_neg hval_ne, if_pos (show (q.inside != q.crossing) = true by simp [hji])]
        obtain ⟨A, hA_sol, hA_st, _⟩ := evalTightCutQueryBits_spec pair f q thresh
          k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat _ _ _ hk hn hw_ge2 hpair hexp
          hi hori hj hthresh_s_val hbound_w hfuel_le
        dsimp only [q, cap] at hA_sol hA_st
        simp only [qStatus, cap, hA_sol, hA_st]
        by_cases hlt : CutSearch.cutWeight (CutSearch.quotientCapacity (slotToQuery qIdx.length hq_lt) (CutSearch.pairedCapacity pair (exponentEdgeWeights f))) A < thresh
        · simp [hlt, unaryEq_eq]
        · by_cases heq : CutSearch.cutWeight (CutSearch.quotientCapacity (slotToQuery qIdx.length hq_lt) (CutSearch.pairedCapacity pair (exponentEdgeWeights f))) A = thresh
          · simp [hlt, heq, unaryEq_eq]
          · simp [hlt, heq, unaryEq_eq])
  have hscan_find : ∀ (l : List (Fin (2 * p * p))),
      match l.find? (fun idx => p_stop idx.val) with
      | none => CutSearch.scanCuts cap thresh (l.filterMap (fun idx =>
          let q := slotToQuery idx.val idx.isLt
          if q.inside != q.crossing then some q else none)) = some none
      | some idx0 =>
        let q0 := slotToQuery idx0.val idx0.isLt
        q0.inside ≠ q0.crossing ∧
        match CutSearch.solveQuery q0 cap with
        | none => CutSearch.scanCuts cap thresh (l.filterMap (fun idx =>
            let q := slotToQuery idx.val idx.isLt
            if q.inside != q.crossing then some q else none)) = none
        | some A0 =>
          let cw := CutSearch.cutWeight (CutSearch.quotientCapacity q0 cap) A0
          cw ≤ thresh ∧
          CutSearch.scanCuts cap thresh (l.filterMap (fun idx =>
            let q := slotToQuery idx.val idx.isLt
            if q.inside != q.crossing then some q else none)) =
            if cw < thresh then none else some (some (q0, CutSearch.liftSide q0 A0)) := by
    intro l; induction l with
    | nil => simp [CutSearch.scanCuts]
    | cons x xs ih =>
      simp only [List.find?, List.filterMap_cons]
      let qx := slotToQuery x.val x.isLt
      by_cases hne_x : qx.inside ≠ qx.crossing
      · have hne_b : (qx.inside != qx.crossing) = true := by simp [hne_x]
        have hp_x : p_stop x.val = decide (qStatus qx ≠ 2) := by simp only [p_stop, dif_pos x.isLt, qx, hne_b, ite_true]
        rw [hp_x, if_pos hne_b]; dsimp only
        obtain ⟨Ax, hAx⟩ := CutSearch.solveQuery_complete qx cap
        by_cases hlt : CutSearch.cutWeight (CutSearch.quotientCapacity qx cap) Ax < thresh
        · simp [CutSearch.scanCuts, qStatus, qx, hAx, hlt, hne_x, Nat.le_of_lt hlt]
        · by_cases heq : CutSearch.cutWeight (CutSearch.quotientCapacity qx cap) Ax = thresh
          · simp [CutSearch.scanCuts, qStatus, qx, hAx, hlt, heq, hne_x]
          · have hstep : ∀ qs, CutSearch.scanCuts cap thresh (qx :: qs) = CutSearch.scanCuts cap thresh qs := fun qs => by
              simp [CutSearch.scanCuts, hAx, hlt, heq]
            simp only [show qStatus qx = 2 by simp [qStatus, hAx, hlt, heq], ne_eq, not_true_eq_false, decide_false]
            cases hfx : xs.find? (fun idx => p_stop idx.val) with
            | none => rw [hfx] at ih; dsimp only at ih ⊢; rw [hstep]; exact ih
            | some idx0 =>
              rw [hfx] at ih; dsimp only at ih ⊢
              refine ⟨ih.1, ?_⟩
              cases hsq : CutSearch.solveQuery (slotToQuery idx0.val idx0.isLt) cap with
              | none => rw [hsq] at ih; dsimp only at ih ⊢; rw [hstep]; exact ih.2
              | some A0 => rw [hsq] at ih; dsimp only at ih ⊢; exact ⟨ih.2.1, by rw [hstep]; exact ih.2.2⟩
      · have hne_b : (qx.inside != qx.crossing) = false := by simp [not_not.mp hne_x]
        simp only [p_stop, dif_pos x.isLt, qx, hne_b, Bool.false_eq_true, ite_false]; exact ih
  have hmain := hscan_find (List.finRange (2 * p * p))
  rw [← queries_eq_filterMap_finRange p] at hmain
  unfold CutSearch.findTightCut
  dsimp only [res, findTightCutBits]
  cases hf : (List.finRange (2 * p * p)).find? (fun i => p_stop i.val) with
  | none =>
    rw [hf] at hstop_sp hmain; dsimp only at hmain
    rw [hmain]
    dsimp only [pv_u, maxCap_u, w_u, fuel_u, thresh_u, thresh_s, qSlots] at hstop_sp
    rw [hstop_sp, iteBits_false, unpackFst_packPair, unpackSnd_packPair, unpackFst_packPair]
    exact ⟨rfl, rfl⟩
  | some idx0 =>
    rw [hf] at hstop_sp hmain; dsimp only at hmain
    have hsd := hslot_decode (unpackSnd (firstIdxAux _ qSlots)) (by rw [hstop_sp.2]; exact idx0.isLt)
    have hq0_eq : slotToQuery (unpackSnd (firstIdxAux _ qSlots)).length (by rw [hstop_sp.2]; exact idx0.isLt) =
        slotToQuery idx0.val idx0.isLt := by simp only [slotToQuery, hstop_sp.2]
    rw [hq0_eq] at hsd
    obtain ⟨A0, hA0_sol, hA0_st, hA0_reach⟩ := evalTightCutQueryBits_spec pair f (slotToQuery idx0.val idx0.isLt) thresh
      k_u n_u p_u s1_u w_u fuel_u thresh_s pairF pairT expMat _ _ _ hk hn hw_ge2 hpair hexp
      hsd.1 hsd.2.1 hsd.2.2 hthresh_s_val hbound_w hfuel_le
    rw [hA0_sol] at hmain; rcases hmain.2 with ⟨hcw_le, hscan_eq⟩
    rw [hscan_eq]
    dsimp only [pv_u, maxCap_u, w_u, fuel_u, thresh_u, thresh_s, qSlots] at hstop_sp hA0_st hA0_reach hsd
    rw [hstop_sp.1, iteBits_true]
    by_cases hlt : CutSearch.cutWeight (CutSearch.quotientCapacity (slotToQuery idx0.val idx0.isLt) cap) A0 < thresh
    · rw [if_pos hlt]; rw [if_pos hlt] at hA0_st; rw [unaryEq_eq, hA0_st]; simp
    · have heq : CutSearch.cutWeight (CutSearch.quotientCapacity (slotToQuery idx0.val idx0.isLt) cap) A0 = thresh := by omega
      rw [if_neg hlt]; rw [if_neg hlt, if_pos heq] at hA0_st; rw [unaryEq_eq, hA0_st]
      simp only [List.length_singleton, ite_true, iteBits_true, unpackFst_packPair, unpackSnd_packPair]
      exact ⟨trivial, trivial, hsd.1, hsd.2.1, hsd.2.2, A0, rfl, hA0_reach⟩

/-! ## 2. `contractReturnedCutBits_spec` -/

theorem contractReturnedCutBits_spec {k n p t : ℕ} (G : EdgeListGraph k n)
    (pair : Fin p × Bool ≃ Fin n) (q : CutSearch.Query p) (A : CutSearch.Node p → Bool)
    (k_u n_u t_u adj xTape p_u pairF pairT qCross qOrient qInside reach : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (ht : t_u.length = t)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (hcr : qCross.length = q.crossing.val)
    (hori : qOrient = if q.orientation then [true] else [])
    (hins : qInside.length = q.inside.val)
    (hreach : ∀ (x : CutSearch.Node p) (x_u : List Bool), x_u.length = (CutSearch.nodeEquiv p x).val →
      nthBit reach x_u = if A x then [true] else [])
    (xSeed : Seed (((k + n) * (k + n)) * t))
    (hxTape : ∀ idx : Fin (((k + n) * (k + n)) * t), xTape[idx.val]?.getD false = xSeed idx) :
    let B := CutSearch.liftSide q A
    let H := contractReturnedCut G pair q B (drawEdges k n t xSeed)
    let res := contractReturnedCutBits k_u n_u t_u adj xTape p_u pairF pairT qCross qOrient qInside reach
    (unpackFst res).length = H.1 ∧
    RandomizedRestoration.AdjRep H.2 (unpackSnd res) := by
  intro B H res
  set v_u := k_u ++ n_u
  set pv_u := k_u ++ p_u ++ p_u
  have hv : v_u.length = k + n := by simp [v_u, hk, hn]
  have hp : p_u.length = p := hpair.2.1
  have h2p : p + p = n := by
    have hc := Fintype.card_congr pair; simp at hc; omega
  have hpv : pv_u.length = k + n := by simp [pv_u, hk, hp]; omega
  let D : Finset (Vertex k n) := CutSearch.graphCutVertices pair B
  let r : Vertex k n := CutSearch.returnedRoot pair q
  -- 1. `maskD` represents `D`
  let maskD := buildRow (fun u_u =>
    let foundPv := firstIdxAux (fun pvIdx => unaryEq (pairedVertexToOrig k_u n_u pairF pairT pvIdx) u_u) pv_u
    let lbl := quotientLabelIdx k_u qCross qOrient qInside (unpackSnd foundPv)
    match boolAnd (unpackFst foundPv) (nthBit reach lbl) with | true :: _ => true | _ => false) v_u
  have hmaskD_rep : MaskRep D maskD := by
    refine ⟨by simp [maskD, buildRow_length, hv], fun x x_u hx_u => ?_⟩
    let u : Vertex k n := finSumFinEquiv.symm x
    let u_pv : CutSearch.Vertex k p := (CutSearch.pairedVertexEquiv pair).symm u
    have hu_pv_lt : (pvEquiv k p u_pv).val < pv_u.length := by have := (pvEquiv k p u_pv).isLt; omega
    have hfound := firstIdxAux_spec
      (fun pvIdx => unaryEq (pairedVertexToOrig k_u n_u pairF pairT pvIdx) x_u)
      (fun vi => decide (vi = (pvEquiv k p u_pv).val)) pv_u (fun pvIdx hpvIdx => by
        let w := (pvEquiv k p).symm ⟨pvIdx.length, by omega⟩
        have hw_eq : pvIdx.length = (pvEquiv k p w).val := by simp [w]
        rw [unaryEq_eq, pairedVertexToOrig_spec pair k_u n_u p_u pairF pairT hk hn hpair w pvIdx hw_eq, hx_u]
        have hiff : (finSumFinEquiv (CutSearch.pairedVertexEquiv pair w)).val = x.val ↔
            pvIdx.length = (pvEquiv k p u_pv).val := by
          constructor
          · intro h
            have : w = u_pv := (CutSearch.pairedVertexEquiv pair).injective
              (by simpa [u_pv, u] using finSumFinEquiv.injective (Fin.ext (by simpa [u] using h)))
            rw [hw_eq, this]
          · intro h
            have : w = u_pv := (pvEquiv k p).injective (Fin.ext (by rw [← hw_eq, h]))
            simp [this, u_pv, u]
        by_cases h : pvIdx.length = (pvEquiv k p u_pv).val
        · simp [hiff.mpr h, h]
        · simp [mt hiff.mp h, h])
    rw [finRange_find?_eq_val hu_pv_lt] at hfound
    dsimp only [maskD]
    rw [nthBit_buildRow_eq _ v_u x_u (fun a b hab => by
      have : firstIdxAux (fun pvIdx => unaryEq (pairedVertexToOrig k_u n_u pairF pairT pvIdx) a) pv_u =
          firstIdxAux (fun pvIdx => unaryEq (pairedVertexToOrig k_u n_u pairF pairT pvIdx) b) pv_u :=
        congrArg (fun f => firstIdxAux f pv_u) (funext fun _ => by simp [unaryEq_eq, hab])
      rw [this]) (by rw [hv, hx_u]; exact x.isLt)]
    have hlbl := quotientLabelIdx_spec q k_u qCross qOrient qInside hk hcr hori hins u_pv _ hfound.2
    rw [hfound.1, hreach (CutSearch.label q u_pv) _ hlbl]
    have hmem : u ∈ D ↔ A (CutSearch.label q u_pv) = true := by
      simp [D, CutSearch.graphCutVertices, B, CutSearch.liftSide, u_pv]
    cases hA : A (CutSearch.label q u_pv) <;> simp [hmem, hA, boolAnd, u]
  -- 2. `root_u` represents `r`
  let root_u := k_u ++ iteBits qOrient (readPaddedIdx n_u pairT qCross) (readPaddedIdx n_u pairF qCross)
  have hroot_len : root_u.length = (finSumFinEquiv r).val := by
    dsimp only [root_u, r, CutSearch.returnedRoot]
    rw [hori, List.length_append, iteBits_ite]
    cases hq : q.orientation <;> simp [(hpair.2.2 q.crossing qCross hcr).1, (hpair.2.2 q.crossing qCross hcr).2, hk, finSumFinEquiv]
  -- 3. `nbrMask` represents `rootNeighbors`
  let x := drawEdges k n t xSeed
  let nbrs := rootNeighbors (fun _ => edgeListPrincipalDecision G x) G D
  let nbrMask := buildRow (fun y_u =>
    match boolAnd (boolNot (nthBit maskD y_u))
      (principalDecisionBits v_u t_u adj xTape (maskWithBit v_u maskD y_u)) with
    | true :: _ => true | _ => false) v_u
  have hmaskWithBit_rep : ∀ (y : Vertex k n) (y_u : List Bool), y_u.length = (finSumFinEquiv y).val →
      MaskRep (insert y D) (maskWithBit v_u maskD y_u) := by
    intro y y_u hy
    refine ⟨by unfold maskWithBit; rw [buildRow_length, hv], fun z z_u hz_u => ?_⟩
    unfold maskWithBit
    rw [nthBit_buildRow_eq _ v_u z_u (fun a b hab => by simp [nthBit_len_inv maskD a b hab, unaryEq_eq, hab])
      (by rw [hv, hz_u]; exact z.isLt)]
    rw [hmaskD_rep.2 z z_u hz_u, unaryEq_eq, hz_u, hy]
    have hzy : z.val = (finSumFinEquiv y).val ↔ finSumFinEquiv.symm z = y :=
      ⟨fun h => by rw [← finSumFinEquiv.symm_apply_apply y]; exact congrArg finSumFinEquiv.symm (Fin.ext h),
       fun h => by rw [← h, finSumFinEquiv.apply_symm_apply]⟩
    simp only [boolOr_ite, hzy, Finset.mem_insert]; by_cases h1 : finSumFinEquiv.symm z ∈ D <;> by_cases h2 : finSumFinEquiv.symm z = y <;> simp [h1, h2]
  have hnbr_nth : ∀ (y : Vertex k n) (y_u : List Bool), y_u.length = (finSumFinEquiv y).val →
      nthBit nbrMask y_u = if y ∈ nbrs then [true] else [] := by
    intro y y_u hy
    dsimp only [nbrMask]
    rw [nthBit_buildRow_eq _ v_u y_u (fun a b hab => by
      have hm : maskWithBit v_u maskD a = maskWithBit v_u maskD b :=
        congrArg (fun f => buildRow f v_u) (funext fun _ => by simp [unaryEq_eq, hab])
      rw [nthBit_len_inv maskD a b hab, hm]) (by rw [hv, hy]; exact (finSumFinEquiv y).isLt)]
    have hmD_y : nthBit maskD y_u = if y ∈ D then [true] else [] := by
      simpa using hmaskD_rep.2 (finSumFinEquiv y) y_u hy
    rw [hmD_y, principalDecisionBits_eq G (insert y D) v_u t_u adj xTape _ hv ht hadj
      (hmaskWithBit_rep y y_u hy) xSeed hxTape]
    have hmem_nbr : y ∈ nbrs ↔ y ∉ D ∧ edgeListPrincipalDecision G x (insert y D) = true := by
      simp [nbrs, rootNeighbors, rootQueryVertices, EdgeListGraph.mem_vertices, and_comm]
    dsimp only [x] at hmem_nbr ⊢; simp only [boolNot_ite, boolAnd_ite, hmem_nbr]; by_cases h : y ∉ D ∧ edgeListPrincipalDecision G (drawEdges k n t xSeed) (insert y D) = true <;> simp [h]
  -- 4. `keepMask` represents `rootKeep D r`
  let keep := rootKeep D r
  let keepMask := buildRow (fun i_u =>
    let ki := k_u ++ i_u
    match boolOr (boolNot (nthBit maskD ki)) (unaryEq ki root_u) with | true :: _ => true | _ => false) n_u
  let Skeep : Finset (Vertex 0 n) := keep.map ⟨Sum.inr, Sum.inr_injective⟩
  have hSkeep_card : Skeep.card = keep.card := Finset.card_map _
  have hkeep_rep : MaskRep (k := 0) (n := n) Skeep keepMask := by
    refine ⟨by simp [keepMask, buildRow_length, hn], fun z z_u hz_u => ?_⟩
    let i : Fin n := ⟨z.val, by omega⟩
    have hz_eq : (finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)).symm z = .inr i :=
      (finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)).injective (by
        rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [finSumFinEquiv, i]))
    rw [nthBit_buildRow_eq _ n_u z_u (fun a b hab => by
      simp [nthBit_len_inv maskD (k_u ++ a) (k_u ++ b) (by simp [hab]), unaryEq_eq, hab])
      (by rw [hn, hz_u]; exact i.isLt)]
    have hki_len : (k_u ++ z_u).length = (finSumFinEquiv (Sum.inr i : Vertex k n)).val := by
      simp [finSumFinEquiv, hk, hz_u, i]
    have hmD_i : nthBit maskD (k_u ++ z_u) = if (Sum.inr i : Vertex k n) ∈ D then [true] else [] := by
      simpa using hmaskD_rep.2 (finSumFinEquiv (.inr i)) (k_u ++ z_u) hki_len
    have heq_r : (finSumFinEquiv (Sum.inr i : Vertex k n)).val = (finSumFinEquiv r).val ↔ (Sum.inr i : Vertex k n) = r :=
      ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
    have hmem_S : (Sum.inr i : Vertex 0 n) ∈ Skeep ↔ (Sum.inr i : Vertex k n) ∉ D ∨ (Sum.inr i : Vertex k n) = r := by
      simp [Skeep, keep, rootKeep]
    simp only [hmD_i, unaryEq_eq, hki_len, hroot_len, hz_eq, boolNot_ite, boolOr_ite, heq_r, hmem_S]
    by_cases h : (Sum.inr i : Vertex k n) ∉ D ∨ (Sum.inr i : Vertex k n) = r <;> simp [h]
  have hn'_len : (countTrue keepMask).length = keep.card := by
    rw [MaskRep_countTrue hkeep_rep, hSkeep_card]
  have hkeepNth : ∀ (j : Fin keep.card) (j_u : List Bool), j_u.length = j.val →
      (maskNthActive n_u keepMask j_u).length = (keep.orderIsoOfFin rfl j).val.val := by
    intro j j_u hj
    let j' : Fin Skeep.card := ⟨j.val, by rw [hSkeep_card]; exact j.isLt⟩
    have hm := maskNthActive_eq (k := 0) (n := n) (S := Skeep) (v_u := n_u) (mask := keepMask)
      (by omega) hkeep_rep j' hj
    let f_emb : Fin keep.card → Vertex 0 n := fun a => Sum.inr (keep.orderIsoOfFin rfl a).val
    have hf_strict : @StrictMono (Fin keep.card) (Vertex 0 n) _ (vertexOrder 0 n).toPreorder f_emb := fun a b hab => by
      change ((finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)) (f_emb a)).val <
        ((finSumFinEquiv : Vertex 0 n ≃ Fin (0 + n)) (f_emb b)).val
      simpa [f_emb, finSumFinEquiv] using (keep.orderIsoOfFin rfl).strictMono hab
    have hf_mem : ∀ a, f_emb a ∈ Skeep := fun a =>
      Finset.mem_map.mpr ⟨(keep.orderIsoOfFin rfl a).val, (keep.orderIsoOfFin rfl a).prop, rfl⟩
    have hemb_eq : ⇑(@Finset.orderEmbOfFin (Vertex 0 n) (vertexOrder 0 n) Skeep keep.card hSkeep_card) = f_emb :=
      (@Finset.orderEmbOfFin_unique (Vertex 0 n) (vertexOrder 0 n) Skeep keep.card hSkeep_card f_emb hf_mem hf_strict).symm
    have hact_eq : @activeEmbedding (Vertex 0 n) (vertexOrder 0 n) Skeep j' = f_emb j := by
      have hcast : ∀ (m : ℕ) (hm : Skeep.card = m) (a : Fin m),
          (@Finset.orderEmbOfFin (Vertex 0 n) (vertexOrder 0 n) Skeep Skeep.card rfl) ⟨a.val, hm ▸ a.isLt⟩ =
            (@Finset.orderEmbOfFin (Vertex 0 n) (vertexOrder 0 n) Skeep m hm) a := by
        intro m hm; subst hm; intro a; rfl
      change (@Finset.orderEmbOfFin (Vertex 0 n) (vertexOrder 0 n) Skeep Skeep.card rfl) j' = f_emb j
      rw [hcast keep.card hSkeep_card j, hemb_eq]
    rw [hm, hact_eq]; simp [f_emb, finSumFinEquiv]
  -- 5. Relate `keepToOrig` to `keepMap k keep`
  let keepToOrig : List Bool → List Bool := fun z_u =>
    iteBits (unaryLt z_u k_u) z_u (k_u ++ maskNthActive n_u keepMask (z_u.drop k_u.length))
  have hkeepToOrig : ∀ (z : Vertex k keep.card) (z_u : List Bool), z_u.length = (finSumFinEquiv z).val →
      (keepToOrig z_u).length = (finSumFinEquiv (keepMap k keep z)).val := by
    intro z z_u hz; dsimp only [keepToOrig]
    cases z with
    | inl t =>
      simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Fin.val_castAdd] at hz
      rw [unaryLt_eq, hz, hk, if_pos t.isLt, iteBits_true, hz]; rfl
    | inr j =>
      simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_natAdd] at hz
      rw [unaryLt_eq, if_neg (by omega), iteBits_false, List.length_append,
        hkeepNth j _ (by rw [List.length_drop, hz, hk]; omega), hk]; rfl
  -- 6. Final output: `unpackFst = n'_u`, `unpackSnd = adj'`
  have hv'_len : (k_u ++ countTrue keepMask).length = k + keep.card := by simp [hk, hn'_len]
  dsimp only [res]; unfold contractReturnedCutBits; dsimp only
  rw [unpackFst_packPair, unpackSnd_packPair]
  refine ⟨hn'_len, ?_, ?_⟩
  · change (concatRows (fun x_u => buildRow (fun y_u => _) (k_u ++ countTrue keepMask)) (k_u ++ countTrue keepMask)).length = _
    rw [BitPolyBird.concatRows_length_eq _ _ _ (fun _ => buildRow_length _ _), hv'_len]; rfl
  · intro x_fin y_fin idx hidx
    let u : Vertex k keep.card := finSumFinEquiv.symm x_fin
    let w : Vertex k keep.card := finSumFinEquiv.symm y_fin
    let v'_u := k_u ++ countTrue keepMask
    let cellFn : List Bool → List Bool → Bool := fun x_u y_u =>
      let ox := keepToOrig x_u; let oy := keepToOrig y_u
      let bit := iteBits (unaryEq ox oy) []
        (iteBits (unaryEq ox root_u) (nthBit nbrMask oy)
          (iteBits (unaryEq oy root_u) (nthBit nbrMask ox)
            (nthBit adj (List.replicate (ox.length * v_u.length) true ++ oy))))
      match bit with | true :: _ => true | _ => false
    have hko_len_congr : ∀ a b : List Bool, a.length = b.length → (keepToOrig a).length = (keepToOrig b).length := by
      intro a b hab; dsimp only [keepToOrig]
      have hm_eq : maskNthActive n_u keepMask (a.drop k_u.length) = maskNthActive n_u keepMask (b.drop k_u.length) :=
        congrArg unpackSnd (congrArg (fun f => firstIdxAux f n_u) (funext fun _ => by simp [unaryEq_eq, List.length_drop, hab]))
      simp only [unaryLt_eq, hab, hm_eq, iteBits_ite]; split_ifs <;> simp [hab]
    have hcell_congr : ∀ x1 x2 y1 y2 : List Bool, x1.length = x2.length → y1.length = y2.length →
        cellFn x1 y1 = cellFn x2 y2 := by
      intro x1 x2 y1 y2 hx hy; dsimp only [cellFn]
      have hox := hko_len_congr x1 x2 hx; have hoy := hko_len_congr y1 y2 hy
      have hn1 := nthBit_len_inv nbrMask _ _ hoy
      have hn2 := nthBit_len_inv nbrMask _ _ hox
      have ha1 := nthBit_len_inv adj (List.replicate ((keepToOrig x1).length * v_u.length) true ++ keepToOrig y1)
        (List.replicate ((keepToOrig x2).length * v_u.length) true ++ keepToOrig y2) (by simp [hox, hoy])
      rw [hn1, hn2, ha1]; simp only [unaryEq_eq, hox, hoy]
    change nthBit (concatRows (fun x_u => buildRow (fun y_u => cellFn x_u y_u) v'_u) v'_u) idx = _
    rw [nthBit_concatRows_eq v'_u (fun x_u => buildRow (fun y_u => cellFn x_u y_u) v'_u) v'_u
      (fun _ => buildRow_length _ _)
      (fun x1 x2 hx => congrArg (fun f => buildRow f v'_u) (funext fun y_u => hcell_congr x1 x2 y_u y_u hx rfl))
      x_fin.val y_fin.val idx (by rw [hv'_len]; exact x_fin.isLt) (by rw [hv'_len]; exact y_fin.isLt) (by rw [hv'_len]; exact hidx)]
    rw [nthBit_buildRow_eq _ v'_u (List.replicate y_fin.val true)
      (fun a b hab => hcell_congr _ _ a b rfl hab) (by rw [List.length_replicate, hv'_len]; exact y_fin.isLt)]
    dsimp only [cellFn]
    have hox := hkeepToOrig u (List.replicate x_fin.val true) (by rw [List.length_replicate]; exact congrArg Fin.val (finSumFinEquiv.apply_symm_apply x_fin).symm)
    have hoy := hkeepToOrig w (List.replicate y_fin.val true) (by rw [List.length_replicate]; exact congrArg Fin.val (finSumFinEquiv.apply_symm_apply y_fin).symm)
    have hadj_uw : nthBit adj (List.replicate ((keepToOrig (List.replicate x_fin.val true)).length * v_u.length) true ++
        keepToOrig (List.replicate y_fin.val true)) =
        if G.adjacent (keepMap k keep u) (keepMap k keep w) then [true] else [] := by
      have h1 := hadj.2 (finSumFinEquiv (keepMap k keep u)) (finSumFinEquiv (keepMap k keep w))
        (List.replicate ((keepToOrig (List.replicate x_fin.val true)).length * v_u.length) true ++ keepToOrig (List.replicate y_fin.val true))
        (by simp [hox, hoy, hv])
      rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply] at h1; exact h1
    have hnw := hnbr_nth (keepMap k keep w) _ hoy
    have hnu := hnbr_nth (keepMap k keep u) _ hox
    have hG_symm : ∀ a b : Vertex k n, G.adjacent a b = G.adjacent b a := fun a b => by
      rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, EdgeListGraph.adjacent_eq_true, SimpleGraph.adj_comm]
    have hH_adj : H.2.adjacent u w = rootAdjacency G r nbrs (keepMap k keep u) (keepMap k keep w) := by
      dsimp only [H, contractReturnedCut, materializeRoot]
      have hsym : ∀ a b, rootAdjacency G r nbrs (keepMap k keep a) (keepMap k keep b) =
          rootAdjacency G r nbrs (keepMap k keep b) (keepMap k keep a) := fun a b => by
        unfold rootAdjacency
        by_cases h1 : keepMap k keep a = keepMap k keep b
        · simp [h1]
        · by_cases h2 : keepMap k keep a = r
          · have : r ≠ keepMap k keep b := h2 ▸ h1
            simp [h1, Ne.symm h1, h2, this, Ne.symm this]
          · by_cases h3 : keepMap k keep b = r
            · simp [h1, Ne.symm h1, h2, h3, Ne.symm h2]
            · simp [h1, Ne.symm h1, h2, h3, hG_symm]
      by_cases huw : u = w
      · rw [huw, rootAdjacency, if_pos rfl, Bool.eq_false_iff]
        intro h0; exact ((EdgeListGraph.adjacent_eq_true _ _ _).mp h0).ne rfl
      · rw [Bool.eq_iff_iff, EdgeListGraph.adjacent_eq_true, fromAdjacency_adj]
        exact ⟨fun h => h.2.elim id (by rw [hsym w u]; exact id), fun h => ⟨huw, Or.inl h⟩⟩
    change _ = if H.2.adjacent u w then [true] else []
    rw [hH_adj]; unfold rootAdjacency
    have hinj : ∀ a b : Vertex k n, (finSumFinEquiv a).val = (finSumFinEquiv b).val ↔ a = b := fun a b =>
      ⟨fun h => finSumFinEquiv.injective (Fin.ext h), fun h => by rw [h]⟩
    rw [hox] at hadj_uw
    simp only [unaryEq_eq, hox, hoy, hroot_len, hinj, iteBits_ite, hnw, hnu, hadj_uw]
    by_cases h1 : keepMap k keep u = keepMap k keep w
    · simp [h1]
    · by_cases h2 : keepMap k keep u = r
      · have h1' : r ≠ keepMap k keep w := h2 ▸ h1
        by_cases hm : keepMap k keep w ∈ nbrs <;> simp [h1, h2, h1', hm]
      · by_cases h3 : keepMap k keep w = r
        · by_cases hm : keepMap k keep u ∈ nbrs <;> simp [h1, h2, h3, hm]
        · cases hG : G.adjacent (keepMap k keep u) (keepMap k keep w) <;> simp [h1, h2, h3, hG]

end TightCutSemanticAlignment
end MMN.RandomizedQuartic
