/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyCutSolver
import MMN.IntegralCutSolver
import MMN.ResidualPathProof
import MMN.TabulatedDeterminant

/-! # Correctness of the bitstring cut solver

Signed-matrix and path-table representations relate residual searches
and cut checks to the integral flow algorithm.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyCutSolver

open BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils

theorem signedSumLoop_val (w : List Bool) (f : List Bool → List Bool) (g : ℕ → ℤ) (cl : List Bool)
    (hfg : ∀ u, u.length < cl.length → signedBitsVal (f u) = g u.length)
    (hbound : ∑ i ∈ Finset.range cl.length, (g i).natAbs < 2 ^ w.length) :
    signedBitsVal (signedSumLoop w f cl) = ∑ i ∈ Finset.range cl.length, g i := by
  induction cl with
  | nil =>
    simp only [signedSumLoop, List.length_nil, Finset.range_zero, Finset.sum_empty, padSignedZero]
    exact padSigned_val w [] (by simp [signedBitsVal])
  | cons _ cs ih =>
    have hlt_cs : ∑ i ∈ Finset.range cs.length, (g i).natAbs < 2 ^ w.length := by
      have h1 : ∑ i ∈ Finset.range (cs.length + 1), (g i).natAbs =
          (∑ i ∈ Finset.range cs.length, (g i).natAbs) + (g cs.length).natAbs := Finset.sum_range_succ _ _
      simp only [List.length_cons] at hbound; omega
    have hih := ih (fun u hu => hfg u (Nat.lt_succ_of_lt hu)) hlt_cs
    have hcur := hfg cs (Nat.lt_succ_self cs.length)
    have habs_le : (∑ i ∈ Finset.range cs.length, g i).natAbs ≤ ∑ i ∈ Finset.range cs.length, (g i).natAbs := by
      have := Finset.abs_sum_le_sum_abs g (Finset.range cs.length)
      have h1 : ∀ z : ℤ, (z.natAbs : ℤ) = |z| := fun z => Int.natCast_natAbs z
      have h2 : ((∑ i ∈ Finset.range cs.length, g i).natAbs : ℤ) ≤ ∑ i ∈ Finset.range cs.length, ((g i).natAbs : ℤ) := by
        simpa [h1] using this
      exact_mod_cast h2
    have hsum_nat : ((∑ i ∈ Finset.range cs.length, g i) + g cs.length).natAbs < 2 ^ w.length := by
      have htri : ((∑ i ∈ Finset.range cs.length, g i) + g cs.length).natAbs ≤
          (∑ i ∈ Finset.range cs.length, g i).natAbs + (g cs.length).natAbs := Int.natAbs_add_le _ _
      have h1 : ∑ i ∈ Finset.range (cs.length + 1), (g i).natAbs =
          (∑ i ∈ Finset.range cs.length, (g i).natAbs) + (g cs.length).natAbs := Finset.sum_range_succ _ _
      simp only [List.length_cons] at hbound; omega
    simp only [signedSumLoop]
    rw [padSignedAdd_val w _ _ (by rw [hih, hcur]; exact hsum_nat), hih, hcur, List.length_cons, Finset.sum_range_succ]

def SMatRep {d : ℕ} (M : Fin d → Fin d → ℤ) (d_u w_u bits : List Bool) : Prop :=
  d_u.length = d ∧
  bits.length = d * d * (w_u.length + 1) ∧
  ∀ (u v : Fin d) (u_u v_u : List Bool), u_u.length = u.val → v_u.length = v.val →
    signedBitsVal (sMatGet d_u w_u bits u_u v_u) = M u v

def PathTabRep {d : ℕ} (P : CutSearch.Paths d) (st : List Bool) : Prop :=
  let reach := unpackFst st
  let pmat := unpackSnd st
  reach.length = d ∧
  pmat.length = d * d ∧
  (∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val →
    nthBit reach v_u = if (P.get v).isSome then [true] else []) ∧
  (∀ (v u : Fin d) (idx : List Bool), idx.length = v.val * d + u.val →
    nthBit pmat idx =
      match P.get v with
      | some (_ :: u' :: _) => if u' = u then [true] else []
      | _ => [])

theorem initPathTable_rep {d : ℕ} (s : Fin d) (d_u s_u : List Bool)
    (hd : d_u.length = d) (hs : s_u.length = s.val) :
    PathTabRep (CutSearch.initialPaths s) (initPathTable d_u s_u) := by
  unfold PathTabRep initPathTable
  simp only [unpackFst_packPair, unpackSnd_packPair, buildRow_length, List.length_replicate, hd]
  refine ⟨trivial, trivial, fun v v_u hv => ?_, fun v u idx hidx => ?_⟩
  · let f_init : ℕ → Bool := fun i => decide (i = s.val)
    have hbr : buildRow (fun v_u => match unaryEq v_u s_u with | true :: _ => true | _ => false) d_u =
        List.ofFn (fun i : Fin d_u.length => f_init i.val) :=
      RandomizedRestoration.buildRow_eq_ofFn _ f_init d_u fun x _ => by
        dsimp only [f_init]; rw [unaryEq_eq, hs]
        by_cases h : x.length = s.val <;> simp [h]
    rw [nthBit_eq, hv]
    have hbr' : buildRow (fun v_u => match unaryEq v_u s_u with | true :: _ => true | _ => false) d_u =
        List.ofFn (fun i : Fin d_u.length => f_init i.val) := hbr
    change (if (buildRow (fun v_u => match unaryEq v_u s_u with | true :: _ => true | _ => false) d_u)[v.val]?.getD false = true then [true] else []) = _
    rw [hbr', List.getElem?_eq_getElem (by rw [List.length_ofFn, hd]; exact v.isLt), Option.getD_some,
      List.getElem_ofFn, CutSearch.initialPaths, List.Vector.get_ofFn]
    dsimp only [f_init]
    by_cases hvs : v = s
    · subst hvs; simp
    · have hne : v.val ≠ s.val := fun h => hvs (Fin.ext h)
      simp [hvs, hne]
  · rw [CutSearch.initialPaths, List.Vector.get_ofFn]
    have hzero : nthBit (List.replicate (d * d) false) idx = [] := by
      rw [nthBit_eq]
      by_cases hlt : idx.length < d * d
      · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
    rw [hzero]; split_ifs <;> rfl

theorem residualBfsStep_rep {d : ℕ} (c : Fin d → Fin d → ℕ) (f : Fin d → Fin d → ℤ) (s : Fin d)
    (P : CutSearch.Paths d) (hval : CutSearch.PathTableValid c f s P)
    (d_u w_u capMat flowMat st : List Bool)
    (hd : d_u.length = d)
    (hcap : SMatRep (fun u v => (c u v : ℤ)) d_u w_u capMat)
    (hfl : SMatRep f d_u w_u flowMat)
    (hst : PathTabRep P st) :
    PathTabRep (CutSearch.residualPathsStep c f P) (residualBfsStep d_u w_u capMat flowMat st) := by
  rcases hst with ⟨hreach_len, hpmat_len, hreach_rep, hpmat_rep⟩
  have hpred_eq : ∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val →
      match (List.finRange d).find? (fun u => (P.get u).isSome && decide (f u v < (c u v : ℤ))) with
      | none =>
        unpackFst (firstIdxAux (fun u_u =>
          boolAnd (nthBit (unpackFst st) u_u)
            (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u) = []
      | some u =>
        unpackFst (firstIdxAux (fun u_u =>
          boolAnd (nthBit (unpackFst st) u_u)
            (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u) = [true] ∧
        (unpackSnd (firstIdxAux (fun u_u =>
          boolAnd (nthBit (unpackFst st) u_u)
            (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u)).length = u.val := by
    intro v v_u hv
    let p : ℕ → Bool := fun ui =>
      if hui : ui < d then (P.get ⟨ui, hui⟩).isSome && decide (f ⟨ui, hui⟩ v < (c ⟨ui, hui⟩ v : ℤ)) else false
    have hspec := firstIdxAux_spec
      (fun u_u => boolAnd (nthBit (unpackFst st) u_u)
        (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u)))
      p d_u (fun u_u hu => by
      have hui : u_u.length < d := by omega
      dsimp only [p]; rw [dif_pos hui, hreach_rep ⟨u_u.length, hui⟩ u_u rfl,
        signedLtBits_eq, hfl.2.2 ⟨u_u.length, hui⟩ v u_u v_u rfl hv,
        hcap.2.2 ⟨u_u.length, hui⟩ v u_u v_u rfl hv]
      cases (P.get ⟨u_u.length, hui⟩).isSome <;> by_cases hlt : f ⟨u_u.length, hui⟩ v < (c ⟨u_u.length, hui⟩ v : ℤ) <;>
        simp [hlt, boolAnd])
    have hfind : (List.finRange d_u.length).find? (fun i => p i.val) =
        ((List.finRange d).find? (fun u => (P.get u).isSome && decide (f u v < (c u v : ℤ)))).map
          (fun u => ⟨u.val, by omega⟩) := by
      subst hd
      have hfn : (fun i : Fin d_u.length => p i.val) =
          (fun u : Fin d_u.length => (P.get u).isSome && decide (f u v < (c u v : ℤ))) := by
        funext u; simp [p, u.isLt]
      rw [hfn]; cases (List.finRange d_u.length).find? _ <;> rfl
    rw [hfind] at hspec
    cases hf : (List.finRange d).find? _ <;> (rw [hf] at hspec; simpa using hspec)
  unfold PathTabRep residualBfsStep
  simp only [unpackFst_packPair, unpackSnd_packPair, buildRow_length,
    BitPolyBird.concatRows_length_eq _ d_u d_u.length (fun _ => buildRow_length _ _)]
  refine ⟨hd, by rw [hd], fun v v_u hv => ?_, fun v u idx hidx => ?_⟩
  · let f_reach : ℕ → Bool := fun i =>
      if hi : i < d then ((CutSearch.residualPathsStep c f P).get ⟨i, hi⟩).isSome else false
    have hbr : buildRow (fun v_u => match boolOr (nthBit (unpackFst st) v_u)
        (unpackFst (firstIdxAux (fun u_u => boolAnd (nthBit (unpackFst st) u_u)
          (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u)) with
        | true :: _ => true | _ => false) d_u =
        List.ofFn (fun i : Fin d_u.length => f_reach i.val) :=
      RandomizedRestoration.buildRow_eq_ofFn _ f_reach d_u fun x hx => by
      have hxd : x.length < d := by omega
      dsimp only [f_reach]; rw [dif_pos hxd, CutSearch.residualPathsStep, List.Vector.get_ofFn, hreach_rep ⟨x.length, hxd⟩ x rfl]
      have hp := hpred_eq ⟨x.length, hxd⟩ x rfl
      cases hPx : P.get ⟨x.length, hxd⟩ with
      | some p => simp [boolOr]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        cases hfd : (List.finRange d).find? (fun u => (P.get u).isSome && decide (f u ⟨x.length, hxd⟩ < (c u ⟨x.length, hxd⟩ : ℤ))) with
        | none => rw [hfd] at hp; simp [hp, boolOr]
        | some u =>
          rw [hfd] at hp
          have hu_some : (P.get u).isSome = true := by
            have := List.find?_some hfd; simp only [Bool.and_eq_true] at this; exact this.1
          cases hPu : P.get u with
          | none => simp [hPu] at hu_some
          | some pu => simp [hp.1, hPu, boolOr]
    rw [nthBit_eq, hv]
    change (if (buildRow (fun v_u => match boolOr (nthBit (unpackFst st) v_u)
        (unpackFst (firstIdxAux (fun u_u => boolAnd (nthBit (unpackFst st) u_u)
          (signedLtBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))) d_u)) with
        | true :: _ => true | _ => false) d_u)[v.val]?.getD false = true then [true] else []) = _
    rw [hbr, List.getElem?_eq_getElem (by rw [List.length_ofFn, hd]; exact v.isLt), Option.getD_some,
      List.getElem_ofFn]; simp only [f_reach, dif_pos v.isLt]
  · have hrow_dep : ∀ a₁ a₂ : List Bool, a₁.length = a₂.length →
        (buildRow (fun u_u => match iteBits (nthBit (unpackFst st) a₁)
          (nthBit (unpackSnd st) (List.replicate (a₁.length * d_u.length) true ++ u_u))
          (iteBits (unpackFst (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
            (signedLtBits (sMatGet d_u w_u flowMat u_u' a₁) (sMatGet d_u w_u capMat u_u' a₁))) d_u))
            (unaryEq u_u (unpackSnd (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
              (signedLtBits (sMatGet d_u w_u flowMat u_u' a₁) (sMatGet d_u w_u capMat u_u' a₁))) d_u))) []) with
          | true :: _ => true | _ => false) d_u) =
        (buildRow (fun u_u => match iteBits (nthBit (unpackFst st) a₂)
          (nthBit (unpackSnd st) (List.replicate (a₂.length * d_u.length) true ++ u_u))
          (iteBits (unpackFst (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
            (signedLtBits (sMatGet d_u w_u flowMat u_u' a₂) (sMatGet d_u w_u capMat u_u' a₂))) d_u))
            (unaryEq u_u (unpackSnd (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
              (signedLtBits (sMatGet d_u w_u flowMat u_u' a₂) (sMatGet d_u w_u capMat u_u' a₂))) d_u))) []) with
          | true :: _ => true | _ => false) d_u) := by
      intro a₁ a₂ ha
      have hnb : nthBit (unpackFst st) a₁ = nthBit (unpackFst st) a₂ := by rw [nthBit_eq, nthBit_eq, ha]
      have hsm : ∀ M u_u', sMatGet d_u w_u M u_u' a₁ = sMatGet d_u w_u M u_u' a₂ := by
        intro M u_u'; unfold sMatGet sliceAt; rw [ha]
      simp only [hnb, ha, hsm]
    let pmatRowFn : List Bool → List Bool := fun a =>
      buildRow (fun u_u => match iteBits (nthBit (unpackFst st) a)
        (nthBit (unpackSnd st) (List.replicate (a.length * d_u.length) true ++ u_u))
        (iteBits (unpackFst (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
          (signedLtBits (sMatGet d_u w_u flowMat u_u' a) (sMatGet d_u w_u capMat u_u' a))) d_u))
          (unaryEq u_u (unpackSnd (firstIdxAux (fun u_u' => boolAnd (nthBit (unpackFst st) u_u')
            (signedLtBits (sMatGet d_u w_u flowMat u_u' a) (sMatGet d_u w_u capMat u_u' a))) d_u))) []) with
        | true :: _ => true | _ => false) d_u
    have hslice := BitPolyBird.sliceAt_concatRows d_u pmatRowFn d_u (List.replicate v.val true)
      (fun _ => buildRow_length _ _) hrow_dep (by simp [hd, v.isLt])
    have hbit_eq : nthBit (concatRows pmatRowFn d_u) idx =
        nthBit (pmatRowFn (List.replicate v.val true)) (List.replicate u.val true) := by
      rw [nthBit_eq, nthBit_eq, hidx, List.length_replicate]
      have hr : (concatRows pmatRowFn d_u)[v.val * d + u.val]? =
          (sliceAt d_u (concatRows pmatRowFn d_u) (List.replicate v.val true))[u.val]? := by
        unfold sliceAt; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.length_replicate, hd]
      rw [hr, hslice]
    trans nthBit (pmatRowFn (List.replicate v.val true)) (List.replicate u.val true)
    · exact hbit_eq
    let f_pmat : ℕ → Bool := fun i =>
      if hi : i < d then
        match (CutSearch.residualPathsStep c f P).get v with
        | some (_ :: u' :: _) => decide (u' = ⟨i, hi⟩)
        | _ => false
      else false
    have hbr : pmatRowFn (List.replicate v.val true) = List.ofFn (fun i : Fin d_u.length => f_pmat i.val) :=
      RandomizedRestoration.buildRow_eq_ofFn _ f_pmat d_u fun u_u hu_u => by
      have hud : u_u.length < d := by omega
      dsimp only [f_pmat]; rw [dif_pos hud, CutSearch.residualPathsStep, List.Vector.get_ofFn,
        hreach_rep v (List.replicate v.val true) (by simp)]
      cases hPv : P.get v with
      | some pv =>
        simp only [Option.isSome_some, ite_true, iteBits_true]
        rw [hpmat_rep v ⟨u_u.length, hud⟩ _ (by simp [hd]), hPv]
        cases pv with
        | nil => rfl
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons u' _ => by_cases h : u' = ⟨u_u.length, hud⟩ <;> simp [h]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, iteBits_false]
        have hp := hpred_eq v (List.replicate v.val true) (by simp)
        cases hfd : (List.finRange d).find? (fun u' => (P.get u').isSome && decide (f u' v < (c u' v : ℤ))) with
        | none => rw [hfd] at hp; simp [hp, iteBits]
        | some u' =>
          rw [hfd] at hp; rcases hp with ⟨h1, h2⟩
          rw [h1, iteBits_true, unaryEq_eq, h2]
          have hu_some : (P.get u').isSome = true := by
            have := List.find?_some hfd; simp only [Bool.and_eq_true] at this; exact this.1
          cases hPu : P.get u' with
          | none => simp [hPu] at hu_some
          | some pu =>
            rcases CutSearch.path_head (hval u' pu hPu).1 with ⟨rest, rfl⟩
            have heq_u : u' = ⟨u_u.length, hud⟩ ↔ u_u.length = u'.val :=
              ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
            by_cases h : u_u.length = u'.val <;> simp [h, heq_u, hPu]
    rw [hbr, nthBit_eq, List.length_replicate, List.getElem?_eq_getElem (by rw [List.length_ofFn, hd]; exact u.isLt),
      Option.getD_some, List.getElem_ofFn]; simp only [f_pmat, dif_pos u.isLt]
    cases (CutSearch.residualPathsStep c f P).get v with
    | none => rfl
    | some pv =>
      cases pv with
      | nil => rfl
      | cons _ rest =>
        cases rest with
        | nil => rfl
        | cons u' _ => by_cases h : u' = u <;> simp [h]

theorem residualPathsBits_spec {d : ℕ} (c : Fin d → Fin d → ℕ) (f : Fin d → Fin d → ℤ) (s : Fin d)
    (d_u w_u capMat flowMat s_u : List Bool)
    (hd : d_u.length = d) (hs : s_u.length = s.val)
    (hcap : SMatRep (fun u v => (c u v : ℤ)) d_u w_u capMat)
    (hfl : SMatRep f d_u w_u flowMat) :
    PathTabRep (CutSearch.residualPaths c f s d) (residualPathsBits d_u w_u capMat flowMat s_u) := by
  let loopCap := List.replicate (2 * d_u.length + (List.replicate (d_u.length * d_u.length) true).length + 10) true
  let step := fun (_ : List Bool) (st : List Bool) => residualBfsStep d_u w_u capMat flowMat st
  have hinv : ∀ (cl : List Bool),
      (rawLoop (initPathTable d_u s_u) step cl).length ≤ loopCap.length ∧
      PathTabRep (CutSearch.residualPaths c f s cl.length) (rawLoop (initPathTable d_u s_u) step cl) := by
    intro cl; induction cl with
    | nil =>
      refine ⟨by simp only [rawLoop, initPathTable, loopCap, packPair_length, buildRow_length, List.length_replicate]; omega,
        initPathTable_rep s d_u s_u hd hs⟩
    | cons _ cs ih =>
      obtain ⟨_, ih_rep⟩ := ih
      have hval := CutSearch.residualPaths_valid c f s cs.length
      have hrep := residualBfsStep_rep c f s (CutSearch.residualPaths c f s cs.length) hval
        d_u w_u capMat flowMat _ hd hcap hfl ih_rep
      refine ⟨?_, hrep⟩
      dsimp only [rawLoop, step, residualBfsStep]
      simp only [loopCap, packPair_length, buildRow_length,
        BitPolyBird.concatRows_length_eq _ d_u d_u.length (fun _ => buildRow_length _ _),
        List.length_replicate]; omega
  have heq : residualPathsBits d_u w_u capMat flowMat s_u = rawLoop (initPathTable d_u s_u) step d_u :=
    fixedLoop_eq_rawLoop_of_len loopCap (initPathTable d_u s_u) step d_u (fun p _ => (hinv p).1)
  rw [heq]; have h2 := (hinv d_u).2; rwa [hd] at h2

/-! ## 2. Exact semantic refinement of `checkCutAnswerBits` -/

theorem checkCutAnswerBits_eq {d : ℕ} (c : Fin d → Fin d → ℕ) (f : Fin d → Fin d → ℤ)
    (s t : Fin d) (A : Fin d → Bool)
    (d_u w_u capMat flowMat s_u t_u reach : List Bool)
    (hd : d_u.length = d) (hs : s_u.length = s.val) (ht : t_u.length = t.val)
    (hcap : SMatRep (fun u v => (c u v : ℤ)) d_u w_u capMat)
    (hfl : SMatRep f d_u w_u flowMat)
    (hreach : ∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val → nthBit reach v_u = if A v then [true] else [])
    (hdiv_bound : ∀ u : Fin d, ∑ v : Fin d, (f u v).natAbs < 2 ^ w_u.length) :
    checkCutAnswerBits d_u w_u capMat flowMat s_u t_u reach =
      if CutSearch.checkAnswer c s t ⟨tabulateMatrix f, List.Vector.ofFn A⟩ then [true] else [] := by
  have hsum_eq : ∀ (u : Fin d) (u_u : List Bool), u_u.length = u.val →
      signedBitsVal (signedSumLoop w_u (fun v_u => sMatGet d_u w_u flowMat u_u v_u) d_u) =
        ∑ v : Fin d, f u v := by
    intro u u_u hu
    let g : ℕ → ℤ := fun vi => if h : vi < d then f u ⟨vi, h⟩ else 0
    have hfg : ∀ v_u, v_u.length < d_u.length → signedBitsVal (sMatGet d_u w_u flowMat u_u v_u) = g v_u.length := by
      intro v_u hv; have hvd : v_u.length < d := by omega
      dsimp only [g]; rw [dif_pos hvd]; exact hfl.2.2 u ⟨v_u.length, hvd⟩ u_u v_u hu rfl
    have hsum_fin : ∑ vi ∈ Finset.range d_u.length, g vi = ∑ v : Fin d, f u v := by
      rw [hd, ← Fin.sum_univ_eq_sum_range g d]
      apply Finset.sum_congr rfl; intro v _; simp [g, v.isLt]
    have hsum_abs : ∑ vi ∈ Finset.range d_u.length, (g vi).natAbs = ∑ v : Fin d, (f u v).natAbs := by
      rw [hd, ← Fin.sum_univ_eq_sum_range (fun vi => (g vi).natAbs) d]
      apply Finset.sum_congr rfl; intro v _; simp [g, v.isLt]
    rw [signedSumLoop_val w_u _ g d_u hfg (by rw [hsum_abs]; exact hdiv_bound u), hsum_fin]
  have hpairs_eq :
      boolNot (unpackFst (firstIdxAux (fun u_u => unpackFst (firstIdxAux (fun v_u =>
        boolNot (boolAnd (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (signedNegBits (sMatGet d_u w_u flowMat v_u u_u)))
          (boolAnd (signedLeBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))
            (boolOr (boolNot (nthBit reach u_u))
              (boolOr (nthBit reach v_u) (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))))))) d_u)) d_u)) =
      if (∀ u v : Fin d, f u v = -f v u ∧ f u v ≤ (c u v : ℤ) ∧ (A u = true → A v = false → f u v = (c u v : ℤ))) then [true] else [] := by
    let p_uv : Fin d → Fin d → Bool := fun u v =>
      !(decide (f u v = -f v u) && decide (f u v ≤ (c u v : ℤ)) && (!A u || A v || decide (f u v = (c u v : ℤ))))
    have hinner : ∀ (u : Fin d) (u_u : List Bool), u_u.length = u.val →
        unpackFst (firstIdxAux (fun v_u =>
          boolNot (boolAnd (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (signedNegBits (sMatGet d_u w_u flowMat v_u u_u)))
            (boolAnd (signedLeBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))
              (boolOr (boolNot (nthBit reach u_u))
                (boolOr (nthBit reach v_u) (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))))))) d_u) =
        if ∃ v : Fin d, p_uv u v = true then [true] else [] := by
      intro u u_u hu
      have hsp := firstIdxAux_spec
        (fun v_u => boolNot (boolAnd (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (signedNegBits (sMatGet d_u w_u flowMat v_u u_u)))
          (boolAnd (signedLeBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))
            (boolOr (boolNot (nthBit reach u_u))
              (boolOr (nthBit reach v_u) (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u)))))))
        (fun vi => if h : vi < d then p_uv u ⟨vi, h⟩ else false) d_u (fun v_u hv => by
        have hvd : v_u.length < d := by omega
        rw [dif_pos hvd, signedEqBits_eq, signedNegBits_val, signedLeBits_eq, signedEqBits_eq,
          hfl.2.2 u ⟨v_u.length, hvd⟩ u_u v_u hu rfl, hfl.2.2 ⟨v_u.length, hvd⟩ u v_u u_u rfl hu,
          hcap.2.2 u ⟨v_u.length, hvd⟩ u_u v_u hu rfl, hreach u u_u hu, hreach ⟨v_u.length, hvd⟩ v_u rfl]
        dsimp only [p_uv]
        have hbool : ∀ (b1 b2 b5 : Prop) [Decidable b1] [Decidable b2] [Decidable b5] (a1 a2 : Bool),
            (match boolNot (boolAnd (if b1 then [true] else [])
              (boolAnd (if b2 then [true] else [])
                (boolOr (boolNot (if a1 = true then [true] else []))
                  (boolOr (if a2 = true then [true] else []) (if b5 then [true] else []))))) with
              | true :: _ => true | _ => false) =
            !(decide b1 && decide b2 && (!a1 || a2 || decide b5)) := by
          intro b1 b2 b5 _ _ _ a1 a2
          by_cases c1 : b1 <;> by_cases c2 : b2 <;> by_cases c5 : b5 <;> cases a1 <;> cases a2 <;>
            simp only [c1, c2, c5, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true] <;> rfl
        exact hbool _ _ _ (A u) (A ⟨v_u.length, hvd⟩))
      cases hf : (List.finRange d_u.length).find? (fun i => if h : i.val < d then p_uv u ⟨i.val, h⟩ else false) with
      | none =>
        rw [hf] at hsp; rw [hsp]; rw [if_neg]; rintro ⟨v, hv⟩
        have hfalse := List.find?_eq_none.mp hf ⟨v.val, by omega⟩ (List.mem_finRange _)
        rw [dif_pos v.isLt] at hfalse; rw [hv] at hfalse; exact hfalse rfl
      | some j =>
        rw [hf] at hsp; rw [hsp.1]; rw [if_pos]
        have hj := List.find?_some hf; rw [dif_pos (by omega)] at hj; exact ⟨⟨j.val, by omega⟩, hj⟩
    have houter := firstIdxAux_spec
      (fun u_u => unpackFst (firstIdxAux (fun v_u =>
        boolNot (boolAnd (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (signedNegBits (sMatGet d_u w_u flowMat v_u u_u)))
          (boolAnd (signedLeBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))
            (boolOr (boolNot (nthBit reach u_u))
              (boolOr (nthBit reach v_u) (signedEqBits (sMatGet d_u w_u flowMat u_u v_u) (sMatGet d_u w_u capMat u_u v_u))))))) d_u))
      (fun ui => if h : ui < d then decide (∃ v : Fin d, p_uv ⟨ui, h⟩ v = true) else false)
      d_u (fun u_u hu => by
        have hud : u_u.length < d := by omega
        rw [dif_pos hud, hinner ⟨u_u.length, hud⟩ u_u rfl]
        by_cases h : ∃ v : Fin d, p_uv ⟨u_u.length, hud⟩ v = true <;> simp [h])
    have hall_iff : (∀ u v : Fin d, f u v = -f v u ∧ f u v ≤ (c u v : ℤ) ∧ (A u = true → A v = false → f u v = (c u v : ℤ))) ↔
        ¬ ∃ u v : Fin d, p_uv u v = true := by
      simp only [not_exists]
      apply forall_congr'; intro u; apply forall_congr'; intro v
      dsimp only [p_uv]
      by_cases h1 : f u v = -f v u <;> by_cases h2 : f u v ≤ (c u v : ℤ) <;>
      cases h3 : A u <;> cases h4 : A v <;> by_cases h5 : f u v = (c u v : ℤ) <;>
        simp [h1, h2, h3, h4, h5]
    cases hf : (List.finRange d_u.length).find? (fun i => if h : i.val < d then decide (∃ v : Fin d, p_uv ⟨i.val, h⟩ v = true) else false) with
    | none =>
      rw [hf] at houter; rw [houter]; dsimp only [boolNot]; rw [if_pos]
      rw [hall_iff]; rintro ⟨u, v, hv⟩
      have hfalse := List.find?_eq_none.mp hf ⟨u.val, by omega⟩ (List.mem_finRange _)
      rw [dif_pos u.isLt, decide_eq_true ⟨v, hv⟩] at hfalse; exact hfalse rfl
    | some j =>
      rw [hf] at houter; rw [houter.1]; dsimp only [boolNot]; rw [if_neg]
      rw [hall_iff, not_not]
      have hj := List.find?_some hf; rw [dif_pos (by omega), decide_eq_true_eq] at hj
      rcases hj with ⟨v, hv⟩; exact ⟨⟨j.val, by omega⟩, v, hv⟩
  have hcons_eq :
      boolNot (unpackFst (firstIdxAux (fun u_u =>
        boolAnd (boolNot (boolOr (unaryEq u_u s_u) (unaryEq u_u t_u)))
          (boolNot (signedIsZeroBits (signedSumLoop w_u (fun v_u => sMatGet d_u w_u flowMat u_u v_u) d_u)))) d_u)) =
      if (∀ u : Fin d, u ≠ s → u ≠ t → ∑ v : Fin d, f u v = 0) then [true] else [] := by
    let p_u : Fin d → Bool := fun u => decide (u ≠ s ∧ u ≠ t ∧ ∑ v : Fin d, f u v ≠ 0)
    have hsp := firstIdxAux_spec
      (fun u_u => boolAnd (boolNot (boolOr (unaryEq u_u s_u) (unaryEq u_u t_u)))
        (boolNot (signedIsZeroBits (signedSumLoop w_u (fun v_u => sMatGet d_u w_u flowMat u_u v_u) d_u))))
      (fun ui => if h : ui < d then p_u ⟨ui, h⟩ else false) d_u (fun u_u hu => by
      have hud : u_u.length < d := by omega
      rw [dif_pos hud, unaryEq_eq, unaryEq_eq, hs, ht, signedIsZeroBits_eq, hsum_eq ⟨u_u.length, hud⟩ u_u rfl]
      dsimp only [p_u]
      have hes : (⟨u_u.length, hud⟩ : Fin d) = s ↔ u_u.length = s.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      have het : (⟨u_u.length, hud⟩ : Fin d) = t ↔ u_u.length = t.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      simp only [ne_eq, hes, het]
      have hbool3 : ∀ (b1 b2 b3 : Prop) [Decidable b1] [Decidable b2] [Decidable b3],
          (match boolAnd (boolNot (boolOr (if b1 then [true] else []) (if b2 then [true] else [])))
            (boolNot (if b3 then [true] else [])) with
            | true :: _ => true | _ => false) = decide (¬ b1 ∧ ¬ b2 ∧ ¬ b3) := by
        intro b1 b2 b3 _ _ _
        by_cases c1 : b1 <;> by_cases c2 : b2 <;> by_cases c3 : b3 <;>
          simp only [c1, c2, c3, ite_true, ite_false, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, and_true, true_and, and_false, false_and] <;> rfl
      exact hbool3 _ _ _)
    cases hf : (List.finRange d_u.length).find? (fun i => if h : i.val < d then p_u ⟨i.val, h⟩ else false) with
    | none =>
      rw [hf] at hsp; rw [hsp]; dsimp only [boolNot]; rw [if_pos]
      intro u hus hut; by_contra hne
      have hfalse := List.find?_eq_none.mp hf ⟨u.val, by omega⟩ (List.mem_finRange _)
      rw [dif_pos u.isLt] at hfalse; exact hfalse (by simp [p_u, hus, hut, hne])
    | some j =>
      rw [hf] at hsp; rw [hsp.1]; dsimp only [boolNot]; rw [if_neg]
      have hj := List.find?_some hf; rw [dif_pos (by omega)] at hj
      simp only [p_u, decide_eq_true_eq] at hj
      intro hall; exact hj.2.2 (hall ⟨j.val, by omega⟩ hj.1 hj.2.1)
  unfold checkCutAnswerBits
  rw [hpairs_eq, hcons_eq, hreach s s_u hs, hreach t t_u ht]
  have hcheck : CutSearch.checkAnswer c s t ⟨tabulateMatrix f, List.Vector.ofFn A⟩ = true ↔
      (∀ u v : Fin d, f u v = -f v u ∧ f u v ≤ (c u v : ℤ) ∧ (A u = true → A v = false → f u v = (c u v : ℤ))) ∧
      (∀ u : Fin d, u ≠ s → u ≠ t → ∑ v : Fin d, f u v = 0) ∧
      A s = true ∧ A t = false := by
    rw [CutSearch.checkAnswer_spec]
    have hrm : readMatrix (tabulateMatrix f) = f := readMatrix_tabulate f
    rw [hrm]
    simp only [CutSearch.FeasibleFlow, List.Vector.get_ofFn, CutSearch.divergence]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨fun u v => ⟨h1 u v, h2 u v, h6 u v⟩, h3, h4, h5⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨fun u v => (h1 u v).1, fun u v => (h1 u v).2.1, h2⟩, h3, h4, fun u v => (h1 u v).2.2⟩
  rw [show (if CutSearch.checkAnswer c s t ⟨tabulateMatrix f, List.Vector.ofFn A⟩ = true then [true] else []) =
      (if (∀ u v : Fin d, f u v = -f v u ∧ f u v ≤ (c u v : ℤ) ∧ (A u = true → A v = false → f u v = (c u v : ℤ))) ∧
        (∀ u : Fin d, u ≠ s → u ≠ t → ∑ v : Fin d, f u v = 0) ∧ A s = true ∧ A t = false then [true] else []) by
    congr 1; exact propext hcheck]
  have hbool4 : ∀ (p1 p2 : Prop) [Decidable p1] [Decidable p2] (a1 a2 : Bool),
      boolAnd (if p1 then [true] else [])
        (boolAnd (if p2 then [true] else [])
          (boolAnd (if a1 = true then [true] else []) (boolNot (if a2 = true then [true] else [])))) =
      if (p1 ∧ p2 ∧ a1 = true ∧ a2 = false) then [true] else [] := by
    intro p1 p2 _ _ a1 a2
    by_cases c1 : p1 <;> by_cases c2 : p2 <;> cases a1 <;> cases a2 <;>
      simp only [c1, c2, ite_true, ite_false, Bool.false_eq_true, and_true, true_and, and_false, false_and] <;> rfl
  exact hbool4 _ _ (A s) (A t)

end BitPolyCutSolver
end MMN.RandomizedQuartic
