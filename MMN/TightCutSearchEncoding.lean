/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutWeightEncoding
import MMN.BitProgramSemanticAlignment
import MMN.WeightRecoveryAlignment

/-! # Bitstring quotient capacities and tight-cut search
-/

namespace MMN.RandomizedQuartic
namespace TightCutSearchEncoding

open scoped BigOperators
open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils
open BitPolyCutSolver BitPolyStepEngines BitProgramSemanticAlignment
open CutWeightEncoding WeightRecoveryAlignment

/-! ## 1. Prefix-consistency of `CutSearch.residualPaths` -/

def PathTablePrefixConsistent {d : ℕ} (P : CutSearch.Paths d) : Prop :=
  ∀ (v u : Fin d) (rest : List (Fin d)),
    P.get v = some (v :: u :: rest) → P.get u = some (u :: rest)

theorem residualPaths_prefixConsistent {d : ℕ} (c : Fin d → Fin d → ℕ)
    (f : Fin d → Fin d → ℤ) (s : Fin d) (j : ℕ) :
    PathTablePrefixConsistent (CutSearch.residualPaths c f s j) := by
  induction j with
  | zero =>
    intro v u rest hv
    simp only [CutSearch.residualPaths, CutSearch.initialPaths, List.Vector.get_ofFn] at hv
    split_ifs at hv <;> simp at hv
  | succ j ih =>
    intro v u rest hv
    have hvalid := CutSearch.residualPaths_valid c f s j
    simp only [CutSearch.residualPaths, CutSearch.residualPathsStep, List.Vector.get_ofFn] at hv ⊢
    cases hpv : (CutSearch.residualPaths c f s j).get v with
    | some pv =>
      rw [hpv] at hv
      have hpv_eq : pv = v :: u :: rest := Option.some.inj hv
      subst hpv_eq
      have hpu := ih v u rest hpv
      rw [hpu]
    | none =>
      rw [hpv] at hv
      cases hfind : (List.finRange d).find? (fun w => ((CutSearch.residualPaths c f s j).get w).isSome && decide (f w v < (c w v : ℤ))) with
      | none => rw [hfind] at hv; simp at hv
      | some w =>
        rw [hfind] at hv; dsimp only at hv
        cases hpw : (CutSearch.residualPaths c f s j).get w with
        | none => rw [hpw] at hv; simp at hv
        | some pw =>
          rw [hpw] at hv
          simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hv
          rcases hv with ⟨_, hpw_eq⟩
          rcases CutSearch.path_head (hvalid w pw hpw).1 with ⟨wrest, hw_eq⟩
          subst hw_eq
          have hwu : w = u := (List.cons.inj hpw_eq).1
          subst hwu
          rw [hpw, hpw_eq]

/-! ## 2. Exact specification of `tracePathArcs` -/

private theorem path_len_le {d : ℕ} {c : Fin d → Fin d → ℕ} {f : Fin d → Fin d → ℤ}
    {s v : Fin d} {p : List (Fin d)} (hp : CutSearch.ResidualPath c f s v p) :
    p.length ≤ d := by
  have hnd := CutSearch.path_nodup hp
  have h1 := hnd.length_le_card
  simpa using h1

private theorem path_cons_ne_start {d : ℕ} {c : Fin d → Fin d → ℕ} {f : Fin d → Fin d → ℤ}
    {s v u : Fin d} {rest : List (Fin d)}
    (hp : CutSearch.ResidualPath c f s v (v :: u :: rest)) : v ≠ s := by
  cases hp with
  | extend hu hfresh _ =>
    have hs_mem : s ∈ u :: rest := by
      have hmem : ∀ v q, CutSearch.ResidualPath c f s v q → s ∈ q := by
        intro v q hq
        induction hq with
        | start => exact List.mem_cons_self ..
        | extend _ _ _ ih => exact List.mem_cons_of_mem _ ih
      exact hmem u (u :: rest) hu
    intro hvs
    subst hvs
    exact hfresh hs_mem

private theorem tracePathArcsStep_spec {d : ℕ} (P : CutSearch.Paths d)
    (d_u s_u pmat : List Bool) (hd : d_u.length = d)
    (s : Fin d) (hs : s_u.length = s.val)
    (hpmat : ∀ (v u : Fin d) (idx : List Bool), idx.length = v.val * d + u.val →
      nthBit pmat idx = match P.get v with
        | some (_ :: u' :: _) => if u' = u then [true] else []
        | _ => [])
    (cur : Fin d) (cur_u : List Bool) (hcur : cur_u.length = cur.val)
    (arcMat : List Bool) (A : Fin d → Fin d → Bool)
    (harc : ∀ (a b : Fin d) (idx : List Bool), idx.length = a.val * d + b.val →
      nthBit arcMat idx = if A a b then [true] else []) :
    (cur = s →
      tracePathArcsStep d_u s_u pmat (packPair cur_u arcMat) = packPair cur_u arcMat) ∧
    (∀ (prev : Fin d) (rest : List (Fin d)), cur ≠ s → P.get cur = some (cur :: prev :: rest) →
      ∃ prev_u newArcs,
        tracePathArcsStep d_u s_u pmat (packPair cur_u arcMat) = packPair prev_u newArcs ∧
        prev_u.length = prev.val ∧
        newArcs.length = d * d ∧
        ∀ (a b : Fin d) (idx : List Bool), idx.length = a.val * d + b.val →
          nthBit newArcs idx = if (A a b || (decide (a = prev) && decide (b = cur))) then [true] else []) := by
  constructor
  · intro hcs
    unfold tracePathArcsStep; dsimp only
    rw [unpackFst_packPair, unpackSnd_packPair, unaryEq_eq, hcur, hs, hcs, if_pos rfl, iteBits_true]
  · intro prev rest hne hPcur
    unfold tracePathArcsStep; dsimp only
    have hneq_len : cur_u.length ≠ s_u.length := by rw [hcur, hs]; intro h; exact hne (Fin.ext h)
    rw [unpackFst_packPair, unpackSnd_packPair, unaryEq_eq, if_neg hneq_len, iteBits_false]
    have hpred := firstIdxAux_spec
      (fun u_u => nthBit pmat (List.replicate (cur_u.length * d_u.length) true ++ u_u))
      (fun ui => decide (ui = prev.val)) d_u (fun u_u hu => by
        have hud : u_u.length < d := by omega
        have hpm := hpmat cur ⟨u_u.length, hud⟩ (List.replicate (cur_u.length * d_u.length) true ++ u_u)
          (by simp [hcur, hd])
        rw [hpm, hPcur]
        dsimp only
        by_cases he : prev = ⟨u_u.length, hud⟩
        · have hev : u_u.length = prev.val := (congrArg Fin.val he).symm
          rw [if_pos he, decide_eq_true hev]
        · have hev : u_u.length ≠ prev.val := fun h => he (Fin.ext h.symm)
          rw [if_neg he, decide_eq_false hev])
    have hfind : (List.finRange d_u.length).find? (fun i => decide (i.val = prev.val)) =
        some ⟨prev.val, by omega⟩ := by
      have h1 : ∀ (l : List (Fin d_u.length)), (⟨prev.val, by omega⟩ : Fin d_u.length) ∈ l →
          l.find? (fun i => decide (i.val = prev.val)) = some ⟨prev.val, by omega⟩ := by
        intro l hl; induction l with
        | nil => cases hl
        | cons x xs ih =>
          simp only [List.find?]
          by_cases hx : x.val = prev.val
          · simp only [hx, decide_true]; congr 1; exact Fin.ext hx
          · simp only [hx, decide_false]
            rcases List.mem_cons.mp hl with rfl | hxs
            · exact absurd rfl hx
            · exact ih hxs
      exact h1 _ (List.mem_finRange _)
    rw [hfind] at hpred
    rcases hpred with ⟨hpred_ok, hpred_len⟩
    rw [hpred_ok, iteBits_true]
    refine ⟨_, _, rfl, hpred_len, ?_, ?_⟩
    · rw [BitPolyBird.concatRows_length_eq _ d_u d_u.length (fun _ => buildRow_length _ _), hd]
    · intro a b idx hidx
      let rowFn : List Bool → List Bool := fun a_u =>
        buildRow (fun b_u =>
          match boolOr (nthBit arcMat (List.replicate (a_u.length * d_u.length) true ++ b_u))
            (boolAnd (unaryEq a_u (unpackSnd (firstIdxAux (fun u_u => nthBit pmat (List.replicate (cur_u.length * d_u.length) true ++ u_u)) d_u))) (unaryEq b_u cur_u)) with
          | true :: _ => true | _ => false) d_u
      have hcongr_row : ∀ u v, u.length = v.length → rowFn u = rowFn v := by
        intro u v huv; dsimp only [rowFn]
        apply congrArg (fun f => buildRow f d_u)
        funext b_u
        have hn1 : nthBit arcMat (List.replicate (u.length * d_u.length) true ++ b_u) =
            nthBit arcMat (List.replicate (v.length * d_u.length) true ++ b_u) := by
          unfold nthBit; simp [huv]
        simp only [hn1, unaryEq_eq, huv]
      have hbit : (concatRows rowFn d_u)[a.val * d + b.val]?.getD false =
          ((rowFn (List.replicate a.val true))[b.val]?.getD false) := by
        have hslice : sliceAt d_u (concatRows rowFn d_u) (List.replicate a.val true) = rowFn (List.replicate a.val true) :=
          sliceAt_concatRows d_u rowFn d_u (List.replicate a.val true)
            (fun u => by dsimp only [rowFn]; rw [buildRow_length])
            hcongr_row (by simp [hd, a.isLt])
        unfold sliceAt at hslice
        have hget := congrArg (fun l => l[b.val]?.getD false) hslice
        simp only [List.length_replicate, hd] at hget
        rw [List.getElem?_take_of_lt b.isLt, List.getElem?_drop] at hget
        exact hget
      rw [nthBit_eq, hidx]
      change (if ((concatRows rowFn d_u)[a.val * d + b.val]?.getD false) then [true] else []) = _
      rw [hbit]
      dsimp only [rowFn]
      have hbr := RandomizedRestoration.buildRow_eq_ofFn (fun b_u =>
        match boolOr (nthBit arcMat (List.replicate ((List.replicate a.val true).length * d_u.length) true ++ b_u))
          (boolAnd (unaryEq (List.replicate a.val true) (unpackSnd (firstIdxAux (fun u_u => nthBit pmat (List.replicate (cur_u.length * d_u.length) true ++ u_u)) d_u))) (unaryEq b_u cur_u)) with
        | true :: _ => true | _ => false)
        (fun bi =>
          match boolOr (nthBit arcMat (List.replicate ((List.replicate a.val true).length * d_u.length) true ++ List.replicate bi true))
            (boolAnd (unaryEq (List.replicate a.val true) (unpackSnd (firstIdxAux (fun u_u => nthBit pmat (List.replicate (cur_u.length * d_u.length) true ++ u_u)) d_u))) (unaryEq (List.replicate bi true) cur_u)) with
          | true :: _ => true | _ => false) d_u (fun b_u _ => by
            have hn1 : nthBit arcMat (List.replicate ((List.replicate a.val true).length * d_u.length) true ++ b_u) =
                nthBit arcMat (List.replicate ((List.replicate a.val true).length * d_u.length) true ++ List.replicate b_u.length true) := by
              unfold nthBit; simp
            rw [hn1]; simp only [unaryEq_eq, List.length_replicate])
      have hbr_get := congrArg (fun l : List Bool => l[b.val]?.getD false) hbr
      rw [hbr_get, List.getElem?_eq_getElem (by rw [List.length_ofFn, hd]; exact b.isLt), Option.getD_some, List.getElem_ofFn]
      rw [harc a b _ (by simp [hd]), unaryEq_eq, unaryEq_eq, List.length_replicate, List.length_replicate, hpred_len, hcur]
      have hap : a.val = prev.val ↔ a = prev := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have hbc : b.val = cur.val ↔ b = cur := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [hap, hbc]
      cases A a b <;> by_cases h1 : a = prev <;> by_cases h2 : b = cur <;> simp [h1, h2, boolOr, boolAnd]

theorem tracePathArcs_spec {d : ℕ} (c : Fin d → Fin d → ℕ) (f : Fin d → Fin d → ℤ)
    (s t : Fin d) (p : List (Fin d))
    (hPt : (CutSearch.residualPaths c f s d).get t = some p)
    (d_u s_u t_u pmat : List Bool)
    (hd : d_u.length = d) (hs : s_u.length = s.val) (ht : t_u.length = t.val)
    (hpmat : ∀ (v u : Fin d) (idx : List Bool), idx.length = v.val * d + u.val →
      nthBit pmat idx = match (CutSearch.residualPaths c f s d).get v with
        | some (_ :: u' :: _) => if u' = u then [true] else []
        | _ => []) :
    ∀ (u v : Fin d) (idx : List Bool), idx.length = u.val * d + v.val →
      nthBit (tracePathArcs d_u s_u t_u pmat) idx =
        if (v, u) ∈ CutSearch.pathArcs p then [true] else [] := by
  let P := CutSearch.residualPaths c f s d
  have hvalid := CutSearch.residualPaths_valid c f s d
  have hpref := residualPaths_prefixConsistent c f s d
  let cap := List.replicate (2 * d_u.length + (List.replicate (d_u.length * d_u.length) true).length + 10) true
  let initSt := packPair (List.replicate t_u.length true) (List.replicate (d_u.length * d_u.length) false)
  let step := fun (_ : List Bool) (st : List Bool) => tracePathArcsStep d_u s_u pmat st
  have hstep_inv : ∀ (cl : List Bool),
      ∃ (cur : Fin d) (rem : List (Fin d)) (cur_u arcMat : List Bool),
        rawLoop initSt step cl = packPair cur_u arcMat ∧
        P.get cur = some rem ∧ CutSearch.ResidualPath c f s cur rem ∧
        (rem = [s] ∨ rem.length + cl.length ≤ p.length) ∧
        (∀ x, x ∈ CutSearch.pathArcs rem → x ∈ CutSearch.pathArcs p) ∧
        cur_u.length = cur.val ∧
        arcMat.length = d * d ∧
        (rawLoop initSt step cl).length ≤ cap.length ∧
        ∀ (a b : Fin d) (idx : List Bool), idx.length = a.val * d + b.val →
          nthBit arcMat idx =
            if ((b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs rem) then [true] else [] := by
    intro cl
    induction cl with
    | nil =>
      refine ⟨t, p, List.replicate t_u.length true, List.replicate (d_u.length * d_u.length) false,
        rfl, hPt, (hvalid t p hPt).1, Or.inr (by simp), fun _ h => h, ?_, ?_, ?_, ?_⟩
      · simp [ht]
      · simp [hd]
      · simp only [rawLoop, initSt, cap, packPair_length, List.length_replicate, ht, hd]
        have := t.isLt; omega
      · intro a b idx hidx
        simp only [and_not_self, ite_false]
        rw [nthBit_eq, hidx]
        have hlt : a.val * d + b.val < d_u.length * d_u.length := by
          rw [hd]
          have ha := a.isLt; have hb := b.isLt
          have h1 : (a.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d ha
          rw [Nat.succ_mul] at h1; omega
        rw [List.getElem?_replicate, if_pos hlt]; rfl
    | cons _ tl ih =>
      rcases ih with ⟨cur, rem, cur_u, arcMat, hraw, hPcur, hRcur, hrem_len, hsub, hcur_len, harc_len, hst_len, harc_spec⟩
      have hsp := tracePathArcsStep_spec P d_u s_u pmat hd s hs hpmat cur cur_u hcur_len arcMat
        (fun a b => decide ((b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs rem))
        (fun a b idx hidx => by
          rw [harc_spec a b idx hidx]
          by_cases h : (b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs rem <;> simp [h])
      cases hRcur with
      | start =>
        refine ⟨s, [s], cur_u, arcMat, ?_, hPcur, CutSearch.ResidualPath.start, Or.inl rfl, hsub, hcur_len, harc_len, ?_, harc_spec⟩
        · simp only [rawLoop, step, hraw]; exact hsp.1 rfl
        · simp only [rawLoop, step, hraw, hsp.1 rfl]; rwa [hraw] at hst_len
      | extend hRprev hfresh hres =>
        rename_i prev rest
        have hne : cur ≠ s := path_cons_ne_start (CutSearch.ResidualPath.extend hRprev hfresh hres)
        rcases hsp.2 prev rest hne hPcur with ⟨prev_u, newArcs, hstep_eq, hprev_len, hnew_len, hnew_spec⟩
        have hPprev : P.get prev = some (prev :: rest) := hpref cur prev rest hPcur
        have hsub' : ∀ x, x ∈ CutSearch.pathArcs (prev :: rest) → x ∈ CutSearch.pathArcs p :=
          fun x hx => hsub x (by simp [CutSearch.pathArcs, hx])
        have hcur_not_arc : (cur, prev) ∉ CutSearch.pathArcs (prev :: rest) := by
          intro hm
          exact hfresh (CutSearch.pathArc_mem_vertices _ _ _ hm).1
        refine ⟨prev, prev :: rest, prev_u, newArcs, ?_, hPprev, hRprev, ?_, hsub', hprev_len, hnew_len, ?_, ?_⟩
        · simp only [rawLoop, step, hraw]; exact hstep_eq
        · rcases hrem_len with h1 | h2
          · simp at h1
          · right; simp only [List.length_cons] at h2 ⊢; omega
        · simp only [rawLoop, step, hraw, hstep_eq, cap, packPair_length, hprev_len, hnew_len, List.length_replicate, hd]
          have := prev.isLt; omega
        · intro a b idx hidx
          rw [hnew_spec a b idx hidx]
          have hmem_cur : (cur, prev) ∈ CutSearch.pathArcs p := hsub (cur, prev) (by simp [CutSearch.pathArcs])
          have hiff : (((b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs (cur :: prev :: rest)) ∨
              (a = prev ∧ b = cur)) ↔
              ((b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs (prev :: rest)) := by
            simp only [CutSearch.pathArcs, List.mem_cons, not_or, Prod.mk.injEq]
            constructor
            · rintro (⟨h1, _, h3⟩ | ⟨rfl, rfl⟩)
              · exact ⟨h1, h3⟩
              · exact ⟨hmem_cur, hcur_not_arc⟩
            · rintro ⟨h1, h2⟩
              by_cases he : b = cur ∧ a = prev
              · right; exact ⟨he.2, he.1⟩
              · left; exact ⟨h1, he, h2⟩
          by_cases hR : (b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs (prev :: rest)
          · rw [if_pos hR]
            rcases hiff.mpr hR with hA | ⟨h1, h2⟩
            · simp [decide_eq_true hA]
            · simp [decide_eq_true h1, decide_eq_true h2]
          · rw [if_neg hR]
            have h1 : ¬((b, a) ∈ CutSearch.pathArcs p ∧ (b, a) ∉ CutSearch.pathArcs (cur :: prev :: rest)) :=
              fun h => hR (hiff.mp (Or.inl h))
            have h2 : ¬(a = prev ∧ b = cur) := fun h => hR (hiff.mp (Or.inr h))
            rw [decide_eq_false h1, Bool.false_or]
            by_cases ha : a = prev
            · have hb : b ≠ cur := fun hb => h2 ⟨ha, hb⟩
              simp [decide_eq_true ha, decide_eq_false hb]
            · simp [decide_eq_false ha]
  have heq : tracePathArcs d_u s_u t_u pmat = unpackSnd (rawLoop initSt step d_u) := by
    unfold tracePathArcs; dsimp only
    rw [fixedLoop_eq_rawLoop_of_len cap initSt step d_u (fun cl _ => by
      rcases hstep_inv cl with ⟨_, _, _, _, _, _, _, _, _, _, _, hle, _⟩; exact hle)]
  rw [heq]
  rcases hstep_inv d_u with ⟨cur, rem, cur_u, arcMat, hraw, _, hRcur, hrem_len, _, _, _, _, harc_spec⟩
  rw [hraw, unpackSnd_packPair]
  have hrem_s : rem = [s] := by
    rcases hrem_len with h1 | h2
    · exact h1
    · have hp_le : p.length ≤ d := path_len_le (hvalid t p hPt).1
      have hr_pos : 1 ≤ rem.length := by cases hRcur <;> simp
      omega
  intro u v idx hidx
  rw [harc_spec u v idx hidx, hrem_s]
  simp [CutSearch.pathArcs]

/-! ## 3. Exact specification of `solveCutBits` -/

private theorem cutLoop_eq_of_le {d : ℕ} (c : Fin d → Fin d → ℕ) (s t : Fin d)
    {fuel1 fuel2 : ℕ} (hle : fuel1 ≤ fuel2) (F : MatrixTable ℤ d) (a : CutSearch.CutAnswer d)
    (h : CutSearch.cutLoop c s t fuel1 F = some a) :
    CutSearch.cutLoop c s t fuel2 F = some a := by
  induction fuel1 generalizing fuel2 F with
  | zero => simp [CutSearch.cutLoop] at h
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [CutSearch.cutLoop] at h ⊢
      cases hp : (CutSearch.residualPaths c (readMatrix F) s d).get t with
      | none => simp only [hp] at h ⊢; exact h
      | some p => simp only [hp] at h ⊢; exact ih (by omega) _ h

private theorem feasibleFlow_abs_bound {d : ℕ} {c : Fin d → Fin d → ℕ} {s t : Fin d}
    {f : Fin d → Fin d → ℤ} (hf : CutSearch.FeasibleFlow c s t f) (u v : Fin d) :
    (f u v).natAbs ≤ c u v + c v u := by
  have h1 : f u v ≤ (c u v : ℤ) := hf.2.1 u v
  have h2 : f v u ≤ (c v u : ℤ) := hf.2.1 v u
  have hskew : f u v = -f v u := hf.1 u v
  omega

private theorem feasibleFlow_row_abs_bound {d : ℕ} {c : Fin d → Fin d → ℕ} {s t : Fin d}
    {f : Fin d → Fin d → ℤ} (hf : CutSearch.FeasibleFlow c s t f) (u : Fin d) :
    ∑ v : Fin d, (f u v).natAbs ≤ 2 * ∑ x : Fin d, ∑ y : Fin d, c x y := by
  have h1 : ∑ v : Fin d, (f u v).natAbs ≤ ∑ v : Fin d, (c u v + c v u) :=
    Finset.sum_le_sum fun v _ => feasibleFlow_abs_bound hf u v
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ v : Fin d, c u v ≤ ∑ x : Fin d, ∑ y : Fin d, c x y :=
    Finset.single_le_sum (f := fun x : Fin d => ∑ y : Fin d, c x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  have h3 : ∑ v : Fin d, c v u ≤ ∑ x : Fin d, ∑ y : Fin d, c x y := by
    apply Finset.sum_le_sum; intro v _
    exact Finset.single_le_sum (f := fun y : Fin d => c v y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  omega

theorem solveCutBits_spec {d : ℕ} (c : Fin d → Fin d → ℕ) (s t : Fin d) (hne : s ≠ t)
    (d_u w_u capMat s_u t_u fuel_u : List Bool)
    (hd : d_u.length = d) (hs : s_u.length = s.val) (ht : t_u.length = t.val)
    (hw : 2 ≤ w_u.length)
    (hcap : SMatRep (fun u v => (c u v : ℤ)) d_u w_u capMat)
    (hbound : 2 * (∑ x : Fin d, ∑ y : Fin d, c x y) + 2 < 2 ^ w_u.length)
    (hfuel : 1 + ∑ v : Fin d, c s v ≤ fuel_u.length) :
    ∃ a : CutSearch.CutAnswer d,
      CutSearch.solveCut c s t = some a ∧
      unpackFst (solveCutBits d_u w_u capMat s_u t_u fuel_u) = [true] ∧
      ∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val →
        nthBit (unpackSnd (solveCutBits d_u w_u capMat s_u t_u fuel_u)) v_u =
          if a.side.get v then [true] else [] := by
  obtain ⟨a, ha⟩ := CutSearch.solveCut_complete c s t hne
  have ha_fuel : CutSearch.cutLoop c s t fuel_u.length (tabulateMatrix fun _ _ => 0) = some a :=
    cutLoop_eq_of_le c s t hfuel _ a ha
  let matLen := d_u.length * d_u.length * (w_u.length + 1)
  let loopCap := List.replicate (2 * matLen + d_u.length + 20) true
  let step := fun (_ : List Bool) (st : List Bool) => solveCutStep d_u w_u capMat s_u t_u st
  -- Main induction on cl starting from any feasible flow F
  have hloop : ∀ (cl : List Bool) (F : MatrixTable ℤ d) (flowMat reach0 : List Bool),
      CutSearch.FeasibleFlow c s t (readMatrix F) →
      SMatRep (readMatrix F) d_u w_u flowMat →
      reach0.length = d →
      CutSearch.cutLoop c s t cl.length F = some a →
      (∀ pref : List Bool, pref.length ≤ cl.length →
        (rawLoop (packPair [] (packPair [] (packPair flowMat reach0))) step pref).length ≤ loopCap.length) ∧
      ∃ flowOut reachOut,
        rawLoop (packPair [] (packPair [] (packPair flowMat reach0))) step cl =
          packPair [true] (packPair [true] (packPair flowOut reachOut)) ∧
        flowOut.length = matLen ∧ reachOut.length = d ∧
        ∀ (v : Fin d) (v_u : List Bool), v_u.length = v.val →
          nthBit reachOut v_u = if a.side.get v then [true] else [] := by
    intro cl
    induction cl with
    | nil =>
      intro F _ _ _ _ _ hcut
      simp [CutSearch.cutLoop] at hcut
    | cons _ tl ih =>
      intro F flowMat reach0 hFeas hfl hreach0 hcut
      -- Unfold one step of `rawLoop`. Since `step` ignores the clock prefix,
      -- the two fold orders agree after the first step.
      have hcomm : ∀ (st0 : List Bool) (xs : List Bool),
          rawLoop (step [] st0) step xs = step [] (rawLoop st0 step xs) := by
        intro st0 xs; induction xs with
        | nil => rfl
        | cons _ ys ihy =>
          simp only [rawLoop, step] at ihy ⊢
          rw [ihy]
      -- Compute one step from initSt
      let initSt := packPair [] (packPair [] (packPair flowMat reach0))
      have hinit_len : initSt.length ≤ loopCap.length := by
        simp only [initSt, loopCap, matLen, packPair_length, List.length_nil, hfl.2.1, hreach0, hd, List.length_replicate]
        omega
      let P := CutSearch.residualPaths c (readMatrix F) s d
      have hptab := residualPathsBits_spec c (readMatrix F) s d_u w_u capMat flowMat s_u hd hs hcap hfl
      simp only [CutSearch.cutLoop, List.length_cons] at hcut
      change (match P.get t with | none => _ | some _ => _) = _ at hcut
      cases hPt : P.get t with
      | none =>
        rw [hPt] at hcut
        dsimp only at hcut
        split_ifs at hcut with hchk
        · have ha_eq : (⟨F, List.Vector.ofFn fun v => (P.get v).isSome⟩ : CutSearch.CutAnswer d) = a :=
            Option.some.inj hcut
          have hnt : nthBit (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u)) t_u = [] := by
            rw [hptab.2.2.1 t t_u ht, hPt]; rfl
          have hdiv_b : ∀ u : Fin d, ∑ v : Fin d, (readMatrix F u v).natAbs < 2 ^ w_u.length := fun u =>
            lt_of_le_of_lt (feasibleFlow_row_abs_bound hFeas u) (by omega)
          have hchk_bits : checkCutAnswerBits d_u w_u capMat flowMat s_u t_u
              (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u)) = [true] := by
            have hce := checkCutAnswerBits_eq c (readMatrix F) s t (fun v => (P.get v).isSome)
              d_u w_u capMat flowMat s_u t_u (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u))
              hd hs ht hcap hfl hptab.2.2.1 hdiv_b
            have htab_eq : tabulateMatrix (readMatrix F) = F := by apply List.Vector.ext; intro i; apply List.Vector.ext; intro j; simp [tabulateMatrix, readMatrix, List.Vector.get_ofFn]
            dsimp only [P] at hce; simp only [htab_eq, hchk, ite_true] at hce
            exact hce
          have hstep1 : step [] initSt =
              packPair [true] (packPair [true] (packPair flowMat (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u)))) := by
            dsimp only [step, initSt]; unfold solveCutStep; dsimp only
            simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_false, hnt, hchk_bits]
          have hreach_len : (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u)).length = d := hptab.1
          have hdone_stay : ∀ xs : List Bool,
              rawLoop (step [] initSt) step xs = step [] initSt := by
            intro xs; induction xs with
            | nil => rfl
            | cons _ ys ihy =>
              rw [rawLoop, ihy, hstep1]; dsimp only [step]; unfold solveCutStep; dsimp only; rw [unpackFst_packPair, iteBits_true]
          have hdone_len : (step [] initSt).length ≤ loopCap.length := by
            rw [hstep1]
            simp only [loopCap, matLen, packPair_length, List.length_singleton, hfl.2.1, hreach_len, hd, List.length_replicate]
            omega
          constructor
          · intro pref hpref
            cases pref with
            | nil => exact hinit_len
            | cons _ ps =>
              change (step [] (rawLoop initSt step ps)).length ≤ loopCap.length
              rw [← hcomm initSt ps, hdone_stay ps]
              exact hdone_len
          · refine ⟨flowMat, unpackFst (residualPathsBits d_u w_u capMat flowMat s_u), ?_, by simp [matLen, hfl.2.1, hd], hreach_len, ?_⟩
            · change step [] (rawLoop initSt step tl) = _
              rw [← hcomm initSt tl, hdone_stay tl, hstep1]
            · intro v v_u hv
              rw [hptab.2.2.1 v v_u hv, ← ha_eq]; dsimp only [P]; simp [List.Vector.get_ofFn]
      | some p =>
        rw [hPt] at hcut
        have hvalid := CutSearch.residualPaths_valid c (readMatrix F) s d
        have hpath := (hvalid t p hPt).1
        obtain ⟨hFeas', _⟩ := CutSearch.augment_residual_path hFeas hpath hne
        have hread' : readMatrix (CutSearch.augmentTable F p) = fun u v => readMatrix F u v + CutSearch.pathIncrement p u v := by
          funext u v; exact CutSearch.read_augmentTable F p u v
        have hFeas_tab : CutSearch.FeasibleFlow c s t (readMatrix (CutSearch.augmentTable F p)) :=
          hread'.symm ▸ hFeas'
        have ht_true : nthBit (unpackFst (residualPathsBits d_u w_u capMat flowMat s_u)) t_u = [true] := by
          rw [hptab.2.2.1 t t_u ht, hPt]; rfl
        have harc := tracePathArcs_spec c (readMatrix F) s t p hPt d_u s_u t_u
          (unpackSnd (residualPathsBits d_u w_u capMat flowMat s_u)) hd hs ht hptab.2.2.2
        have haug_bound : ∀ u v : Fin d, (readMatrix F u v).natAbs + 2 < 2 ^ w_u.length := fun u v => by
          have h1 := feasibleFlow_abs_bound hFeas u v
          have h2 : c u v ≤ ∑ x : Fin d, ∑ y : Fin d, c x y := by
            have ha := Finset.single_le_sum (f := fun y : Fin d => c u y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            have hb := Finset.single_le_sum (f := fun x : Fin d => ∑ y : Fin d, c x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            omega
          have h3 : c v u ≤ ∑ x : Fin d, ∑ y : Fin d, c x y := by
            have ha := Finset.single_le_sum (f := fun y : Fin d => c v y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            have hb := Finset.single_le_sum (f := fun x : Fin d => ∑ y : Fin d, c x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega
          omega
        have hfl' : SMatRep (readMatrix (CutSearch.augmentTable F p)) d_u w_u
            (augmentFlowBits d_u w_u flowMat (tracePathArcs d_u s_u t_u (unpackSnd (residualPathsBits d_u w_u capMat flowMat s_u)))) := by
          rw [hread']
          exact augmentFlowBits_rep (readMatrix F) p d_u w_u flowMat _ hd hw hfl harc haug_bound
        have hstep1 : step [] initSt =
            packPair [] (packPair [] (packPair (augmentFlowBits d_u w_u flowMat (tracePathArcs d_u s_u t_u (unpackSnd (residualPathsBits d_u w_u capMat flowMat s_u)))) reach0)) := by
          dsimp only [step, initSt]; unfold solveCutStep; dsimp only
          simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_false, ht_true, iteBits_true]
        obtain ⟨ih_len, flowOut, reachOut, ih_eq, hfo_len, hro_len, hro_spec⟩ :=
          ih (CutSearch.augmentTable F p) _ reach0 hFeas_tab hfl' hreach0 hcut
        constructor
        · intro pref hpref
          cases pref with
          | nil => exact hinit_len
          | cons _ ps =>
            change (step [] (rawLoop initSt step ps)).length ≤ loopCap.length
            rw [← hcomm initSt ps, hstep1]
            exact ih_len ps (by simp at hpref; omega)
        · refine ⟨flowOut, reachOut, ?_, hfo_len, hro_len, hro_spec⟩
          change step [] (rawLoop initSt step tl) = _
          rw [← hcomm initSt tl, hstep1]
          exact ih_eq
  -- Zero flow is feasible and represented by zeroFlow
  have hrm0 : readMatrix (tabulateMatrix (fun _ _ : Fin d => (0 : ℤ))) = fun _ _ => 0 := readMatrix_tabulate _
  have hzero_feas : CutSearch.FeasibleFlow c s t (readMatrix (tabulateMatrix (fun _ _ : Fin d => (0 : ℤ)))) := by
    rw [hrm0]
    refine ⟨fun _ _ => by simp, fun u v => by simp, fun _ _ _ => by simp [CutSearch.divergence]⟩
  have hzero_rep : SMatRep (readMatrix (tabulateMatrix (fun _ _ : Fin d => (0 : ℤ)))) d_u w_u (List.replicate matLen false) := by
    rw [hrm0]
    refine ⟨hd, by simp [matLen, hd], ?_⟩
    intro u v u_u v_u hu hv
    have hall : ∀ b ∈ sMatGet d_u w_u (List.replicate matLen false) u_u v_u, b = false := by
      intro b hb
      unfold sMatGet sliceAt at hb
      exact List.eq_of_mem_replicate (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take hb))))
    have hval0 : ∀ l : List Bool, (∀ b ∈ l, b = false) → signedBitsVal l = 0 := by
      intro l hl
      cases l with
      | nil => rfl
      | cons b bs =>
        have hb : b = false := hl b (List.mem_cons_self ..)
        subst hb
        have hbv : ∀ l' : List Bool, (∀ b ∈ l', b = false) → Binary.value l' = 0 := by
          intro l'; induction l' with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hxs
            have hx : x = false := hxs x (List.mem_cons_self ..)
            subst hx
            simp [Binary.value, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
        have hbv_bs := hbv bs (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp [signedBitsVal, hbv_bs]
    exact hval0 _ hall
  obtain ⟨hlen_all, flowOut, reachOut, hraw_eq, _, _, hreach_spec⟩ :=
    hloop fuel_u (tabulateMatrix fun _ _ => 0) (List.replicate matLen false) (List.replicate d_u.length false)
      hzero_feas hzero_rep (by simp [hd]) ha_fuel
  have hfix : fixedLoop loopCap (packPair [] (packPair [] (packPair (List.replicate matLen false) (List.replicate d_u.length false))))
      step fuel_u = rawLoop (packPair [] (packPair [] (packPair (List.replicate matLen false) (List.replicate d_u.length false)))) step fuel_u :=
    fixedLoop_eq_rawLoop_of_len loopCap _ step fuel_u (fun pref hp => hlen_all pref hp)
  refine ⟨a, ha, ?_, ?_⟩
  · unfold solveCutBits
    dsimp only
    change unpackFst (packPair (boolAnd (unpackFst (fixedLoop loopCap _ step fuel_u)) (unpackFst (unpackSnd (fixedLoop loopCap _ step fuel_u)))) _) = [true]
    rw [hfix, hraw_eq, unpackFst_packPair, unpackFst_packPair, unpackSnd_packPair, unpackFst_packPair]
    rfl
  · intro v v_u hv
    unfold solveCutBits
    dsimp only
    change nthBit (unpackSnd (packPair _ (unpackSnd (unpackSnd (unpackSnd (fixedLoop loopCap _ step fuel_u)))))) v_u = _
    rw [hfix, hraw_eq, unpackSnd_packPair, unpackSnd_packPair, unpackSnd_packPair, unpackSnd_packPair]
    exact hreach_spec v v_u hv

/-! ## 4. Quotient capacity matrix & `findTightCutBits` alignment -/

/-- Canonical index equivalence `CutSearch.Vertex k p ≃ Fin (k + 2 * p)`. -/
def pvEquiv (k p : ℕ) : CutSearch.Vertex k p ≃ Fin (k + (p + p)) :=
  (Equiv.sumCongr (Equiv.refl (Fin k))
    ((Equiv.prodCongr (Equiv.refl (Fin p)) finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (by ring))))).trans finSumFinEquiv

theorem pvEquiv_inl {k p : ℕ} (t : Fin k) :
    (pvEquiv k p (.inl t)).val = t.val := by
  simp [pvEquiv, finSumFinEquiv]

theorem pvEquiv_inr {k p : ℕ} (j : Fin p) (b : Bool) :
    (pvEquiv k p (.inr (j, b))).val = k + (2 * j.val + if b then 1 else 0) := by
  cases b <;> simp [pvEquiv, finSumFinEquiv, finTwoEquiv, finProdFinEquiv] <;> ring

theorem pairedVertexToOrig_spec {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (k_u n_u p_u pairF pairT : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (u : CutSearch.Vertex k p) (u_u : List Bool)
    (hu : u_u.length = (pvEquiv k p u).val) :
    (pairedVertexToOrig k_u n_u pairF pairT u_u).length =
      (finSumFinEquiv (CutSearch.pairedVertexEquiv pair u)).val := by
  unfold pairedVertexToOrig; dsimp only
  cases u with
  | inl t =>
    rw [pvEquiv_inl] at hu
    rw [unaryLt_eq, hu, hk, if_pos t.isLt, iteBits_true]
    simp [CutSearch.pairedVertexEquiv, finSumFinEquiv, hu]
  | inr jb =>
    rcases jb with ⟨j, b⟩
    rw [pvEquiv_inr] at hu
    have hge : ¬(u_u.length < k_u.length) := by omega
    rw [unaryLt_eq, if_neg hge, iteBits_false]
    have hoff : (u_u.drop k_u.length).length = 2 * j.val + if b then 1 else 0 := by
      rw [List.length_drop, hu, hk]; omega
    have hj_len : (unaryDiv (u_u.drop k_u.length) [true, true]).length = j.val := by
      rw [unaryDiv_length, hoff, List.length_cons, List.length_singleton]
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
    have hisT : unaryLt (unaryDiv (u_u.drop k_u.length) [true, true] ++ unaryDiv (u_u.drop k_u.length) [true, true])
        (u_u.drop k_u.length) = if b then [true] else [] := by
      rw [unaryLt_eq, List.length_append, hj_len, hoff]
      cases b <;> simp <;> omega
    rw [hisT]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, iteBits_false, List.length_append]
      rw [(hpair.2.2 j _ hj_len).1, hk]
      simp [CutSearch.pairedVertexEquiv, finSumFinEquiv]
    | true =>
      simp only [ite_true, iteBits_true, List.length_append]
      rw [(hpair.2.2 j _ hj_len).2, hk]
      simp [CutSearch.pairedVertexEquiv, finSumFinEquiv]

theorem quotientLabelIdx_spec {k p : ℕ} (q : CutSearch.Query p)
    (k_u qCross qOrient qInside : List Bool)
    (hk : k_u.length = k)
    (hcr : qCross.length = q.crossing.val)
    (hori : qOrient = if q.orientation then [true] else [])
    (hins : qInside.length = q.inside.val)
    (u : CutSearch.Vertex k p) (u_u : List Bool)
    (hu : u_u.length = (pvEquiv k p u).val) :
    (quotientLabelIdx k_u qCross qOrient qInside u_u).length =
      (CutSearch.nodeEquiv p (CutSearch.label q u)).val := by
  unfold quotientLabelIdx; dsimp only
  cases u with
  | inl t =>
    rw [pvEquiv_inl] at hu
    rw [unaryLt_eq, hu, hk, if_pos t.isLt, iteBits_true]
    simp [CutSearch.label, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.sink]
  | inr jb =>
    rcases jb with ⟨j, b⟩
    rw [pvEquiv_inr] at hu
    have hge : ¬(u_u.length < k_u.length) := by omega
    rw [unaryLt_eq, if_neg hge, iteBits_false]
    have hoff : (u_u.drop k_u.length).length = 2 * j.val + if b then 1 else 0 := by
      rw [List.length_drop, hu, hk]; omega
    have hj_len : (unaryDiv (u_u.drop k_u.length) [true, true]).length = j.val := by
      rw [unaryDiv_length, hoff, List.length_cons, List.length_singleton]
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
    have hisT : unaryLt (unaryDiv (u_u.drop k_u.length) [true, true] ++ unaryDiv (u_u.drop k_u.length) [true, true])
        (u_u.drop k_u.length) = if b then [true] else [] := by
      rw [unaryLt_eq, List.length_append, hj_len, hoff]
      cases b <;> simp <;> omega
    rw [hisT, unaryEq_eq, hj_len, hcr]
    by_cases hjc : j = q.crossing
    · rw [if_pos (congrArg Fin.val hjc), iteBits_true, hori]
      simp only [CutSearch.label, hjc, ite_true]
      cases b <;> cases q.orientation <;>
        simp [boolOr, boolAnd, boolNot, iteBits, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.source, CutSearch.sink] <;> rfl
    · have hne : j.val ≠ q.crossing.val := fun h => hjc (Fin.ext h)
      rw [if_neg hne, iteBits_false, unaryEq_eq, hj_len, hins]
      by_cases hji : j = q.inside
      · rw [if_pos (congrArg Fin.val hji), iteBits_true]
        subst hji
        simp [CutSearch.label, hjc, CutSearch.nodeEquiv, CutSearch.nodeIndex, CutSearch.source]
      · have hnei : j.val ≠ q.inside.val := fun h => hji (Fin.ext h)
        rw [if_neg hnei, iteBits_false]
        simp [CutSearch.label, hjc, hji, CutSearch.nodeEquiv, CutSearch.nodeIndex, hj_len]

theorem buildQuotientCapMatBits_rep {k n p : ℕ} (pair : Fin p × Bool ≃ Fin n)
    (f : EdgeLabel k n → ℕ) (q : CutSearch.Query p)
    (k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n)
    (hpair : PairingRep (⟨p, pair⟩ : InternalPairing n) n_u p_u pairF pairT)
    (hexp : ExpMatRep f (k_u ++ n_u) s1_u expMat)
    (hcr : qCross.length = q.crossing.val)
    (hori : qOrient = if q.orientation then [true] else [])
    (hins : qInside.length = q.inside.val)
    (hbound : ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p,
      CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v < 2 ^ w_u.length) :
    let e := CutSearch.nodeEquiv p
    let C := CutSearch.quotientCapacity q (CutSearch.pairedCapacity pair (exponentEdgeWeights f))
    SMatRep (fun x y => (C (e.symm x) (e.symm y) : ℤ)) (true :: true :: p_u) w_u
      (buildQuotientCapMatBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside) := by
  intro e C
  have hp : p_u.length = p := hpair.2.1
  have hd : (true :: true :: p_u).length = p + 2 := by simp [hp]
  have hpv : (k_u ++ p_u ++ p_u).length = k + (p + p) := by simp [hk, hp]
  have hzero_val : signedBitsVal (padSignedZero w_u) = 0 := by
    unfold padSignedZero; rw [padSigned_val w_u [] (by simp)]; rfl
  -- Pointwise value of quotientCapEntryBits
  have hentry_val : ∀ (x y : Fin (p + 2)) (x_u y_u : List Bool),
      x_u.length = x.val → y_u.length = y.val →
      signedBitsVal (quotientCapEntryBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside x_u y_u) =
        (C (e.symm x) (e.symm y) : ℤ) := by
    intro x y x_u y_u hx hy
    have hinner : ∀ (u : CutSearch.Vertex k p) (u_u : List Bool), u_u.length = (pvEquiv k p u).val →
        signedBitsVal (signedSumLoop w_u (fun wv_u =>
          iteBits (unaryEq (quotientLabelIdx k_u qCross qOrient qInside wv_u) y_u)
            (let ew := expWeightUnary (k_u ++ n_u) s1_u expMat (pairedVertexToOrig k_u n_u pairF pairT u_u)
                (pairedVertexToOrig k_u n_u pairF pairT wv_u)
             let jU := unaryDiv (u_u.drop k_u.length) [true, true]
             let jW := unaryDiv (wv_u.drop k_u.length) [true, true]
             let isMatch := boolAnd (boolNot (unaryLt u_u k_u))
               (boolAnd (boolNot (unaryLt wv_u k_u))
                 (boolAnd (unaryEq jU jW) (boolNot (unaryEq u_u wv_u))))
             padSignedOfUnary w_u (iteBits isMatch (true :: ew) ew))
            (padSignedZero w_u)) (k_u ++ p_u ++ p_u)) =
        ∑ v : CutSearch.Vertex k p,
          if CutSearch.label q v = e.symm y then (CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v : ℤ) else 0 := by
      intro u u_u hu
      let g : ℕ → ℤ := fun vi =>
        if hvi : vi < k + (p + p) then
          let v := (pvEquiv k p).symm ⟨vi, hvi⟩
          if CutSearch.label q v = e.symm y then (CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v : ℤ) else 0
        else 0
      have hfg : ∀ wv_u, wv_u.length < (k_u ++ p_u ++ p_u).length →
          signedBitsVal (iteBits (unaryEq (quotientLabelIdx k_u qCross qOrient qInside wv_u) y_u)
            (let ew := expWeightUnary (k_u ++ n_u) s1_u expMat (pairedVertexToOrig k_u n_u pairF pairT u_u)
                (pairedVertexToOrig k_u n_u pairF pairT wv_u)
             let jU := unaryDiv (u_u.drop k_u.length) [true, true]
             let jW := unaryDiv (wv_u.drop k_u.length) [true, true]
             let isMatch := boolAnd (boolNot (unaryLt u_u k_u))
               (boolAnd (boolNot (unaryLt wv_u k_u))
                 (boolAnd (unaryEq jU jW) (boolNot (unaryEq u_u wv_u))))
             padSignedOfUnary w_u (iteBits isMatch (true :: ew) ew))
            (padSignedZero w_u)) = g wv_u.length := by
        intro wv_u hwv
        have hlt : wv_u.length < k + (p + p) := by omega
        let v := (pvEquiv k p).symm ⟨wv_u.length, hlt⟩
        have hv_eq : wv_u.length = (pvEquiv k p v).val := by simp [v]
        have hlw := quotientLabelIdx_spec q k_u qCross qOrient qInside hk hcr hori hins v wv_u hv_eq
        dsimp only [g]; rw [dif_pos hlt]
        have hlbl_iff : (e (CutSearch.label q v)).val = y.val ↔ CutSearch.label q v = e.symm y := by
          constructor
          · intro h; exact e.injective (by rw [e.apply_symm_apply]; exact Fin.ext h)
          · intro h; rw [h, e.apply_symm_apply]
        rw [unaryEq_eq, hlw, hy]
        by_cases hly : CutSearch.label q v = e.symm y
        · rw [if_pos (hlbl_iff.mpr hly), if_pos hly, iteBits_true]
          -- Show ew.length = exponentEdgeWeights f (pairedVertexEquiv pair u) (pairedVertexEquiv pair v)
          have hou := pairedVertexToOrig_spec pair k_u n_u p_u pairF pairT hk hn hpair u u_u hu
          have hov := pairedVertexToOrig_spec pair k_u n_u p_u pairF pairT hk hn hpair v wv_u hv_eq
          have hew_len : (expWeightUnary (k_u ++ n_u) s1_u expMat
              (pairedVertexToOrig k_u n_u pairF pairT u_u)
              (pairedVertexToOrig k_u n_u pairF pairT wv_u)).length =
              exponentEdgeWeights f (CutSearch.pairedVertexEquiv pair u) (CutSearch.pairedVertexEquiv pair v) := by
            unfold expWeightUnary exponentEdgeWeights
            have hidx_len : (List.replicate ((unaryMin (pairedVertexToOrig k_u n_u pairF pairT u_u) (pairedVertexToOrig k_u n_u pairF pairT wv_u)).length * (k_u ++ n_u).length) true ++
                unaryMax (pairedVertexToOrig k_u n_u pairF pairT u_u) (pairedVertexToOrig k_u n_u pairF pairT wv_u)).length =
                (edgeLabelIndex k n s(CutSearch.pairedVertexEquiv pair u, CutSearch.pairedVertexEquiv pair v)).val := by
              rw [List.length_append, List.length_replicate, unaryMin_length, unaryMax_length, hou, hov, hexp.1]
              unfold edgeLabelIndex unorderedIndex
              simp only [Function.Embedding.coeFn_mk, finProdFinEquiv, Equiv.coe_fn_mk]
              set a : Fin (k + n) := finSumFinEquiv (CutSearch.pairedVertexEquiv pair u)
              set b : Fin (k + n) := finSumFinEquiv (CutSearch.pairedVertexEquiv pair v)
              change min a.val b.val * (k + n) + max a.val b.val = (max a b).val + (k + n) * (min a b).val
              by_cases h : a.val ≤ b.val
              · have h' : a ≤ b := h
                rw [max_eq_right h', min_eq_left h', Nat.min_eq_left h, Nat.max_eq_right h]; ring
              · have hle : b.val ≤ a.val := by omega
                have h' : b ≤ a := hle
                rw [max_eq_left h', min_eq_right h', Nat.min_eq_right hle, Nat.max_eq_left hle]; ring
            exact hexp.2 s(CutSearch.pairedVertexEquiv pair u, CutSearch.pairedVertexEquiv pair v) _ hidx_len
          -- Show isMatch matches matchingArc u v
          have hcap_len : (iteBits (boolAnd (boolNot (unaryLt u_u k_u))
                (boolAnd (boolNot (unaryLt wv_u k_u))
                  (boolAnd (unaryEq (unaryDiv (u_u.drop k_u.length) [true, true]) (unaryDiv (wv_u.drop k_u.length) [true, true]))
                    (boolNot (unaryEq u_u wv_u)))))
              (true :: expWeightUnary (k_u ++ n_u) s1_u expMat (pairedVertexToOrig k_u n_u pairF pairT u_u) (pairedVertexToOrig k_u n_u pairF pairT wv_u))
              (expWeightUnary (k_u ++ n_u) s1_u expMat (pairedVertexToOrig k_u n_u pairF pairT u_u) (pairedVertexToOrig k_u n_u pairF pairT wv_u))).length =
              CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v := by
            unfold CutSearch.pairedCapacity
            cases u with
            | inl t1 =>
              rw [pvEquiv_inl] at hu
              rw [unaryLt_eq, hu, hk, if_pos t1.isLt]
              simp only [boolNot, boolAnd, iteBits_false, hew_len]
              rfl
            | inr jb1 =>
              rcases jb1 with ⟨j1, b1⟩
              rw [pvEquiv_inr] at hu
              have hge1 : ¬(u_u.length < k_u.length) := by omega
              rw [unaryLt_eq, if_neg hge1]
              cases hv_def : v with
              | inl t2 =>
                rw [hv_def, pvEquiv_inl] at hv_eq; rw [hv_def] at hew_len
                rw [unaryLt_eq, hv_eq, hk, if_pos t2.isLt]
                simp only [boolNot, boolAnd, iteBits_false, hew_len]
                change _ = _ + (if (Sum.inl t2 : CutSearch.Vertex k p) = Sum.inr (j1, !b1) then 1 else 0)
                simp only [reduceCtorEq, ite_false, add_zero]
              | inr jb2 =>
                rcases jb2 with ⟨j2, b2⟩
                rw [hv_def, pvEquiv_inr] at hv_eq; rw [hv_def] at hew_len
                have hge2 : ¬(wv_u.length < k_u.length) := by omega
                rw [unaryLt_eq, if_neg hge2]
                have hj1 : (unaryDiv (u_u.drop k_u.length) [true, true]).length = j1.val := by
                  rw [unaryDiv_length, List.length_drop, hu, hk]; cases b1 <;> simp <;> omega
                have hj2 : (unaryDiv (wv_u.drop k_u.length) [true, true]).length = j2.val := by
                  rw [unaryDiv_length, List.length_drop, hv_eq, hk]; cases b2 <;> simp <;> omega
                rw [unaryEq_eq, unaryEq_eq, hj1, hj2]
                by_cases hj : j1 = j2
                · subst hj
                  rw [if_pos rfl]
                  change _ = _ + (if (Sum.inr (j1, b2) : CutSearch.Vertex k p) = Sum.inr (j1, !b1) then 1 else 0)
                  have hne01 : k + 2 * j1.val ≠ k + (2 * j1.val + 1) := by omega
                  have hne10 : k + (2 * j1.val + 1) ≠ k + 2 * j1.val := by omega
                  cases b1 <;> cases b2 <;>
                    simp only [hu, hv_eq, Bool.false_eq_true, Bool.not_false, Bool.not_true, Sum.inr.injEq,
                      Prod.mk.injEq, true_and, reduceCtorEq, ite_true, ite_false, hne01, hne10,
                      boolNot, boolAnd, iteBits_true, iteBits_false, List.length_cons, hew_len, add_zero]
                · have hne : j1.val ≠ j2.val := fun h => hj (Fin.ext h)
                  rw [if_neg hne]
                  simp only [boolNot, boolAnd, iteBits_false, hew_len]
                  change _ = _ + (if (Sum.inr (j2, b2) : CutSearch.Vertex k p) = Sum.inr (j1, !b1) then 1 else 0)
                  have hne_v : (Sum.inr (j2, b2) : CutSearch.Vertex k p) ≠ Sum.inr (j1, !b1) := by
                    intro h; exact hj (by cases h; rfl)
                  rw [if_neg hne_v, add_zero]
          have hle_pow : CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v < 2 ^ w_u.length := by
            have h1 := Finset.single_le_sum (f := fun v' : CutSearch.Vertex k p => CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v') (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            have h2 := Finset.single_le_sum (f := fun u' : CutSearch.Vertex k p => ∑ v' : CutSearch.Vertex k p, CutSearch.pairedCapacity pair (exponentEdgeWeights f) u' v') (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            omega
          rw [padSignedOfUnary_val _ _ (by rw [hcap_len]; exact hle_pow), hcap_len]
        · rw [if_neg (mt hlbl_iff.mp hly), if_neg hly, iteBits_false, hzero_val]
      have hsum_fin : ∑ vi ∈ Finset.range (k_u ++ p_u ++ p_u).length, g vi =
          ∑ v : CutSearch.Vertex k p, if CutSearch.label q v = e.symm y then (CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v : ℤ) else 0 := by
        rw [hpv, ← Fin.sum_univ_eq_sum_range g (k + (p + p))]
        exact (Fintype.sum_equiv (pvEquiv k p).symm _ _ fun vi => by simp [g, vi.isLt]).trans rfl
      have hsum_abs : ∑ vi ∈ Finset.range (k_u ++ p_u ++ p_u).length, (g vi).natAbs < 2 ^ w_u.length := by
        have hle : ∑ vi ∈ Finset.range (k_u ++ p_u ++ p_u).length, (g vi).natAbs ≤
            ∑ v : CutSearch.Vertex k p, CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v := by
          rw [hpv, ← Fin.sum_univ_eq_sum_range (fun vi => (g vi).natAbs) (k + (p + p))]
          rw [Fintype.sum_equiv (pvEquiv k p).symm (fun vi : Fin (k + (p + p)) => (g vi.val).natAbs)
            (fun v : CutSearch.Vertex k p => if CutSearch.label q v = e.symm y then CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v else 0)
            (fun vi => by simp only [g, dif_pos vi.isLt]; split_ifs <;> simp)]
          apply Finset.sum_le_sum; intro v _; split_ifs <;> omega
        have h2 := Finset.single_le_sum (f := fun u' : CutSearch.Vertex k p => ∑ v' : CutSearch.Vertex k p, CutSearch.pairedCapacity pair (exponentEdgeWeights f) u' v') (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      rw [signedSumLoop_val w_u _ g (k_u ++ p_u ++ p_u) hfg hsum_abs, hsum_fin]
    let G : ℕ → ℤ := fun ui =>
      if hui : ui < k + (p + p) then
        let u := (pvEquiv k p).symm ⟨ui, hui⟩
        if CutSearch.label q u = e.symm x then
          ∑ v : CutSearch.Vertex k p, if CutSearch.label q v = e.symm y then (CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v : ℤ) else 0
        else 0
      else 0
    have hG : ∀ u_u, u_u.length < (k_u ++ p_u ++ p_u).length →
        signedBitsVal (iteBits (unaryEq (quotientLabelIdx k_u qCross qOrient qInside u_u) x_u)
          (signedSumLoop w_u (fun wv_u =>
            iteBits (unaryEq (quotientLabelIdx k_u qCross qOrient qInside wv_u) y_u)
              (let ew := expWeightUnary (k_u ++ n_u) s1_u expMat (pairedVertexToOrig k_u n_u pairF pairT u_u)
                  (pairedVertexToOrig k_u n_u pairF pairT wv_u)
               let jU := unaryDiv (u_u.drop k_u.length) [true, true]
               let jW := unaryDiv (wv_u.drop k_u.length) [true, true]
               let isMatch := boolAnd (boolNot (unaryLt u_u k_u))
                 (boolAnd (boolNot (unaryLt wv_u k_u))
                   (boolAnd (unaryEq jU jW) (boolNot (unaryEq u_u wv_u))))
               padSignedOfUnary w_u (iteBits isMatch (true :: ew) ew))
              (padSignedZero w_u)) (k_u ++ p_u ++ p_u))
          (padSignedZero w_u)) = G u_u.length := by
      intro u_u hu
      have hlt : u_u.length < k + (p + p) := by omega
      let u := (pvEquiv k p).symm ⟨u_u.length, hlt⟩
      have hu_eq : u_u.length = (pvEquiv k p u).val := by simp [u]
      have hlu := quotientLabelIdx_spec q k_u qCross qOrient qInside hk hcr hori hins u u_u hu_eq
      dsimp only [G]; rw [dif_pos hlt]
      have hlbl_iff : (e (CutSearch.label q u)).val = x.val ↔ CutSearch.label q u = e.symm x := by
        constructor
        · intro h; exact e.injective (by rw [e.apply_symm_apply]; exact Fin.ext h)
        · intro h; rw [h, e.apply_symm_apply]
      rw [unaryEq_eq, hlu, hx]
      by_cases hlx : CutSearch.label q u = e.symm x
      · rw [if_pos (hlbl_iff.mpr hlx), if_pos hlx, iteBits_true]
        exact hinner u u_u hu_eq
      · rw [if_neg (mt hlbl_iff.mp hlx), if_neg hlx, iteBits_false, hzero_val]
    have hG_abs : ∑ ui ∈ Finset.range (k_u ++ p_u ++ p_u).length, (G ui).natAbs < 2 ^ w_u.length := by
      have hle : ∑ ui ∈ Finset.range (k_u ++ p_u ++ p_u).length, (G ui).natAbs ≤
          ∑ u : CutSearch.Vertex k p, ∑ v : CutSearch.Vertex k p, CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v := by
        rw [hpv, ← Fin.sum_univ_eq_sum_range (fun ui => (G ui).natAbs) (k + (p + p))]
        rw [Fintype.sum_equiv (pvEquiv k p).symm (fun ui : Fin (k + (p + p)) => (G ui.val).natAbs)
          (fun u : CutSearch.Vertex k p =>
            if CutSearch.label q u = e.symm x then
              ∑ v : CutSearch.Vertex k p, if CutSearch.label q v = e.symm y then CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v else 0
            else 0)
          (fun ui => by
            simp only [G, dif_pos ui.isLt]
            split_ifs
            · have hnn : (∑ v : CutSearch.Vertex k p, if CutSearch.label q v = e.symm y then (CutSearch.pairedCapacity pair (exponentEdgeWeights f) ((pvEquiv k p).symm ui) v : ℤ) else 0) =
                  ((∑ v : CutSearch.Vertex k p, if CutSearch.label q v = e.symm y then CutSearch.pairedCapacity pair (exponentEdgeWeights f) ((pvEquiv k p).symm ui) v else 0 : ℕ) : ℤ) := by
                push_cast; apply Finset.sum_congr rfl; intro v _; split_ifs <;> rfl
              rw [hnn, Int.natAbs_natCast]
            · simp)]
        apply Finset.sum_le_sum; intro u _
        split_ifs
        · apply Finset.sum_le_sum; intro v _; split_ifs <;> omega
        · exact Nat.zero_le _
      omega
    unfold quotientCapEntryBits
    rw [signedSumLoop_val w_u _ G (k_u ++ p_u ++ p_u) hG hG_abs, hpv, ← Fin.sum_univ_eq_sum_range G (k + (p + p))]
    rw [Fintype.sum_equiv (pvEquiv k p).symm _ (fun u : CutSearch.Vertex k p =>
      ∑ v : CutSearch.Vertex k p, if CutSearch.label q u = e.symm x ∧ CutSearch.label q v = e.symm y then
        (CutSearch.pairedCapacity pair (exponentEdgeWeights f) u v : ℤ) else 0)
      (fun ui => by
        simp only [G, dif_pos ui.isLt]
        split_ifs with h1
        · apply Finset.sum_congr rfl; intro v _; simp [h1]
        · simp [h1])]
    dsimp only [C]; unfold CutSearch.quotientCapacity
    push_cast; rfl
  -- Package the result as `SMatRep` using `sMatGet_concatRows_eq`.
  let cell := quotientCapEntryBits k_u n_u p_u s1_u w_u pairF pairT expMat qCross qOrient qInside
  have hcell_len : ∀ x_u y_u, x_u.length < p + 2 → y_u.length < p + 2 → (cell x_u y_u).length = w_u.length + 1 := by
    intro x_u y_u _ _
    dsimp only [cell]; unfold quotientCapEntryBits; dsimp only
    cases (k_u ++ p_u ++ p_u) with
    | nil => exact padSigned_length w_u []
    | cons _ _ => exact padSignedAdd_length w_u _ _
  have hcell_congr : ∀ x1 x2 y1 y2, x1.length = x2.length → y1.length = y2.length →
      x1.length < p + 2 → y1.length < p + 2 → cell x1 y1 = cell x2 y2 := by
    intro x1 x2 y1 y2 hx hy _ _
    dsimp only [cell]; unfold quotientCapEntryBits; dsimp only
    apply congrArg (fun f => signedSumLoop w_u f _)
    funext u_u
    simp only [unaryEq_eq, hx, hy]
  refine ⟨hd, ?_, ?_⟩
  · unfold buildQuotientCapMatBits
    rw [concatRows_length_of_lt _ (true :: true :: p_u) (fun x hx => by
      rw [concatRows_length_of_lt _ (true :: true :: p_u) (fun y hy => hcell_len x y (by omega) (by omega)), hd]),
      hd, mul_assoc]
  · intro x y x_u y_u hx hy
    unfold buildQuotientCapMatBits
    rw [sMatGet_concatRows_eq w_u (true :: true :: p_u) hd cell hcell_len hcell_congr x y x_u y_u hx hy]
    exact hentry_val x y x_u y_u hx hy

end TightCutSearchEncoding
end MMN.RandomizedQuartic
