/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitStackToFinTM2
import Mathlib.Tactic.DeriveFintype

/-! # Time and peak total stack space

Space counts the symbols on all stacks of every configuration along a
terminating execution. Iterating a polynomial-time step with bounded state
length gives a space bound independent of the number of iterations.
-/

namespace MMN.RandomizedQuartic
namespace BitStackTM

open BitPolyAlgebra

/-! ## 1. Exact Stack-Space Accounting on `Turing.FinTM2` and `BitStackMachine` -/

/-- Exact total bit/symbol count across all stacks of a Mathlib `FinTM2` configuration. -/
def tm2CfgSpace (tm : Turing.FinTM2) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) : ℕ :=
  letI := tm.kFin
  ∑ k : tm.K, (c.stk k).length

/-- Exact simultaneous bit-time and peak total stack-space witness on Mathlib's `Turing.FinTM2`. -/
structure TM2OutputsInTimeSpace (tm : Turing.FinTM2)
    (l : List (tm.Γ tm.k₀)) (o : Option (List (tm.Γ tm.k₁))) (T S : ℕ) where
  toTime : Turing.TM2OutputsInTime tm l o T
  space_le : ∀ s ≤ toTime.steps, ∀ c,
    (flip bind tm.step)^[s] (some (Turing.initList tm l)) = some c →
    tm2CfgSpace tm c ≤ S

/-- Exact total bit count across all stacks of a `BitStackMachine` configuration. -/
def cfgSpace (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ) : ℕ :=
  ∑ k : M.K, (c.stk k).length

theorem runN_cfgSpace_le (M : BitStackMachine) (t : ℕ) (c : Cfg M.K M.Λ M.σ) :
    cfgSpace M (runN M.prog t c) ≤ cfgSpace M c + Fintype.card M.K * (maxPushes M * t) := by
  unfold cfgSpace
  calc ∑ k : M.K, ((runN M.prog t c).stk k).length
      ≤ ∑ k : M.K, ((c.stk k).length + maxPushes M * t) :=
        Finset.sum_le_sum fun k _ => runN_stk_length_le M t c k
    _ = (∑ k : M.K, (c.stk k).length) + ∑ _k : M.K, (maxPushes M * t) :=
        Finset.sum_add_distrib
    _ = (∑ k : M.K, (c.stk k).length) + Fintype.card M.K * (maxPushes M * t) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem stepAux_toTM2Stmt_space {K Λ σ : Type} [DecidableEq K]
    (initVar : σ) (q : Stmt K Λ σ) (v : σ) (S : K → List Bool) :
    Turing.TM2.stepAux (toTM2Stmt initVar q) v S =
      toTM2Cfg initVar (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih => exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f v
    · simp only [toTM2Stmt, Turing.TM2.stepAux, stepAux, hf, Bool.cond_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih₂ v S
    · simp only [toTM2Stmt, Turing.TM2.stepAux, stepAux, hf, Bool.cond_true, ↓reduceIte]
      exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private theorem evals_prefix_of_haltsExact (M : BitStackMachine) {t : ℕ}
    {c c_end : Cfg M.K M.Λ M.σ} (hhalt : HaltsExact M.prog t c c_end) :
    ∀ s ≤ t,
      (flip bind (toFinTM2 M).step)^[s] (some (toTM2Cfg M.initVar c)) =
        some (toTM2Cfg M.initVar (runN M.prog s c)) := by
  intro s hs
  induction s generalizing t c with
  | zero => rfl
  | succ s ih =>
    rcases hhalt with ⟨hrun, hnone, hlt⟩
    have hne0 : c.l ≠ none := hlt 0 (by omega)
    cases c with
    | mk l v S =>
      cases l with
      | none => exact absurd rfl hne0
      | some lab =>
        cases t with
        | zero => omega
        | succ t =>
          rw [Function.iterate_succ_apply]
          have hstep : (flip bind (toFinTM2 M).step) (some (toTM2Cfg M.initVar ⟨some lab, v, S⟩)) =
              some (toTM2Cfg M.initVar (stepAux (M.prog lab) v S)) := by
            change Turing.TM2.step (toFinTM2 M).m ⟨some lab, v, S⟩ = _
            simp only [Turing.TM2.step, toFinTM2]
            rw [stepAux_toTM2Stmt_space]
          rw [hstep, runN_step_some]
          apply ih (t := t)
          · refine ⟨hrun, hnone, fun r hr => ?_⟩
            exact hlt (r + 1) (Nat.succ_lt_succ hr)
          · omega

private theorem toTM2Cfg_initCfg_space (M : BitStackMachine) (x : List Bool) :
    toTM2Cfg M.initVar (initCfg M x) = Turing.initList (toFinTM2 M) x := by
  unfold toTM2Cfg initCfg Turing.initList toFinTM2
  simp only
  congr 1
  funext k
  by_cases hk : k = M.k₀
  · subst hk; simp
  · simp [Function.update_of_ne hk, hk]

private theorem toTM2Cfg_halt_space (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ)
    (hnone : c.l = none) (hclean : ∀ k, k ≠ M.k₁ → c.stk k = []) :
    toTM2Cfg M.initVar c = Turing.haltList (toFinTM2 M) (c.stk M.k₁) := by
  unfold toTM2Cfg Turing.haltList toFinTM2
  cases c with
  | mk l v S =>
    cases hnone
    simp only
    congr 1
    funext k
    by_cases hk : k = M.k₁
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]; exact hclean k hk

theorem toFinTM2_outputsInTimeSpace (M : BitStackMachine) (x y : List Bool) (t T S : ℕ)
    (ht : t ≤ T)
    (hnone : (runN M.prog t (initCfg M x)).l = none)
    (hout : (runN M.prog t (initCfg M x)).stk M.k₁ = y)
    (hclean : ∀ k, k ≠ M.k₁ → (runN M.prog t (initCfg M x)).stk k = [])
    (hspace : ∀ s ≤ t, cfgSpace M (runN M.prog s (initCfg M x)) ≤ S) :
    Nonempty (TM2OutputsInTimeSpace (toFinTM2 M) x (some y) T S) := by
  obtain ⟨t', ht'le, hexact⟩ := exists_haltsExact M.prog hnone
  have hpref := evals_prefix_of_haltsExact M hexact
  have heval_end := hpref t' le_rfl
  rw [toTM2Cfg_initCfg_space, hexact.1, toTM2Cfg_halt_space M _ hnone hclean, hout] at heval_end
  refine ⟨{
    toTime := {
      steps := t'
      evals_in_steps := heval_end
      steps_le_m := ht'le.trans ht
    }
    space_le := fun s hs c hc => by
      have hp := hpref s hs
      rw [toTM2Cfg_initCfg_space] at hp
      rw [hp] at hc
      injection hc with hc'
      subst hc'
      change cfgSpace M (runN M.prog s (initCfg M x)) ≤ S
      exact hspace s (hs.trans ht'le)
  }⟩

/-! ## 2. Polynomial-Space Do-While Iterator (`doWhileMachine`) -/

/-- Functional semantics of the do-while loop:
applies `f` at least once; while the result starts with `true`, strips the tag bit
and repeats `f` on the tail; when the result does not start with `true`, returns its tail. -/
def iterDoWhile (f : List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, x => (f x).tail
  | n + 1, x =>
    match f x with
    | true :: rest => iterDoWhile f n rest
    | y => y.tail

/-- Intermediate states visited by `iterDoWhile`. -/
def doWhileState (f : List Bool → List Bool) : ℕ → List Bool → List Bool
  | 0, x => x
  | n + 1, x => (f (doWhileState f n x)).tail

private inductive DWK (Ks : Type) : Type
  | sub (k : Ks)
  | k0 | k1 | tmp
  deriving DecidableEq, Fintype


private inductive DWL (Λs : Type) : Type
  | mvIn1 | mvIn2 | enterSub | sub (l : Λs)
  | popTag | mvBack1 | mvBack2 | mvOut1 | mvOut2 | done
  deriving DecidableEq, Fintype


private inductive DWS (σs : Type) : Type
  | sub (s : σs)
  | ctrl (o : Option Bool)
  deriving Fintype


private def dwSetOpt {σs : Type} (_ : DWS σs) (o : Option Bool) : DWS σs := .ctrl o
private def dwIsSome {σs : Type} : DWS σs → Bool
  | .ctrl (some _) => true
  | _ => false
private def dwGetBit {σs : Type} : DWS σs → Bool
  | .ctrl (some b) => b
  | _ => false
private def dwIsTrue {σs : Type} : DWS σs → Bool
  | .ctrl (some true) => true
  | _ => false

/-- Build a fixed finite-alphabet `BitStackMachine` executing `iterDoWhile` around
any clean polynomial-time step machine `Ms`. All auxiliary stacks are empty at the start
of every iteration, guaranteeing peak stack space independent of the iteration count. -/
def doWhileMachine (Ms : BitStackMachine) : BitStackMachine where
  K := DWK Ms.K
  k₀ := .k0
  k₁ := .k1
  k_ne := fun h => by cases h
  Λ := DWL Ms.Λ
  main := .mvIn1
  σ := DWS Ms.σ
  initVar := .ctrl none
  prog := fun l =>
    match l with
    | .mvIn1 => revMoveStmt .k0 .tmp .mvIn1 .mvIn2 dwSetOpt dwIsSome dwGetBit
    | .mvIn2 => revMoveStmt .tmp (.sub Ms.k₀) .mvIn2 .enterSub dwSetOpt dwIsSome dwGetBit
    | .enterSub => .load (fun _ => .sub Ms.initVar) (.goto fun _ => .sub Ms.main)
    | .sub ls => liftStmt DWK.sub DWL.sub DWS.sub
        (fun s => match s with | .sub v => v | .ctrl _ => Ms.initVar) .popTag (Ms.prog ls)
    | .popTag => .pop (.sub Ms.k₁) dwSetOpt
        (.branch dwIsTrue (.goto fun _ => .mvBack1) (.goto fun _ => .mvOut1))
    | .mvBack1 => revMoveStmt (.sub Ms.k₁) .tmp .mvBack1 .mvBack2 dwSetOpt dwIsSome dwGetBit
    | .mvBack2 => revMoveStmt .tmp (.sub Ms.k₀) .mvBack2 .enterSub dwSetOpt dwIsSome dwGetBit
    | .mvOut1 => revMoveStmt (.sub Ms.k₁) .tmp .mvOut1 .mvOut2 dwSetOpt dwIsSome dwGetBit
    | .mvOut2 => revMoveStmt .tmp .k1 .mvOut2 .done dwSetOpt dwIsSome dwGetBit
    | .done => .halt

private theorem dw_sub_inj {Ks : Type} : Function.Injective (DWK.sub : Ks → DWK Ks) :=
  fun _ _ h => DWK.sub.inj h

/-- Single-stack configuration helper using the exact `M.K` type of `doWhileMachine Ms`. -/
private def dwStk (Ms : BitStackMachine) (k0 : (doWhileMachine Ms).K) (xs : List Bool) :
    (doWhileMachine Ms).K → List Bool :=
  Function.update (fun _ => []) k0 xs

private theorem dwStk_self (Ms : BitStackMachine) (k0 : (doWhileMachine Ms).K) (xs : List Bool) :
    dwStk Ms k0 xs k0 = xs := by
  simp [dwStk]

private theorem dwStk_ne (Ms : BitStackMachine) (k0 k : (doWhileMachine Ms).K) (xs : List Bool)
    (h : k ≠ k0) : dwStk Ms k0 xs k = [] := by
  simp [dwStk, Function.update_of_ne h]

private theorem cfgSpace_dwStk (Ms : BitStackMachine) (k0 : (doWhileMachine Ms).K) (xs : List Bool)
    (l : Option (doWhileMachine Ms).Λ) (v : (doWhileMachine Ms).σ) :
    cfgSpace (doWhileMachine Ms) ⟨l, v, dwStk Ms k0 xs⟩ = xs.length := by
  unfold cfgSpace
  rw [Finset.sum_eq_single k0]
  · simp [dwStk]
  · intro k _ hk; simp [dwStk, Function.update_of_ne hk]
  · intro h; exact absurd (Finset.mem_univ k0) h

private theorem dwStk_move2 (Ms : BitStackMachine)
    (src dst : (doWhileMachine Ms).K) (l1 l2 next : (doWhileMachine Ms).Λ)
    (hne1 : src ≠ .tmp) (hne2 : (DWK.tmp : (doWhileMachine Ms).K) ≠ dst)
    (hp1 : (doWhileMachine Ms).prog l1 = revMoveStmt src .tmp l1 l2 dwSetOpt dwIsSome dwGetBit)
    (hp2 : (doWhileMachine Ms).prog l2 = revMoveStmt .tmp dst l2 next dwSetOpt dwIsSome dwGetBit)
    (xs : List Bool) (v : (doWhileMachine Ms).σ) :
    ∃ v', runN (doWhileMachine Ms).prog ((xs.length + 1) + (xs.length + 1))
      ⟨some l1, v, dwStk Ms src xs⟩ = ⟨some next, v', dwStk Ms dst xs⟩ := by
  have h1 := revMove_runN (doWhileMachine Ms).prog src .tmp hne1 l1 l2
    dwSetOpt dwIsSome dwGetBit (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hp1 v (dwStk Ms src xs)
  rw [dwStk_self] at h1
  obtain ⟨v1, hv1⟩ := h1
  have hS1 : Function.update (Function.update (dwStk Ms src xs) src []) .tmp
      (xs.reverse ++ dwStk Ms src xs .tmp) = dwStk Ms .tmp xs.reverse := by
    funext k
    rw [dwStk_ne Ms src .tmp xs hne1.symm, List.append_nil]
    by_cases ht : k = .tmp
    · subst ht; simp [dwStk]
    · by_cases hs : k = src
      · subst hs; simp [dwStk, Function.update_of_ne ht]
      · simp [dwStk, Function.update_of_ne ht, Function.update_of_ne hs]
  rw [hS1] at hv1
  have h2 := revMove_runN (doWhileMachine Ms).prog .tmp dst hne2 l2 next
    dwSetOpt dwIsSome dwGetBit (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hp2 v1 (dwStk Ms .tmp xs.reverse)
  erw [dwStk_self] at h2; rw [List.length_reverse] at h2
  obtain ⟨v2, hv2⟩ := h2
  have hS2 : Function.update (Function.update (dwStk Ms .tmp xs.reverse) .tmp []) dst
      (xs.reverse.reverse ++ dwStk Ms .tmp xs.reverse dst) = dwStk Ms dst xs := by
    funext k
    rw [dwStk_ne Ms .tmp dst xs.reverse hne2.symm, List.append_nil, List.reverse_reverse]
    by_cases hd : k = dst
    · subst hd; erw [Function.update_self, dwStk_self]
    · by_cases ht : k = .tmp
      · subst ht; erw [Function.update_of_ne hd, Function.update_self, dwStk_ne Ms dst .tmp xs hne2]
      · simp [dwStk, Function.update_of_ne hd, Function.update_of_ne ht]
  rw [hS2] at hv2
  refine ⟨v2, ?_⟩
  rw [runN_add, hv1, hv2]

/-- Single step execution of `Ms` inside `doWhileMachine Ms`, from `.enterSub` to `.popTag`. -/
private theorem dw_run_sub {f : List Bool → List Bool} (Ms : BitStackMachine) (Cs Ds : ℕ)
    (hMs : ∀ x : List Bool, ∃ t ≤ Cs * (x.length + 1) ^ Ds,
      let c := runN Ms.prog t (initCfg Ms x)
      c.l = none ∧ c.stk Ms.k₁ = f x ∧ ∀ k, k ≠ Ms.k₁ → c.stk k = [])
    (st : List Bool) (v : (doWhileMachine Ms).σ) :
    ∃ ts' ≤ Cs * (st.length + 1) ^ Ds, ∃ v',
      runN (doWhileMachine Ms).prog (1 + ts') ⟨some .enterSub, v, dwStk Ms (.sub Ms.k₀) st⟩ =
        ⟨some .popTag, v', dwStk Ms (.sub Ms.k₁) (f st)⟩ ∧
      (f st).length ≤ maxPushes Ms * (Cs * (st.length + 1) ^ Ds) := by
  let M := doWhileMachine Ms
  obtain ⟨ts, hts_le, hnone, hout, hclean⟩ := hMs st
  obtain ⟨ts', hts'_le, hexact⟩ := exists_haltsExact Ms.prog hnone
  have hlen : (f st).length ≤ maxPushes Ms * (Cs * (st.length + 1) ^ Ds) := by
    have hl := runN_stk_length_le Ms ts (initCfg Ms st) Ms.k₁
    have h0 : ((initCfg Ms st).stk Ms.k₁).length = 0 := by
      simp [initCfg, Function.update_of_ne Ms.k_ne.symm]
    rw [hout, h0, zero_add] at hl
    exact hl.trans (Nat.mul_le_mul_left _ hts_le)
  have hmatch0 : ∀ k, dwStk Ms (.sub Ms.k₀) st (.sub k) = (initCfg Ms st).stk k := by
    intro k
    by_cases hk : k = Ms.k₀
    · subst hk; erw [dwStk_self]; simp [initCfg]
    · have hne : (DWK.sub k : M.K) ≠ .sub Ms.k₀ := fun h => hk (DWK.sub.inj h)
      rw [dwStk_ne Ms (.sub Ms.k₀) (.sub k) st hne]; simp [initCfg, Function.update_of_ne hk]
  have hembed := embed_runN Ms.prog M.prog DWK.sub dw_sub_inj DWL.sub DWS.sub
    (fun s => match s with | .sub v => v | .ctrl _ => Ms.initVar) (fun _ => rfl)
    .popTag (fun _ => rfl) hexact (dwStk Ms (.sub Ms.k₀) st) hmatch0
  rcases hembed with ⟨hl2, _, hm2, hout2⟩
  let c2 := runN M.prog ts' ⟨some (.sub Ms.main), .sub Ms.initVar, dwStk Ms (.sub Ms.k₀) st⟩
  have hS2 : c2.stk = dwStk Ms (.sub Ms.k₁) (f st) := by
    funext k
    cases k with
    | sub ks =>
      have hck := hm2 ks; dsimp only [c2]; rw [hck]
      by_cases hks : ks = Ms.k₁
      · subst hks; erw [dwStk_self]; exact hout
      · have hne : (DWK.sub ks : M.K) ≠ .sub Ms.k₁ := fun h => hks (DWK.sub.inj h)
        rw [dwStk_ne Ms (.sub Ms.k₁) (.sub ks) (f st) hne, hclean ks hks]
    | k0 =>
      rw [hout2 .k0 (fun _ h => by cases h),
          dwStk_ne Ms (.sub Ms.k₀) .k0 st (fun h => by cases h),
          dwStk_ne Ms (.sub Ms.k₁) .k0 (f st) (fun h => by cases h)]
    | k1 =>
      rw [hout2 .k1 (fun _ h => by cases h),
          dwStk_ne Ms (.sub Ms.k₀) .k1 st (fun h => by cases h),
          dwStk_ne Ms (.sub Ms.k₁) .k1 (f st) (fun h => by cases h)]
    | tmp =>
      rw [hout2 .tmp (fun _ h => by cases h),
          dwStk_ne Ms (.sub Ms.k₀) .tmp st (fun h => by cases h),
          dwStk_ne Ms (.sub Ms.k₁) .tmp (f st) (fun h => by cases h)]
  refine ⟨ts', hts'_le.trans hts_le, c2.var, ?_, hlen⟩
  rw [runN_add]
  have h1 : runN M.prog 1 ⟨some .enterSub, v, dwStk Ms (.sub Ms.k₀) st⟩ =
      ⟨some (.sub Ms.main), .sub Ms.initVar, dwStk Ms (.sub Ms.k₀) st⟩ := rfl
  rw [h1]
  change c2 = _
  rcases hc : c2 with ⟨l', v', S'⟩
  have hl' : l' = some .popTag := by change c2.l = some .popTag at hl2; simpa [hc] using hl2
  have hS' : S' = dwStk Ms (.sub Ms.k₁) (f st) := by simpa [hc] using hS2
  subst hl'; subst hS'; rfl

private theorem dw_popTag (Ms : BitStackMachine) (ys : List Bool) (v : (doWhileMachine Ms).σ) :
    runN (doWhileMachine Ms).prog 1 ⟨some .popTag, v, dwStk Ms (.sub Ms.k₁) ys⟩ =
      ⟨some (if ys.head? = some true then .mvBack1 else .mvOut1),
       dwSetOpt v ys.head?,
       dwStk Ms (.sub Ms.k₁) ys.tail⟩ := by
  have hupd : Function.update (dwStk Ms (.sub Ms.k₁) ys) (.sub Ms.k₁) ys.tail =
      dwStk Ms (.sub Ms.k₁) ys.tail := by
    funext k
    by_cases hk : k = .sub Ms.k₁
    · subst hk; erw [Function.update_self, dwStk_self]
    · rw [Function.update_of_ne hk]; erw [dwStk_ne Ms (.sub Ms.k₁) k ys hk, dwStk_ne Ms (.sub Ms.k₁) k ys.tail hk]
  cases ys with
  | nil =>
    simp only [runN, BitStackTM.step, doWhileMachine, stepAux, dwSetOpt, dwIsTrue, List.head?_nil,
      List.tail_nil, Bool.false_eq_true, ↓reduceIte]
    erw [dwStk_self]; simp only [List.head?_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte]; congr 1
  | cons b tl =>
    cases b <;>
    · simp only [runN, BitStackTM.step, doWhileMachine, stepAux, dwSetOpt, dwIsTrue, List.head?_cons,
        List.tail_cons, Bool.false_eq_true, ↓reduceIte]
      erw [dwStk_self]; simp only [List.head?_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]; congr 1

/-- Core execution lemma for `doWhileMachine`: starting at `.enterSub` with `st` on
`sub Ms.k₀` and all other stacks empty, if `iterDoWhile` terminates in `≤ n` additional
iterations with every intermediate state of length `≤ B`, then `doWhileMachine Ms`
reaches `.halt` with exact output, clean non-output stacks, time `≤ (n + 1) * Tstep`,
and peak space at every single step `≤ B + K_card * maxPushes * Tstep`. -/
private theorem doWhileMachine_loop_run
    {f : List Bool → List Bool} (Ms : BitStackMachine) (Cs Ds : ℕ)
    (hMs : ∀ x : List Bool, ∃ t ≤ Cs * (x.length + 1) ^ Ds,
      let c := runN Ms.prog t (initCfg Ms x)
      c.l = none ∧ c.stk Ms.k₁ = f x ∧ ∀ k, k ≠ Ms.k₁ → c.stk k = [])
    (B : ℕ) :
    let M := doWhileMachine Ms
    let stepOutMax := maxPushes Ms * (Cs * (B + 1) ^ Ds)
    let Tstep := 1 + Cs * (B + 1) ^ Ds + 1 + 2 * (stepOutMax + 1) + 1
    ∀ (n : ℕ) (st : List Bool) (v : M.σ),
      (∀ i ≤ n, (doWhileState f i st).length ≤ B) →
      (f (doWhileState f n st)).head? ≠ some true →
      ∃ t ≤ (n + 1) * Tstep,
        let c0 : Cfg M.K M.Λ M.σ := ⟨some .enterSub, v, dwStk Ms (.sub Ms.k₀) st⟩
        let cEnd := runN M.prog t c0
        cEnd.l = none ∧
        cEnd.stk .k1 = iterDoWhile f n st ∧
        (∀ k, k ≠ .k1 → cEnd.stk k = []) ∧
        (∀ s ≤ t, cfgSpace M (runN M.prog s c0) ≤ B + Fintype.card M.K * (maxPushes M * Tstep)) := by
  intro M stepOutMax Tstep n
  induction n with
  | zero =>
    intro st v hB hstop
    have hst_le : st.length ≤ B := hB 0 le_rfl
    obtain ⟨ts', hts'_le, v2, hsub, hflen⟩ := dw_run_sub Ms Cs Ds hMs st v
    have hpow : (st.length + 1) ^ Ds ≤ (B + 1) ^ Ds := Nat.pow_le_pow_left (Nat.add_le_add_right hst_le 1) _
    have hts_B : ts' ≤ Cs * (B + 1) ^ Ds := hts'_le.trans (Nat.mul_le_mul_left _ hpow)
    have htail_le : (f st).tail.length ≤ stepOutMax := by
      have h1 : (f st).tail.length ≤ (f st).length := by cases f st <;> simp
      exact h1.trans (hflen.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)))
    have hpop := dw_popTag Ms (f st) v2
    have hneq : (f st).head? ≠ some true := hstop
    simp [hneq] at hpop
    obtain ⟨v3, hmv⟩ := dwStk_move2 Ms (.sub Ms.k₁) .k1 .mvOut1 .mvOut2 .done
      (fun h => by cases h) (fun h => by cases h) rfl rfl (f st).tail (dwSetOpt v2 (f st).head?)
    let tTotal := (1 + ts') + (1 + (((f st).tail.length + 1) + ((f st).tail.length + 1)) + 1)
    have ht_le : tTotal ≤ Tstep := by dsimp only [tTotal, Tstep]; omega
    let c0 : Cfg M.K M.Λ M.σ := ⟨some .enterSub, v, dwStk Ms (.sub Ms.k₀) st⟩
    have hrun : runN M.prog tTotal c0 = ⟨none, v3, dwStk Ms .k1 (f st).tail⟩ := by
      dsimp only [tTotal, c0]
      rw [runN_add, hsub, runN_add, runN_add, hpop, hmv]; rfl
    refine ⟨tTotal, by simpa using ht_le, ?_, ?_, ?_, ?_⟩
    · rw [hrun]
    · rw [hrun]; dsimp only; erw [dwStk_self]; rfl
    · intro k hk; rw [hrun]; exact dwStk_ne Ms .k1 k (f st).tail hk
    · intro s hs
      have hsp := runN_cfgSpace_le M s c0
      erw [cfgSpace_dwStk] at hsp
      exact hsp.trans (Nat.add_le_add hst_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hs.trans ht_le))))
  | succ n ih =>
    intro st v hB hstop
    have hst_le : st.length ≤ B := hB 0 (Nat.zero_le _)
    obtain ⟨ts', hts'_le, v2, hsub, hflen⟩ := dw_run_sub Ms Cs Ds hMs st v
    have hpow : (st.length + 1) ^ Ds ≤ (B + 1) ^ Ds := Nat.pow_le_pow_left (Nat.add_le_add_right hst_le 1) _
    have hts_B : ts' ≤ Cs * (B + 1) ^ Ds := hts'_le.trans (Nat.mul_le_mul_left _ hpow)
    have htail_le : (f st).tail.length ≤ stepOutMax := by
      have h1 : (f st).tail.length ≤ (f st).length := by cases f st <;> simp
      exact h1.trans (hflen.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)))
    let c0 : Cfg M.K M.Λ M.σ := ⟨some .enterSub, v, dwStk Ms (.sub Ms.k₀) st⟩
    by_cases hcont : (f st).head? = some true
    · -- Continue to next iteration with `(f st).tail`
      have hcons : f st = true :: (f st).tail := by
        cases h : f st with
        | nil => simp [h] at hcont
        | cons b tl =>
          simp [h] at hcont; subst hcont; rfl
      have hpop := dw_popTag Ms (f st) v2
      simp [hcont] at hpop
      obtain ⟨v3, hmv⟩ := dwStk_move2 Ms (.sub Ms.k₁) (.sub Ms.k₀) .mvBack1 .mvBack2 .enterSub
        (fun h => by cases h) (fun h => by cases h) rfl rfl (f st).tail (dwSetOpt v2 (some true))
      let tOne := (1 + ts') + (1 + (((f st).tail.length + 1) + ((f st).tail.length + 1)))
      have htOne_le : tOne ≤ Tstep := by dsimp only [tOne, Tstep]; omega
      have hrunOne : runN M.prog tOne c0 = ⟨some .enterSub, v3, dwStk Ms (.sub Ms.k₀) (f st).tail⟩ := by
        dsimp only [tOne, c0]
        rw [runN_add, hsub, runN_add, hpop, hmv]
      have hstate_shift : ∀ i, doWhileState f i (f st).tail = doWhileState f (i + 1) st := by
        intro i
        induction i with
        | zero => simp [doWhileState]
        | succ i ihi => simp only [doWhileState, ihi]
      have hB_rest : ∀ i ≤ n, (doWhileState f i (f st).tail).length ≤ B := by
        intro i hi; rw [hstate_shift i]; exact hB (i + 1) (Nat.succ_le_succ hi)
      have hstop_rest : (f (doWhileState f n (f st).tail)).head? ≠ some true := by
        rw [hstate_shift n]; exact hstop
      obtain ⟨tRest, htRest_le, hEnd_none, hEnd_out, hEnd_clean, hEnd_space⟩ :=
        ih (f st).tail v3 hB_rest hstop_rest
      refine ⟨tOne + tRest, ?_, ?_, ?_, ?_, ?_⟩
      · have : (n + 1 + 1) * Tstep = Tstep + (n + 1) * Tstep := by ring
        omega
      · rw [runN_add, hrunOne]; exact hEnd_none
      · rw [runN_add, hrunOne, hEnd_out]
        conv_rhs => unfold iterDoWhile; rw [hcons]
      · intro k hk; rw [runN_add, hrunOne]; exact hEnd_clean k hk
      · intro s hs
        by_cases hs1 : s ≤ tOne
        · have hsp := runN_cfgSpace_le M s c0
          erw [cfgSpace_dwStk] at hsp
          exact hsp.trans (Nat.add_le_add hst_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hs1.trans htOne_le))))
        · have hs2 : s - tOne ≤ tRest := by omega
          have hsplit : s = tOne + (s - tOne) := by omega
          rw [hsplit, runN_add, hrunOne]
          exact hEnd_space (s - tOne) hs2
    · -- Halt early on `f st` not starting with `true`
      have hpop := dw_popTag Ms (f st) v2
      simp [hcont] at hpop
      obtain ⟨v3, hmv⟩ := dwStk_move2 Ms (.sub Ms.k₁) .k1 .mvOut1 .mvOut2 .done
        (fun h => by cases h) (fun h => by cases h) rfl rfl (f st).tail (dwSetOpt v2 (f st).head?)
      let tTotal := (1 + ts') + (1 + (((f st).tail.length + 1) + ((f st).tail.length + 1)) + 1)
      have ht_le : tTotal ≤ Tstep := by dsimp only [tTotal, Tstep]; omega
      have hrun : runN M.prog tTotal c0 = ⟨none, v3, dwStk Ms .k1 (f st).tail⟩ := by
        dsimp only [tTotal, c0]
        rw [runN_add, hsub, runN_add, runN_add, hpop, hmv]; rfl
      have hiter_eq : iterDoWhile f (n + 1) st = (f st).tail := by
        unfold iterDoWhile
        cases h : f st with
        | nil => rfl
        | cons b tl =>
          cases b
          · rfl
          · exfalso; exact hcont (by simp [h])
      refine ⟨tTotal, ht_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_, ?_, ?_, ?_⟩
      · rw [hrun]
      · rw [hrun, hiter_eq]; exact dwStk_self Ms .k1 (f st).tail
      · intro k hk; rw [hrun]; exact dwStk_ne Ms .k1 k (f st).tail hk
      · intro s hs
        have hsp := runN_cfgSpace_le M s c0
        erw [cfgSpace_dwStk] at hsp
        exact hsp.trans (Nat.add_le_add hst_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hs.trans ht_le))))

/-- Master theorem: ANY unary `BitPoly` step function `f` compiles to a fixed
finite-alphabet Mathlib `Turing.FinTM2` (`FiniteAlphabetMachine`) executing `iterDoWhile f`
with simultaneous exact bit-time `≤ Ct * (K + 1) * (B + 1)^Dt` and peak total stack space
`≤ Cs * (B + 1)^Ds` (completely independent of the iteration count `K`!). -/
theorem doWhile_finTM2_time_space
    {f : List Bool → List Bool}
    (hf : BitPoly (fun v : Fin 1 → List Bool => f (v 0))) :
    ∃ (M : FiniteAlphabetMachine) (Ct Dt Cs Ds : ℕ),
      ∀ (x : List Bool) (K B : ℕ),
        (∀ i ≤ K, (doWhileState f i x).length ≤ B) →
        (f (doWhileState f K x)).head? ≠ some true →
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((iterDoWhile f K x).map M.outputAlphabet.invFun))
          (Ct * (K + 1) * (B + 1) ^ Dt)
          (Cs * (B + 1) ^ Ds)) := by
  obtain ⟨Ms, C1, D1, hMs⟩ := BitPoly.toCleanPolyTM_unary cleanPolyTMClosures hf
  let M := doWhileMachine Ms
  let Kcard := Fintype.card M.K
  let Pmax := maxPushes M
  let Psub := maxPushes Ms
  let Cstep := (2 * Psub + 1) * C1 + 10
  let Ct := 2 + Cstep
  let Dt := D1 + 1
  let Cs := 1 + Kcard * Pmax * (2 + Cstep) + 1
  let Ds := D1 + 1
  refine ⟨toFiniteAlphabetMachine M, Ct, Dt, Cs, Ds, fun x K B hB hstop => ?_⟩
  have hx_le : x.length ≤ B := hB 0 (Nat.zero_le _)
  obtain ⟨v2, hrunIn⟩ := dwStk_move2 Ms .k0 (.sub Ms.k₀) .mvIn1 .mvIn2 .enterSub
    (fun h => by cases h) (fun h => by cases h) rfl rfl x M.initVar
  let tIn := (x.length + 1) + (x.length + 1)
  have hinit_eq : initCfg M x = ⟨some .mvIn1, M.initVar, dwStk Ms .k0 x⟩ := rfl
  obtain ⟨tLoop, htLoop_le, hnone, hout, hclean, hloop_sp⟩ :=
    doWhileMachine_loop_run Ms C1 D1 hMs B K x v2 hB hstop
  let Tstep := 1 + C1 * (B + 1) ^ D1 + 1 + 2 * (Psub * (C1 * (B + 1) ^ D1) + 1) + 1
  have hpow_ge1 : 1 ≤ (B + 1) ^ D1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow_le : (B + 1) ^ D1 ≤ (B + 1) ^ (D1 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have hB1_le : B + 1 ≤ (B + 1) ^ (D1 + 1) := by
    simpa [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos B) (Nat.succ_le_succ (Nat.zero_le D1))
  have hTstep_le : Tstep ≤ Cstep * (B + 1) ^ Dt := by
    have h1 : Tstep = (2 * Psub + 1) * (C1 * (B + 1) ^ D1) + 5 := by dsimp only [Tstep]; ring
    rw [h1]
    have h5 : 5 ≤ 10 * (B + 1) ^ D1 := by omega
    have heq : (2 * Psub + 1) * (C1 * (B + 1) ^ D1) + 10 * (B + 1) ^ D1 =
        ((2 * Psub + 1) * C1 + 10) * (B + 1) ^ D1 := by ring
    have h2 : (2 * Psub + 1) * (C1 * (B + 1) ^ D1) + 5 ≤
        ((2 * Psub + 1) * C1 + 10) * (B + 1) ^ D1 := by omega
    exact h2.trans (Nat.mul_le_mul_left _ hpow_le)
  have htIn_le : tIn ≤ 2 * (B + 1) ^ Dt := by
    have : tIn ≤ 2 * (B + 1) := by dsimp only [tIn]; omega
    exact this.trans (Nat.mul_le_mul_left 2 hB1_le)
  have htAll_le : tIn + tLoop ≤ Ct * (K + 1) * (B + 1) ^ Dt := by
    have h1 : tIn ≤ 2 * (K + 1) * (B + 1) ^ Dt := by
      have : 2 * (B + 1) ^ Dt ≤ 2 * (K + 1) * (B + 1) ^ Dt := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
      exact htIn_le.trans this
    have h2 : tLoop ≤ Cstep * (K + 1) * (B + 1) ^ Dt := by
      change tLoop ≤ (K + 1) * Tstep at htLoop_le
      have h3 : (K + 1) * Tstep ≤ (K + 1) * (Cstep * (B + 1) ^ Dt) :=
        Nat.mul_le_mul_left _ hTstep_le
      have h4 : (K + 1) * (Cstep * (B + 1) ^ Dt) = Cstep * (K + 1) * (B + 1) ^ Dt := by ring
      omega
    have h5 : 2 * (K + 1) * (B + 1) ^ Dt + Cstep * (K + 1) * (B + 1) ^ Dt =
        Ct * (K + 1) * (B + 1) ^ Dt := by dsimp only [Ct]; ring
    omega
  have hsp_bound : B + Kcard * (Pmax * max tIn Tstep) ≤ Cs * (B + 1) ^ Ds := by
    have hmax : max tIn Tstep ≤ (2 + Cstep) * (B + 1) ^ Ds := by
      apply max_le
      · exact htIn_le.trans (Nat.mul_le_mul_right _ (by omega))
      · exact hTstep_le.trans (Nat.mul_le_mul_right _ (by omega))
    have h1 : Kcard * (Pmax * max tIn Tstep) ≤ Kcard * Pmax * (2 + Cstep) * (B + 1) ^ Ds := by
      have := Nat.mul_le_mul_left Kcard (Nat.mul_le_mul_left Pmax hmax)
      simpa [Nat.mul_assoc] using this
    have h2 : B ≤ 1 * (B + 1) ^ Ds := by
      simpa using (Nat.le_succ B).trans hB1_le
    have h3 : 1 * (B + 1) ^ Ds + Kcard * Pmax * (2 + Cstep) * (B + 1) ^ Ds ≤ Cs * (B + 1) ^ Ds := by
      have : (1 + Kcard * Pmax * (2 + Cstep)) * (B + 1) ^ Ds =
          1 * (B + 1) ^ Ds + Kcard * Pmax * (2 + Cstep) * (B + 1) ^ Ds := by ring
      have hle : 1 + Kcard * Pmax * (2 + Cstep) ≤ Cs := by dsimp only [Cs]; omega
      exact this ▸ Nat.mul_le_mul_right _ hle
    omega
  have hres := toFinTM2_outputsInTimeSpace M x (iterDoWhile f K x) (tIn + tLoop)
    (Ct * (K + 1) * (B + 1) ^ Dt) (Cs * (B + 1) ^ Ds) htAll_le
    (by rw [runN_add, hinit_eq, hrunIn]; exact hnone)
    (by rw [runN_add, hinit_eq, hrunIn]; exact hout)
    (fun k hk => by rw [runN_add, hinit_eq, hrunIn]; exact hclean k hk)
    (fun s hs => by
      by_cases hs1 : s ≤ tIn
      · have hsp := runN_cfgSpace_le M s (initCfg M x)
        rw [hinit_eq] at hsp; erw [cfgSpace_dwStk] at hsp
        have hs_max : s ≤ max tIn Tstep := hs1.trans (le_max_left _ _)
        exact (hsp.trans (Nat.add_le_add hx_le
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs_max)))).trans hsp_bound
      · have hs2 : s - tIn ≤ tLoop := by omega
        have hsplit : s = tIn + (s - tIn) := by omega
        rw [hsplit, runN_add, hinit_eq, hrunIn]
        have hsp := hloop_sp (s - tIn) hs2
        have hT_max : Tstep ≤ max tIn Tstep := le_max_right _ _
        exact (hsp.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_max)) B)).trans hsp_bound)
  simpa [toFiniteAlphabetMachine, Equiv.refl] using hres

end BitStackTM
end MMN.RandomizedQuartic
