/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import Lean
import MMN.BitPolyGraphRestore

/-! # Automated proof-producing tactic for `BitPoly` membership

Provides the `@[bitpoly]` attribute and the `bitpoly` tactic to discharge
`BitPoly (fun v => ...)` goals automatically by head-indexed structural recursion,
handling `let`-bindings linearly via `BitPoly.let_bind`, `Fin.tail` lifting via
`BitPoly.lift1`, and `buildRow`/`concatRows`/`firstIdxAux`/`fixedLoop` binders directly.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyTactic

open BitPolyAlgebra

theorem BitPoly.lift1 {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun u : Fin (m + 1) → List Bool => f (Fin.tail u)) :=
  BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)

theorem BitPoly.let_bind {m : ℕ} {e : (Fin m → List Bool) → List Bool}
    {body : (Fin (m + 1) → List Bool) → List Bool}
    (he : BitPoly e) (hb : BitPoly body) :
    BitPoly (fun v => body (Fin.cons (e v) v)) :=
  (BitPoly.comp hb (hs := Fin.cases e (fun j v => v j))
    (fun j => Fin.cases he (fun i => BitPoly.proj i) j)).of_eq fun v => by
    congr 1; funext i; cases i using Fin.cases <;> rfl

theorem BitPoly.cons_rule {m : ℕ} (b : Bool) {f : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) : BitPoly (fun v => b :: f v) :=
  BitPoly.cons b hf

theorem BitPoly.tail_rule {m : ℕ} {f : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) : BitPoly (fun v => (f v).tail) :=
  BitPoly.tail hf

theorem BitPoly.ite_const {m : ℕ} (p : Prop) [Decidable p]
    {ft fe : (Fin m → List Bool) → List Bool}
    (ht : p → BitPoly ft) (he : ¬p → BitPoly fe) :
    BitPoly (fun v => if p then ft v else fe v) := by
  by_cases hp : p
  · exact (ht hp).of_eq fun v => by simp [hp]
  · exact (he hp).of_eq fun v => by simp [hp]

theorem BitPoly.cond_const {m : ℕ} (b : Bool)
    {ft fe : (Fin m → List Bool) → List Bool}
    (ht : BitPoly ft) (he : BitPoly fe) :
    BitPoly (fun v => cond b (ft v) (fe v)) := by
  cases b <;> assumption

theorem BitPoly.buildRow_lift {m : ℕ}
    {fbit : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hbit : BitPoly fbit) (hn : BitPoly fn) :
    BitPoly (fun v => buildRow (fun i_u =>
      match fbit (Fin.cons i_u v) with | true :: _ => true | _ => false) (fn v)) :=
  buildRow_bitPoly hbit hn

theorem BitPoly.concatRows_lift {m : ℕ}
    {frow : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hrow : BitPoly frow) (hn : BitPoly fn) :
    BitPoly (fun v => concatRows (fun i_u => frow (Fin.cons i_u v)) (fn v)) :=
  concatRows_bitPoly hrow hn


theorem BitPoly.replicateFalse {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => List.replicate (f v).length false) :=
  (buildRow_bitPoly (fpred := fun _ => []) BitPoly.nil hf).of_eq fun v => by
    suffices h : ∀ xs : List Bool, buildRowAux (fun _ => false) xs = List.replicate xs.length false by
      simp [buildRow, h]
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih => simp [buildRowAux, ih, List.replicate_succ]

theorem BitPoly.replicateTrue_add {m : ℕ} {fa fb : (Fin m → List Bool) → ℕ}
    (ha : BitPoly (fun v => List.replicate (fa v) true))
    (hb : BitPoly (fun v => List.replicate (fb v) true)) :
    BitPoly (fun v => List.replicate (fa v + fb v) true) :=
  (BitPoly.append ha hb).of_eq fun v => by rw [List.replicate_add]

theorem BitPoly.replicateTrue_mul {m : ℕ} {fa fb : (Fin m → List Bool) → ℕ}
    (ha : BitPoly (fun v => List.replicate (fa v) true))
    (hb : BitPoly (fun v => List.replicate (fb v) true)) :
    BitPoly (fun v => List.replicate (fa v * fb v) true) :=
  (BitPoly.unaryMul ha hb).of_eq fun v => by simp [List.length_replicate]

theorem BitPoly.replicateFalse_of_true {m : ℕ} {fa : (Fin m → List Bool) → ℕ}
    (ha : BitPoly (fun v => List.replicate (fa v) true)) :
    BitPoly (fun v => List.replicate (fa v) false) :=
  (BitPoly.replicateFalse ha).of_eq fun v => by simp [List.length_replicate]

theorem BitPoly.take_succ {m : ℕ} {fk fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hx : BitPoly fx) :
    BitPoly (fun v => (fx v).take ((fk v).length + 1)) :=
  (BitPoly.take (BitPoly.cons true hk) hx).of_eq fun _ => rfl

theorem BitPoly.drop_succ {m : ℕ} {fk fx : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hx : BitPoly fx) :
    BitPoly (fun v => (fx v).drop ((fk v).length + 1)) :=
  (BitPoly.drop (BitPoly.cons true hk) hx).of_eq fun _ => rfl

end BitPolyTactic
end MMN.RandomizedQuartic

namespace BitPolyAuto

open Lean Meta Elab Tactic

private def coreBitPolyRules : Array Name := #[
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.nil,
  ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.cons_rule,
  ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.tail_rule,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.append,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.reverse,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.replicateTrue,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.drop,
  ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.take_succ,
  ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.drop_succ,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.take,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryMul,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryPow,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.polyRuler,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.leadingTrues,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.packPair,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unpackFst,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unpackSnd,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.boolNot,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.boolAnd,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.boolOr,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryLe,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryLt,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryEq,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.nthBit,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.unaryChoose2,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.binSucc,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.encodeNatUnary,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.encodeUnaryNatBits,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.readUnaryVal,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.readUnaryRest,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.readUnaryOk,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.countTrue_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.outputBoundBits_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.stepEdgeValid_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.scanUnaryEdgesOk_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.stepAdjScan_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.edgeStreamAdjBit_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.buildAdjMatrix_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.leafAdjBit_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.flipAdjStep_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.flipAdjLoop_bitPoly,
  ``MMN.RandomizedQuartic.BitPolyAlgebra.serializeAdjGraph_bitPoly
]

/-- Extract the head constant name of a `BitPoly (fun v => head ...)` theorem. -/
private def ruleHeadConst (env : Environment) (decl : Name) : Option Name :=
  match env.find? decl with
  | none => none
  | some ci =>
    let rec stripForall (e : Expr) : Expr :=
      match e with
      | .forallE _ _ b _ => stripForall b
      | _ => e
    let concl := stripForall ci.type
    if concl.isAppOfArity ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly 2 then
      match concl.appArg! with
      | .lam _ _ body _ =>
        match body.getAppFn with
        | .const c _ => some c
        | _ => none
      | _ => none
    else none

initialize bitpolyExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun arr n => arr.push n
    initial := coreBitPolyRules
  }

initialize registerBuiltinAttribute {
  name := `bitpoly
  descr := "Register a BitPoly closure theorem for the `bitpoly` tactic."
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    bitpolyExt.add decl kind
}

private def tryApplyConst (g : MVarId) (c : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let e ← mkConstWithFreshMVarLevels c
    let subgoals ← g.apply e
    return some subgoals
  catch _ =>
    restoreState s
    return none

private def tryApplyExpr (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let subgoals ← g.apply e
    return some subgoals
  catch _ =>
    restoreState s
    return none

private def tryAssumptionBitPoly (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    g.assumption
    return true
  catch _ =>
    restoreState s
    return false

private def countBVar (e : Expr) (idx : Nat := 0) : Nat :=
  if !e.hasLooseBVar idx then 0
  else match e with
    | .bvar j => if j == idx then 1 else 0
    | .app f a => countBVar f idx + countBVar a idx
    | .lam _ t b _ => countBVar t idx + countBVar b (idx + 1)
    | .forallE _ t b _ => countBVar t idx + countBVar b (idx + 1)
    | .letE _ t v b _ => countBVar t idx + countBVar v idx + countBVar b (idx + 1)
    | .mdata _ b => countBVar b idx
    | .proj _ _ b => countBVar b idx
    | _ => 0

private def onlyTailBVar (e : Expr) (idx : Nat := 0) : Bool :=
  if !e.hasLooseBVar idx then true
  else match e with
    | .bvar _ => false
    | .app f a =>
      if f.isAppOfArity ``Fin.tail 2 && a == .bvar idx then true
      else onlyTailBVar f idx && onlyTailBVar a idx
    | .lam _ t b _ => onlyTailBVar t idx && onlyTailBVar b (idx + 1)
    | .forallE _ t b _ => onlyTailBVar t idx && onlyTailBVar b (idx + 1)
    | .letE _ t v b _ => onlyTailBVar t idx && onlyTailBVar v idx && onlyTailBVar b (idx + 1)
    | .mdata _ b => onlyTailBVar b idx
    | .proj _ _ b => onlyTailBVar b idx
    | _ => true

private def stripFinTail (e : Expr) (idx : Nat := 0) : Expr :=
  if !e.hasLooseBVar idx then e
  else match e with
    | .app f a =>
      if f.isAppOfArity ``Fin.tail 2 && a == .bvar idx then .bvar idx
      else .app (stripFinTail f idx) (stripFinTail a idx)
    | .lam n t b bi => .lam n (stripFinTail t idx) (stripFinTail b (idx + 1)) bi
    | .forallE n t b bi => .forallE n (stripFinTail t idx) (stripFinTail b (idx + 1)) bi
    | .letE n t v b nd => .letE n (stripFinTail t idx) (stripFinTail v idx) (stripFinTail b (idx + 1)) nd
    | .mdata d b => .mdata d (stripFinTail b idx)
    | .proj s i b => .proj s i (stripFinTail b idx)
    | _ => e

/-- Build `fun u : Fin (m + 1) → List Bool => ...` replacing bvar 0 with `u 0` and bvar 1 with `Fin.tail u`. -/
private def mkUnaryLiftedFn (m : Expr) (innerBody : Expr) : MetaM Expr := do
  let listBool := mkApp (mkConst ``List [0]) (mkConst ``Bool)
  let m1 ← mkAppM ``HAdd.hAdd #[m, mkNatLit 1]
  let uType ← mkArrow (mkApp (mkConst ``Fin) m1) listBool
  withLocalDeclD `u uType fun u => do
    let u0 ← mkAppOptM ``Fin.mk #[some m1, some (mkNatLit 0), some (← mkAppM ``Nat.zero_lt_succ #[m])]
    let u0Val := mkApp u u0
    let uTail ← mkAppM ``Fin.tail #[u]
    let body := innerBody.instantiateRev #[uTail, u0Val]
    mkLambdaFVars #[u] body

/-- Build `fun u : Fin (m + 2) → List Bool => ...` replacing bvar 0 (st) with `u 1`, bvar 1 (c) with `u 0`, bvar 2 (v) with `Fin.tail (Fin.tail u)`. -/
private def mkBinaryLiftedFn (m : Expr) (innerBody : Expr) : MetaM Expr := do
  let listBool := mkApp (mkConst ``List [0]) (mkConst ``Bool)
  let m1 ← mkAppM ``HAdd.hAdd #[m, mkNatLit 1]
  let m2 ← mkAppM ``HAdd.hAdd #[m, mkNatLit 2]
  let uType ← mkArrow (mkApp (mkConst ``Fin) m2) listBool
  withLocalDeclD `u uType fun u => do
    let f0 ← mkAppOptM ``Fin.mk #[some m2, some (mkNatLit 0), some (← mkAppM ``Nat.zero_lt_succ #[m1])]
    let f1 ← mkAppOptM ``Fin.mk #[some m2, some (mkNatLit 1),
      some (← mkAppM ``Nat.succ_lt_succ #[← mkAppM ``Nat.zero_lt_succ #[m]])]
    let uTail1 ← mkAppM ``Fin.tail #[u]
    let uTail2 ← mkAppM ``Fin.tail #[uTail1]
    -- innerBody has bvar 2 = v, bvar 1 = c, bvar 0 = st
    let body := innerBody.instantiateRev #[uTail2, mkApp u f0, mkApp u f1]
    mkLambdaFVars #[u] body

private partial def solveBitPoly (depth : Nat) (extra : Array Name)
    (ruleMap : Std.HashMap Name (Array Name)) (unfoldedTop : Bool)
    (g : MVarId) : MetaM Unit := do
  if depth == 0 then
    throwError "bitpoly: recursion depth exceeded on goal:\n{g}"
  g.withContext do
    if ← tryAssumptionBitPoly g then
      return
    let tgt ← instantiateMVars (← g.getType)
    -- Handle `p → BitPoly ...` from `ite_const`
    if tgt.isArrow then
      let (_, g') ← g.intro1
      solveBitPoly (depth - 1) extra ruleMap false g'
      return
    unless tgt.isAppOfArity ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly 2 do
      if ← tryAssumptionBitPoly g then return
      throwError "bitpoly: unexpected non-BitPoly goal:\n{tgt}"
    let mExpr := tgt.appFn!.appArg!
    let fn := tgt.appArg!
    let fn ← if fn.isLambda then pure fn else whnfR fn
    if !fn.isLambda then
      for c in extra do
        if let some sgs ← tryApplyConst g c then
          for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
          return
      throwError "bitpoly: cannot solve non-lambda BitPoly goal:\n{tgt}"
    let .lam varName varType body bi := fn | unreachable!
    let body := body.headBeta
    -- 1. Constant function
    if !body.hasLooseBVar 0 then
      if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.const then
        for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
        return
    -- 2. Direct projection `v i`
    if body.isApp && body.appFn! == .bvar 0 && !body.appArg!.hasLooseBVar 0 then
      if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyAlgebra.BitPoly.proj then
        for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
        return
    -- 3. `let x := xVal; xBody` -> linear `BitPoly.let_bind` when `xType` is `List Bool`
    if let .letE _ xType xVal xBody _ := body then
      let listBool := mkApp (mkConst ``List [0]) (mkConst ``Bool)
      if countBVar xBody 0 ≥ 2 && (← isDefEq xType listBool) then
        let s ← saveState
        try
          let eFn := Expr.lam varName varType xVal bi
          let bodyFn ← mkUnaryLiftedFn mExpr xBody
          let appE ← mkAppOptM ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.let_bind
            #[some mExpr, some eFn, some bodyFn]
          if let some sgs ← tryApplyExpr g appE then
            for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
            return
        catch _ => restoreState s
      -- Fallback: zeta-reduce single let
      let newBody := xBody.instantiate1 xVal
      let g' ← g.change (mkApp tgt.appFn! (Expr.lam varName varType newBody bi))
      solveBitPoly (depth - 1) extra ruleMap unfoldedTop g'
      return
    -- 4. `Fin.tail` lifting when `bvar 0` only appears inside `Fin.tail (bvar 0)`
    if onlyTailBVar body 0 then
      let s ← saveState
      try
        let mPred ← mkFreshExprMVar (some (mkConst ``Nat))
        let mPred1 ← mkAppM ``HAdd.hAdd #[mPred, mkNatLit 1]
        if ← isDefEq mExpr mPred1 then
          let mPred ← instantiateMVars mPred
          let listBool := mkApp (mkConst ``List [0]) (mkConst ``Bool)
          let prevType ← mkArrow (mkApp (mkConst ``Fin) mPred) listBool
          let fExpr := Expr.lam varName prevType (stripFinTail body 0) bi
          let appE ← mkAppOptM ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.lift1
            #[some mPred, some fExpr]
          if let some sgs ← tryApplyExpr g appE then
            for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
            return
        restoreState s
      catch _ => restoreState s
    -- 5. Special binder combinators: `buildRow`, `concatRows`, `firstIdxAux`, `fixedLoop`, `ite`, `cond`
    let head := body.getAppFn
    let args := body.getAppArgs
    if let .const cName _ := head then
      -- 5a. `ite` with constant condition
      if cName == ``ite && args.size == 5 && !args[1]!.hasLooseBVar 0 then
        if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.ite_const then
          for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
          return
      -- 5b. `cond` with constant Bool condition
      if cName == ``cond && args.size == 4 && !args[1]!.hasLooseBVar 0 then
        if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.cond_const then
          for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
          return
      -- 5b2. `List.replicate n b` where `n` is a polynomial expression in `.length` and constants
      if cName == ``List.replicate && args.size == 3 then
        let nArg := args[1]!
        let bArg := args[2]!
        if bArg == mkConst ``Bool.false then
          if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.replicateFalse_of_true then
            for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
            return
        if bArg == mkConst ``Bool.true then
          let nHead := nArg.getAppFn
          if nHead.isConstOf ``HAdd.hAdd || nHead.isConstOf ``Nat.add then
            if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.replicateTrue_add then
              for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
              return
          if nHead.isConstOf ``HMul.hMul || nHead.isConstOf ``Nat.mul then
            if let some sgs ← tryApplyConst g ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.replicateTrue_mul then
              for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
              return
      -- 5c. `buildRow (fun i_u => match e with | true :: _ => true | _ => false) n`
      if cName == ``MMN.RandomizedQuartic.BitPolyAlgebra.buildRow && args.size == 2 then
        let s ← saveState
        try
          let .lam _ _ rowBody _ := args[0]! | throwError "not lam"
          let fbitExpr ←
            if rowBody == mkConst ``Bool.true then
              mkUnaryLiftedFn mExpr (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Bool) (mkConst ``Bool.true) (mkApp (mkConst ``List.nil [0]) (mkConst ``Bool)))
            else if rowBody == mkConst ``Bool.false then
              mkUnaryLiftedFn mExpr (mkApp (mkConst ``List.nil [0]) (mkConst ``Bool))
            else
              let rec extractScrut (e : Expr) : Option Expr :=
                match e with
                | .letE n t v b nd => (extractScrut b).map fun s => .letE n t v s nd
                | .app .. =>
                  let fn := e.getAppFn
                  let as := e.getAppArgs
                  if fn.isConstOf ``List.casesOn && as.size >= 3 then some as[2]!
                  else if fn.isConst && as.size >= 2 then some as[1]!
                  else none
                | _ => none
              match extractScrut rowBody with
              | some scrut => mkUnaryLiftedFn mExpr scrut
              | none => throwError "cannot extract buildRow scrutinee"
          let fnExpr := Expr.lam varName varType args[1]! bi
          let appE ← mkAppOptM ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.buildRow_lift
            #[some mExpr, some fbitExpr, some fnExpr]
          if let some sgs ← tryApplyExpr g appE then
            for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
            return
        catch _ => restoreState s
      -- 5d. `concatRows (fun i_u => rowBody) n`
      if cName == ``MMN.RandomizedQuartic.BitPolyAlgebra.concatRows && args.size == 2 then
        let s ← saveState
        try
          let .lam _ _ rowBody _ := args[0]! | throwError "not lam"
          let frowExpr ← mkUnaryLiftedFn mExpr rowBody
          let fnExpr := Expr.lam varName varType args[1]! bi
          let appE ← mkAppOptM ``MMN.RandomizedQuartic.BitPolyTactic.BitPoly.concatRows_lift
            #[some mExpr, some frowExpr, some fnExpr]
          if let some sgs ← tryApplyExpr g appE then
            for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
            return
        catch _ => restoreState s
      -- 5e. `firstIdxAux (fun i_u => predBody) n` (resolved dynamically when `BitPolyUtils` is imported)
      if cName == `MMN.RandomizedQuartic.BitPolyUtils.firstIdxAux && args.size == 2 then
        let env ← getEnv
        let ruleName := `MMN.RandomizedQuartic.BitPolyUtils.firstIdxAux_bitPoly
        if env.contains ruleName then
          let s ← saveState
          try
            let .lam _ _ predBody _ := args[0]! | throwError "not lam"
            let fpredExpr ← mkUnaryLiftedFn mExpr predBody
            let fnExpr := Expr.lam varName varType args[1]! bi
            let appE ← mkAppOptM ruleName #[some mExpr, some fpredExpr, some fnExpr]
            if let some sgs ← tryApplyExpr g appE then
              for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
              return
          catch _ => restoreState s
      -- 5g. `signedSumLoop w (fun k_u => fBody) cl` (resolved dynamically when `BitPolyUtils` is imported)
      if cName == `MMN.RandomizedQuartic.BitPolyUtils.signedSumLoop && args.size == 3 then
        let env ← getEnv
        let ruleName := `MMN.RandomizedQuartic.BitPolyUtils.signedSumLoop_bitPoly
        if env.contains ruleName then
          let s ← saveState
          try
            let .lam _ _ fBody _ := args[1]! | throwError "not lam"
            let fwExpr := Expr.lam varName varType args[0]! bi
            let fclExpr := Expr.lam varName varType args[2]! bi
            let ffExpr ← mkUnaryLiftedFn mExpr fBody
            let appE ← mkAppOptM ruleName #[some mExpr, some fwExpr, some fclExpr, some ffExpr]
            if let some sgs ← tryApplyExpr g appE then
              for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
              return
          catch _ => restoreState s
      -- 5f. `fixedLoop cap init (fun c st => stepBody) cl` (resolved dynamically when `BitPolyUtils` is imported)
      if cName == `MMN.RandomizedQuartic.BitPolyUtils.fixedLoop && args.size == 4 then
        let env ← getEnv
        let ruleName := `MMN.RandomizedQuartic.BitPolyUtils.fixedLoop_bitPoly
        if env.contains ruleName then
          let s ← saveState
          try
            let .lam _ _ (.lam _ _ stepBody _) _ := args[2]! | throwError "not 2-lam"
            let fcapExpr := Expr.lam varName varType args[0]! bi
            let finitExpr := Expr.lam varName varType args[1]! bi
            let fstepExpr ← mkBinaryLiftedFn mExpr stepBody
            let fclExpr := Expr.lam varName varType args[3]! bi
            let appE ← mkAppOptM ruleName
              #[some mExpr, some fcapExpr, some finitExpr, some fclExpr, some fstepExpr]
            if let some sgs ← tryApplyExpr g appE then
              for sg in sgs do solveBitPoly (depth - 1) extra ruleMap false sg
              return
          catch _ => restoreState s
      -- 6. Head-indexed rule lookup (O(1))
      let candidates := extra ++ (ruleMap.getD cName #[])
      for c in candidates do
        let s ← saveState
        if let some sgs ← tryApplyConst g c then
          let mut allOk := true
          try
            for sg in sgs do
              solveBitPoly (depth - 1) extra ruleMap false sg
          catch _ =>
            allOk := false
            restoreState s
          if allOk then return
      -- 7. Unfold the head constant of `body` when it remains opaque.
      if !unfoldedTop then
        let s ← saveState
        try
          let g' ← g.deltaTarget (· == cName)
          solveBitPoly (depth - 1) extra ruleMap true g'
          return
        catch _ =>
          restoreState s
    throwError "bitpoly: failed to discharge goal:\n{tgt}"

syntax "bitpoly" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bitpoly $[ [ $ids,* ] ]?) => do
    let extra ← match ids with
      | none => pure #[]
      | some arr => arr.getElems.mapM fun id => resolveGlobalConstNoOverload id
    let env ← getEnv
    let reg := bitpolyExt.getState env
    let mut ruleMap : Std.HashMap Name (Array Name) := {}
    for c in reg.reverse do
      if let some h := ruleHeadConst env c then
        ruleMap := ruleMap.insert h ((ruleMap.getD h #[]).push c)
    let g ← getMainGoal
    solveBitPoly 400 extra ruleMap false g
    replaceMainGoal []

end BitPolyAuto
