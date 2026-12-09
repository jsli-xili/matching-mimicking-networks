/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedBitProgram
import MMN.BitPolyGraphRestore

/-! # Bit complexity of graph restoration

`restoreBitStageImpl` agrees with `BitProgram.restoreBitStage` on every
bitstring, giving the polynomial-time realization of the restoration stage.
-/
namespace MMN.RandomizedQuartic
namespace RandomizedRestoration

open BitPolyAlgebra

/-! ## Generic `buildRow` / `concatRows` index lemmas (strictly bounded `< cols.length`) -/

private theorem buildRowAux_eq_ofFn_rev (pred : List Bool → Bool) (f : ℕ → Bool)
    (cols : List Bool) (hf : ∀ u, u.length < cols.length → pred u = f u.length) :
    buildRowAux pred cols = (List.ofFn (fun i : Fin cols.length => f i.val)).reverse := by
  induction cols with
  | nil => rfl
  | cons _ cs ih =>
    have hcs := ih (fun u hu => hf u (Nat.lt_succ_of_lt hu))
    have htop := hf cs (Nat.lt_succ_self cs.length)
    rw [buildRowAux, htop, hcs]
    change f cs.length :: (List.ofFn fun i : Fin cs.length => f i.val).reverse =
      (List.ofFn fun i : Fin (cs.length + 1) => f i.val).reverse
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp [Fin.val_castSucc, Fin.val_last]

theorem buildRow_eq_ofFn (pred : List Bool → Bool) (f : ℕ → Bool)
    (cols : List Bool) (hf : ∀ u, u.length < cols.length → pred u = f u.length) :
    buildRow pred cols = List.ofFn (fun i : Fin cols.length => f i.val) := by
  unfold buildRow
  rw [buildRowAux_eq_ofFn_rev pred f cols hf, List.reverse_reverse]

theorem concatRows_eq_flatMap (rowFn : List Bool → List Bool) (g : ℕ → List Bool)
    (rows : List Bool) (hg : ∀ u, u.length < rows.length → rowFn u = g u.length) :
    concatRows rowFn rows = (List.finRange rows.length).flatMap (fun i => g i.val) := by
  induction rows with
  | nil => rfl
  | cons _ cs ih =>
    have hcs := ih (fun u hu => hg u (Nat.lt_succ_of_lt hu))
    have htop := hg cs (Nat.lt_succ_self cs.length)
    rw [concatRows, hcs, htop, List.length_cons, List.finRange_succ_last, List.flatMap_append]
    simp only [List.flatMap_map, Function.comp_def, Fin.val_castSucc, List.flatMap_singleton,
      Fin.val_last]

private theorem nthBit_eq_of_getElem (xs idx : List Bool) (h : idx.length < xs.length) :
    nthBit xs idx = if xs[idx.length]'h then [true] else [] := by
  unfold nthBit
  have hd : xs.drop idx.length = xs[idx.length]'h :: xs.drop (idx.length + 1) :=
    List.drop_eq_getElem_cons h
  rw [hd]
  cases xs[idx.length]'h <;> rfl

private theorem nthBit_eq_getElem? (xs idx : List Bool) :
    nthBit xs idx = if xs[idx.length]?.getD false then [true] else [] := by
  by_cases h : idx.length < xs.length
  · rw [nthBit_eq_of_getElem xs idx h, List.getElem?_eq_getElem h, Option.getD_some]
  · have hge : xs.length ≤ idx.length := Nat.le_of_not_lt h
    unfold nthBit
    rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge, Option.getD_none]
    rfl

private theorem flatMap_finRange_length {n : ℕ} (g : Fin n → List Bool) (B : ℕ)
    (hB : ∀ i, (g i).length = B) :
    ((List.finRange n).flatMap g).length = n * B := by
  have h1 : ((List.finRange n).flatMap g).length = ((List.finRange n).map (fun i => (g i).length)).sum :=
    List.length_flatMap
  rw [h1]
  have h2 : (List.finRange n).map (fun i => (g i).length) = List.replicate n B := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [hB]
  rw [h2, List.sum_replicate, smul_eq_mul]

private theorem flatMap_finRange_getElem {n B : ℕ} (g : Fin n → List Bool)
    (hB : ∀ i, (g i).length = B) (x : Fin n) (y : Fin B)
    (hxy : x.val * B + y.val < ((List.finRange n).flatMap g).length) :
    ((List.finRange n).flatMap g)[x.val * B + y.val]'hxy = (g x)[y.val]'(by rw [hB]; exact y.isLt) := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ m ih =>
    have hsplit : (List.finRange (m + 1)).flatMap g =
        g 0 ++ (List.finRange m).flatMap (fun i => g i.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    cases x using Fin.cases with
    | zero =>
      have hy : y.val < (g 0).length := by rw [hB]; exact y.isLt
      have h0 : ((List.finRange (m + 1)).flatMap g)[(0 : Fin (m + 1)).val * B + y.val]'hxy =
          (g 0 ++ (List.finRange m).flatMap (fun i => g i.succ))[y.val]'(by rw [← hsplit]; simpa using hxy) := by
        simp only [Fin.val_zero, zero_mul, zero_add, hsplit]
      exact h0.trans (List.getElem_append_left hy)
    | succ x' =>
      have hlen0 : (g 0).length = B := hB 0
      have hge : (g 0).length ≤ (x'.val + 1) * B + y.val := by
        rw [hlen0, Nat.succ_mul]; omega
      have hsub : (x'.val + 1) * B + y.val - (g 0).length = x'.val * B + y.val := by
        rw [hlen0, Nat.succ_mul]; omega
      have hxy_app : (x'.val + 1) * B + y.val < (g 0 ++ (List.finRange m).flatMap (fun i => g i.succ)).length := by
        rw [← hsplit]; simpa [Fin.val_succ] using hxy
      have hxy' : x'.val * B + y.val < ((List.finRange m).flatMap (fun i => g i.succ)).length := by
        rw [List.length_append, hlen0, Nat.succ_mul] at hxy_app
        omega
      have h0 : ((List.finRange (m + 1)).flatMap g)[x'.succ.val * B + y.val]'hxy =
          (g 0 ++ (List.finRange m).flatMap (fun i => g i.succ))[(x'.val + 1) * B + y.val]'hxy_app := by
        simp only [Fin.val_succ, hsplit]
      have h1 : (g 0 ++ (List.finRange m).flatMap (fun i => g i.succ))[(x'.val + 1) * B + y.val]'hxy_app =
          ((List.finRange m).flatMap (fun i => g i.succ))[(x'.val + 1) * B + y.val - (g 0).length]'(by omega) :=
        List.getElem_append_right hge
      have h2 : ((List.finRange m).flatMap (fun i => g i.succ))[(x'.val + 1) * B + y.val - (g 0).length]'(by omega) =
          ((List.finRange m).flatMap (fun i => g i.succ))[x'.val * B + y.val]'hxy' := by congr 1
      have h3 := ih (fun i => g i.succ) (fun i => hB i.succ) x' hxy'
      exact h0.trans (h1.trans (h2.trans h3))

/-! ## Unary reader equivalence with `AdaptiveBits.readUnary` / `readVertex` -/

theorem readUnary_spec (xs : List Bool) :
    match AdaptiveBits.readUnary xs with
    | none => readUnaryOk xs = []
    | some (n, rest) =>
      readUnaryOk xs = [true] ∧ (readUnaryVal xs).length = n ∧ readUnaryRest xs = rest := by
  induction xs with
  | nil => simp [AdaptiveBits.readUnary, readUnaryOk, leadingTrues]
  | cons b ys ih =>
    cases b with
    | false => simp [AdaptiveBits.readUnary, readUnaryOk, readUnaryVal, readUnaryRest, leadingTrues]
    | true =>
      simp only [AdaptiveBits.readUnary, readUnaryOk, readUnaryVal, readUnaryRest, leadingTrues,
        List.length_cons, List.drop_succ_cons] at ih ⊢
      cases h : AdaptiveBits.readUnary ys with
      | none =>
        rw [h] at ih
        exact ih
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [h] at ih
        rcases ih with ⟨hok, hval, hrest⟩
        exact ⟨hok, by omega, hrest⟩

theorem readVertex_spec (k n : ℕ) (v_u xs : List Bool) (hv : v_u.length = k + n) :
    match AdaptiveBits.readVertex k n xs with
    | none => boolAnd (readUnaryOk xs) (unaryLt (readUnaryVal xs) v_u) = []
    | some (v, rest) =>
      boolAnd (readUnaryOk xs) (unaryLt (readUnaryVal xs) v_u) = [true] ∧
      (readUnaryVal xs).length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val ∧
      readUnaryRest xs = rest := by
  unfold AdaptiveBits.readVertex
  have hspec := readUnary_spec xs
  cases hu : AdaptiveBits.readUnary xs with
  | none =>
    simp only [hu] at hspec
    simp [hspec, boolAnd]
  | some p =>
    rcases p with ⟨idx, ys⟩
    simp only [hu] at hspec
    rcases hspec with ⟨hok, hval, hrest⟩
    dsimp only
    by_cases hlt : idx < k + n
    · have hlt2 : idx < v_u.length := by omega
      simp [hlt, hok, unaryLt_eq, hval, hlt2, boolAnd, hrest]
    · have hlt2 : ¬ idx < v_u.length := by omega
      simp [hlt, hok, unaryLt_eq, hval, hlt2, boolAnd]

/-! ## Edge stream validation (`scanUnaryEdgesOk`) and adjacency (`edgeStreamAdjBit`) -/

private theorem scanUnaryEdgesState_eq_iterate (v_u m_u zs : List Bool) :
    scanUnaryEdgesState v_u m_u zs = (stepEdgeValid v_u)^[m_u.length] (packPair [true] zs) := by
  induction m_u with
  | nil => rfl
  | cons _ ms ih =>
    rw [scanUnaryEdgesState, ih, List.length_cons, Function.iterate_succ_apply']

private theorem stepEdgeValid_fail_iter (v_u : List Bool) (m : ℕ) :
    (stepEdgeValid v_u)^[m] (packPair [] []) = packPair [] [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [stepEdgeValid]

private theorem stepEdgeValid_of_readVertex (k n : ℕ) (v_u zs : List Bool) (hv : v_u.length = k + n) :
    match AdaptiveBits.readVertex k n zs with
    | none => unpackFst (stepEdgeValid v_u (packPair [true] zs)) = []
    | some (_, ys) =>
      match AdaptiveBits.readVertex k n ys with
      | none => unpackFst (stepEdgeValid v_u (packPair [true] zs)) = []
      | some (_, ws) => stepEdgeValid v_u (packPair [true] zs) = packPair [true] ws := by
  have hsa := readVertex_spec k n v_u zs hv
  cases ha : AdaptiveBits.readVertex k n zs with
  | none =>
    rw [ha] at hsa; dsimp only at hsa
    unfold stepEdgeValid
    simp only [unpackFst_packPair, unpackSnd_packPair, hsa]
    rfl
  | some p =>
    rcases p with ⟨a, ys⟩
    dsimp only
    rw [ha] at hsa; dsimp only at hsa
    have hsb := readVertex_spec k n v_u ys hv
    cases hb : AdaptiveBits.readVertex k n ys with
    | none =>
      rw [hb] at hsb; dsimp only at hsb
      dsimp only
      change unpackFst (stepEdgeValid v_u (packPair [true] zs)) = []
      unfold stepEdgeValid
      simp only [unpackFst_packPair, unpackSnd_packPair]
      rw [hsa.1, hsa.2.2, hsb]
      simp only [boolAnd, unpackFst_packPair]
    | some q =>
      rcases q with ⟨b, ws⟩
      rw [hb] at hsb; dsimp only at hsb
      dsimp only
      change stepEdgeValid v_u (packPair [true] zs) = packPair [true] ws
      unfold stepEdgeValid
      simp only [unpackFst_packPair, unpackSnd_packPair]
      rw [hsa.1, hsa.2.2, hsb.1, hsb.2.2]
      simp only [boolAnd]

private theorem scanUnaryEdges_iter_spec (k n : ℕ) (v_u : List Bool) (hv : v_u.length = k + n) :
    ∀ (m : ℕ) (zs : List Bool),
      match AdaptiveBits.readEdges k n m zs with
      | none => unpackFst ((stepEdgeValid v_u)^[m] (packPair [true] zs)) = []
      | some (_, rest) => (stepEdgeValid v_u)^[m] (packPair [true] zs) = packPair [true] rest := by
  intro m
  induction m with
  | zero =>
    intro zs
    simp [AdaptiveBits.readEdges]
  | succ m ih =>
    intro zs
    rw [Function.iterate_succ_apply]
    unfold AdaptiveBits.readEdges
    have hstep := stepEdgeValid_of_readVertex k n v_u zs hv
    cases ha : AdaptiveBits.readVertex k n zs with
    | none =>
      rw [ha] at hstep; dsimp only at hstep
      simp only [Option.bind_eq_bind, Option.bind_none]
      cases m with
      | zero => simpa using hstep
      | succ m' =>
        rw [Function.iterate_succ_apply]
        have hf_lem : ∀ st, unpackFst st = [] → stepEdgeValid v_u st = packPair [] [] := fun st h => by unfold stepEdgeValid; rw [h]
        have hf := hf_lem _ hstep
        rw [hf, stepEdgeValid_fail_iter]
        simp
    | some p =>
      rcases p with ⟨a, ys⟩
      rw [ha] at hstep; dsimp only at hstep
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hb : AdaptiveBits.readVertex k n ys with
      | none =>
        rw [hb] at hstep; dsimp only at hstep
        simp only [Option.bind_none]
        cases m with
        | zero => simpa using hstep
        | succ m' =>
          rw [Function.iterate_succ_apply]
          have hf_lem : ∀ st, unpackFst st = [] → stepEdgeValid v_u st = packPair [] [] := fun st h => by unfold stepEdgeValid; rw [h]
          have hf := hf_lem _ hstep
          rw [hf, stepEdgeValid_fail_iter]
          simp
      | some q =>
        rcases q with ⟨b, ws⟩
        rw [hb] at hstep; dsimp only at hstep
        simp only [Option.bind_some]
        rw [hstep]
        have ihw := ih ws
        cases he : AdaptiveBits.readEdges k n m ws with
        | none =>
          rw [he] at ihw
          simpa using ihw
        | some r =>
          rcases r with ⟨es, rest⟩
          rw [he] at ihw
          simpa using ihw

theorem scanUnaryEdgesOk_spec (k n : ℕ) (v_u m_u zs : List Bool) (hv : v_u.length = k + n) :
    match AdaptiveBits.readEdges k n m_u.length zs with
    | none => scanUnaryEdgesOk v_u m_u zs = []
    | some _ => scanUnaryEdgesOk v_u m_u zs = [true] := by
  unfold scanUnaryEdgesOk
  rw [scanUnaryEdgesState_eq_iterate]
  have h := scanUnaryEdges_iter_spec k n v_u hv m_u.length zs
  cases hr : AdaptiveBits.readEdges k n m_u.length zs with
  | none => rw [hr] at h; exact h
  | some p => rw [hr] at h; rw [h]; simp

private theorem adjScanState_eq_iterate (x_u y_u m_u zs : List Bool) :
    adjScanState x_u y_u m_u zs = (stepAdjScan x_u y_u)^[m_u.length] (packPair [] zs) := by
  induction m_u with
  | nil => rfl
  | cons _ ms ih =>
    rw [adjScanState, ih, List.length_cons, Function.iterate_succ_apply']

private theorem adjScan_iter_spec {k n : ℕ} (x_u y_u : List Bool)
    (x y : Vertex k n)
    (hx : x_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) x).val)
    (hy : y_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) y).val) :
    ∀ (m : ℕ) (zs : List Bool) (found : Bool) (es : List (EdgeListGraph.Edge k n)) (rest : List Bool),
      AdaptiveBits.readEdges k n m zs = some (es, rest) →
      unpackFst ((stepAdjScan x_u y_u)^[m] (packPair (if found then [true] else []) zs)) =
        if (found || decide ((x, y) ∈ es) || decide ((y, x) ∈ es)) then [true] else [] := by
  intro m
  induction m with
  | zero =>
    intro zs found es rest hre
    simp only [AdaptiveBits.readEdges, Option.some.injEq, Prod.mk.injEq] at hre
    rcases hre with ⟨rfl, rfl⟩
    simp [unpackFst_packPair]
  | succ m ih =>
    intro zs found es rest hre
    rw [Function.iterate_succ_apply]
    unfold AdaptiveBits.readEdges at hre
    cases ha : AdaptiveBits.readVertex k n zs with
    | none => simp [ha] at hre
    | some pa =>
      rcases pa with ⟨a, ys⟩
      simp only [ha, Option.bind_eq_bind, Option.bind_some] at hre
      cases hb : AdaptiveBits.readVertex k n ys with
      | none => simp [hb] at hre
      | some pb =>
        rcases pb with ⟨b, ws⟩
        simp only [hb, Option.bind_some] at hre
        cases hrem : AdaptiveBits.readEdges k n m ws with
        | none => simp [hrem] at hre
        | some pr =>
          rcases pr with ⟨es', rest'⟩
          simp only [hrem, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hre
          rcases hre with ⟨rfl, rfl⟩
          have hv_u := readVertex_spec k n (List.replicate (k + n) true) zs (by simp)
          rw [ha] at hv_u
          have hv_u2 := readVertex_spec k n (List.replicate (k + n) true) ys (by simp)
          rw [hb] at hv_u2
          have hax : (readUnaryVal zs).length = x_u.length ↔ a = x := by
            rw [hv_u.2.1, hx]
            constructor
            · intro h; exact finSumFinEquiv.injective (Fin.ext h)
            · intro h; rw [h]
          have hby : (readUnaryVal ys).length = y_u.length ↔ b = y := by
            rw [hv_u2.2.1, hy]
            constructor
            · intro h; exact finSumFinEquiv.injective (Fin.ext h)
            · intro h; rw [h]
          have hay : (readUnaryVal zs).length = y_u.length ↔ a = y := by
            rw [hv_u.2.1, hy]
            constructor
            · intro h; exact finSumFinEquiv.injective (Fin.ext h)
            · intro h; rw [h]
          have hbx : (readUnaryVal ys).length = x_u.length ↔ b = x := by
            rw [hv_u2.2.1, hx]
            constructor
            · intro h; exact finSumFinEquiv.injective (Fin.ext h)
            · intro h; rw [h]
          let hitB : Bool := (decide (a = x) && decide (b = y)) || (decide (a = y) && decide (b = x))
          have hstep : stepAdjScan x_u y_u (packPair (if found then [true] else []) zs) =
              packPair (if (found || hitB) then [true] else []) ws := by
            unfold stepAdjScan
            simp only [unpackFst_packPair, unpackSnd_packPair, hv_u.2.2, hv_u2.2.2,
              unaryEq_eq, hax, hby, hay, hbx]
            congr 1
            dsimp only [hitB]
            by_cases h1 : a = x <;> by_cases h2 : b = y <;>
              by_cases h3 : a = y <;> by_cases h4 : b = x <;>
              cases found <;> simp [h1, h2, h3, h4, boolOr, boolAnd] <;> split_ifs <;> rfl
          rw [hstep, ih ws (found || hitB) es' rest' hrem]
          congr 1
          have hmem1 : decide ((x, y) ∈ (a, b) :: es') = ((decide (a = x) && decide (b = y)) || decide ((x, y) ∈ es')) := by
            simp [eq_comm]
          have hmem2 : decide ((y, x) ∈ (a, b) :: es') = ((decide (a = y) && decide (b = x)) || decide ((y, x) ∈ es')) := by
            simp [eq_comm]
          rw [hmem1, hmem2]
          dsimp only [hitB]
          cases found <;> cases decide (a = x) <;> cases decide (b = y) <;>
            cases decide (a = y) <;> cases decide (b = x) <;>
            cases decide ((x, y) ∈ es') <;> cases decide ((y, x) ∈ es') <;> rfl

theorem edgeStreamAdjBit_spec {k n : ℕ} (m_u zs x_u y_u : List Bool)
    (es : List (EdgeListGraph.Edge k n)) (rest : List Bool)
    (hre : AdaptiveBits.readEdges k n m_u.length zs = some (es, rest))
    (x y : Fin (k + n)) (hx : x_u.length = x.val) (hy : y_u.length = y.val) :
    (match edgeStreamAdjBit m_u zs x_u y_u with | true :: _ => true | _ => false) =
      (⟨es⟩ : EdgeListGraph k n).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
  unfold edgeStreamAdjBit
  rw [adjScanState_eq_iterate]
  have hscan := adjScan_iter_spec x_u y_u (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)
    (by simp [hx]) (by simp [hy]) m_u.length zs false es rest hre
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hscan
  rw [hscan]
  have hxy : x_u.length = y_u.length ↔ finSumFinEquiv.symm x = finSumFinEquiv.symm y := by
    rw [hx, hy]
    constructor
    · intro h; exact congrArg finSumFinEquiv.symm (Fin.ext h)
    · intro h; exact congrArg Fin.val (finSumFinEquiv.symm.injective h)
  simp only [unaryEq_eq, hxy, EdgeListGraph.adjacent]
  by_cases heq : finSumFinEquiv.symm x = finSumFinEquiv.symm y
  · simp [heq, boolNot, boolAnd, EdgeListGraph.adjacent]
  · by_cases h1 : (finSumFinEquiv.symm x, finSumFinEquiv.symm y) ∈ es <;>
      by_cases h2 : (finSumFinEquiv.symm y, finSumFinEquiv.symm x) ∈ es <;>
      simp [heq, h1, h2, boolNot, boolAnd]

/-! ## Flat adjacency representation invariant `AdjRep` -/

def AdjRep {k n : ℕ} (G : EdgeListGraph k n) (adj : List Bool) : Prop :=
  adj.length = (k + n) * (k + n) ∧
  ∀ (x y : Fin (k + n)) (idx : List Bool),
    idx.length = x.val * (k + n) + y.val →
    nthBit adj idx = if G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) then [true] else []

private theorem adjRep_of_flatMap {k n : ℕ} (G : EdgeListGraph k n) (adj : List Bool)
    (h : adj = (List.finRange (k + n)).flatMap (fun x =>
      List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)))) :
    AdjRep G adj := by
  have hlen : adj.length = (k + n) * (k + n) := by
    rw [h]
    exact flatMap_finRange_length _ (k + n) (fun _ => List.length_ofFn)
  refine ⟨hlen, fun x y idx hidx => ?_⟩
  have hlt : idx.length < adj.length := by
    rw [hidx, hlen]
    have hx : x.val + 1 ≤ k + n := x.isLt
    have hm := Nat.mul_le_mul_right (k + n) hx
    rw [Nat.add_mul, one_mul] at hm
    omega
  rw [nthBit_eq_of_getElem adj idx hlt]
  have hget : adj[idx.length]'hlt = G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
    subst h
    have hget1 := flatMap_finRange_getElem
      (fun x : Fin (k + n) => List.ofFn (fun y : Fin (k + n) =>
        G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)))
      (fun _ => List.length_ofFn) x y (by rwa [← hidx])
    simp only [List.getElem_ofFn] at hget1
    have hget2 : ((List.finRange (k + n)).flatMap (fun x => List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))))[idx.length]'hlt = ((List.finRange (k + n)).flatMap (fun x => List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))))[x.val * (k + n) + y.val]'(by rwa [← hidx]) := by congr 1
    exact hget2.trans hget1
  rw [hget]

theorem buildAdjMatrix_rep {k n : ℕ} (v_u m_u zs : List Bool) (hv : v_u.length = k + n)
    (es : List (EdgeListGraph.Edge k n)) (rest : List Bool)
    (hre : AdaptiveBits.readEdges k n m_u.length zs = some (es, rest)) :
    AdjRep (⟨es⟩ : EdgeListGraph k n) (buildAdjMatrix v_u m_u zs) := by
  let G : EdgeListGraph k n := ⟨es⟩
  apply adjRep_of_flatMap G
  unfold buildAdjMatrix
  rw [concatRows_eq_flatMap _ (fun xi =>
    if hx : xi < k + n then
      List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm ⟨xi, hx⟩) (finSumFinEquiv.symm y))
    else [])]
  · rw [hv]
    congr 1
    funext x
    rw [dif_pos x.isLt]
  · intro u hu
    have hx : u.length < k + n := by omega
    rw [dif_pos hx]
    rw [buildRow_eq_ofFn _ (fun yi =>
      if hy : yi < k + n then G.adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨yi, hy⟩)
      else false)]
    · apply List.ext_getElem
      · simp [hv]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, dif_pos (by simp [hv] at hi1; exact hi1)]
    · intro w hw
      have hy : w.length < k + n := by omega
      rw [dif_pos hy]
      exact edgeStreamAdjBit_spec m_u zs u w es rest hre ⟨u.length, hx⟩ ⟨w.length, hy⟩ rfl rfl

/-! ## Leaf-flip step and loop equivalence -/

private theorem finSumFinEquiv_symm_eq {k n : ℕ} (i : Fin (k + n)) :
    (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm i =
      if h : i.val < k then Sum.inl ⟨i.val, h⟩
      else Sum.inr ⟨i.val - k, by omega⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  split_ifs with h
  · apply Fin.ext; simp [finSumFinEquiv_apply_left]
  · apply Fin.ext; simp [finSumFinEquiv_apply_right]; omega

private theorem lr_inl_self {k n : ℕ} (t : Fin k) :
    leafRelabel (n := n) t (Sum.inl t) = none := by
  simp only [leafRelabel, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.sumCongr_apply,
    Sum.map_inr, finSuccEquiv_zero]
  rfl

private theorem lr_inl_ne {k n : ℕ} {t s : Fin k} (hs : s ≠ t) :
    leafRelabel (n := n) t (Sum.inl s) = some (Sum.inl s) := by
  have hswap : Equiv.swap (Sum.inl t) (Sum.inr (0 : Fin (n + 1))) (Sum.inl s) =
      Sum.inl s := Equiv.swap_apply_of_ne_of_ne (by simp [hs]) (by simp)
  simp only [leafRelabel, Equiv.trans_apply, hswap, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
  rfl

private theorem lr_inr_zero {k n : ℕ} (t : Fin k) :
    leafRelabel (n := n) t (Sum.inr 0) = some (Sum.inl t) := by
  simp only [leafRelabel, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.refl_apply]
  rfl

private theorem lr_inr_succ {k n : ℕ} (t : Fin k) (i : Fin n) :
    leafRelabel t (Sum.inr i.succ) = some (Sum.inr i) := by
  have hswap : Equiv.swap (Sum.inl t) (Sum.inr (0 : Fin (n + 1))) (Sum.inr i.succ) = Sum.inr i.succ :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp only [leafRelabel, Equiv.trans_apply, hswap, Equiv.sumCongr_apply, Sum.map_inr, finSuccEquiv_succ]
  rfl

private theorem leafAdjBit_spec {k n : ℕ} (G : EdgeListGraph k n) (adj : List Bool)
    (hrep : AdjRep G adj) (k_u n_u t_u x_u y_u : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (t : Fin k) (ht : t_u.length = t.val)
    (x y : Fin (k + (n + 1))) (hx : x_u.length = x.val) (hy : y_u.length = y.val) :
    (match leafAdjBit k_u n_u t_u adj x_u y_u with | true :: _ => true | _ => false) =
      (flipEdgeList G t).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
  have hflip : (flipEdgeList G t).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) =
      match leafRelabel t (finSumFinEquiv.symm x), leafRelabel t (finSumFinEquiv.symm y) with
      | some vx, some vy => G.adjacent vx vy
      | none, some vy => decide (vy = Sum.inl t)
      | some vx, none => decide (vx = Sum.inl t)
      | none, none => false := by
    apply Bool.eq_iff_iff.mpr
    rw [EdgeListGraph.adjacent_eq_true, flipEdgeList_toGraph, flipTerminal_adj_cases]
    cases leafRelabel t (finSumFinEquiv.symm x) <;>
      cases leafRelabel t (finSumFinEquiv.symm y) <;>
      simp [EdgeListGraph.adjacent_eq_true]
  rw [hflip]
  have hmap : ∀ (z_u : List Bool) (z : Fin (k + (n + 1))), z_u.length = z.val →
      match leafRelabel t (finSumFinEquiv.symm z) with
      | none => z_u.length = t_u.length
      | some v =>
        z_u.length ≠ t_u.length ∧
        (match unaryEq z_u k_u with
         | true :: _ => t_u
         | _ => match unaryLt k_u z_u with | true :: _ => z_u.tail | _ => z_u).length =
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val := by
    intro z_u z hz
    rw [finSumFinEquiv_symm_eq]
    by_cases hzk : z.val < k
    · rw [dif_pos hzk]
      by_cases hzt : z.val = t.val
      · have hteq : (⟨z.val, hzk⟩ : Fin k) = t := Fin.ext hzt
        rw [hteq, lr_inl_self]
        omega
      · have hne : (⟨z.val, hzk⟩ : Fin k) ≠ t := fun h => hzt (congrArg Fin.val h)
        rw [lr_inl_ne hne]
        refine ⟨by omega, ?_⟩
        have hneq : z.val ≠ k := by omega
        have hnlt : ¬ k < z.val := by omega
        simp [unaryEq_eq, unaryLt_eq, hz, hk, hneq, hnlt, finSumFinEquiv_apply_left]
    · rw [dif_neg hzk]
      by_cases hz0 : z.val - k = 0
      · have h0 : (⟨z.val - k, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hz0
        rw [h0, lr_inr_zero]
        refine ⟨by omega, ?_⟩
        have heq : z_u.length = k_u.length := by omega
        simp [unaryEq_eq, heq, finSumFinEquiv_apply_left, ht]
      · have hpos : ∃ j : Fin n, (⟨z.val - k, by omega⟩ : Fin (n + 1)) = j.succ :=
          ⟨⟨z.val - k - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        rcases hpos with ⟨j, hj⟩
        rw [hj, lr_inr_succ]
        refine ⟨by omega, ?_⟩
        have hneq : z.val ≠ k := by omega
        have hlt : k < z.val := by omega
        have hjval : j.val = z.val - k - 1 := by
          have := congrArg Fin.val hj
          simp at this
          omega
        simp [unaryEq_eq, unaryLt_eq, hz, hk, hneq, hlt, finSumFinEquiv_apply_right, List.length_tail, hjval]
        omega
  have hmx := hmap x_u x hx
  have hmy := hmap y_u y hy
  unfold leafAdjBit
  dsimp only
  cases hrx : leafRelabel t (finSumFinEquiv.symm x) with
  | none =>
    rw [hrx] at hmx; dsimp only at hmx
    have hxt : unaryEq x_u t_u = [true] := by rw [unaryEq_eq, if_pos hmx]
    cases hry : leafRelabel t (finSumFinEquiv.symm y) with
    | none =>
      rw [hry] at hmy; dsimp only at hmy
      have hyt : unaryEq y_u t_u = [true] := by rw [unaryEq_eq, if_pos hmy]
      simp [hxt, hyt]
    | some vy =>
      rw [hry] at hmy; dsimp only at hmy
      have hyt : unaryEq y_u t_u = [] := by rw [unaryEq_eq, if_neg hmy.1]
      rw [hxt, hyt]
      dsimp only
      change (match unaryEq (match unaryEq y_u k_u with | true :: _ => t_u | _ => match unaryLt k_u y_u with | true :: _ => y_u.tail | _ => y_u) t_u with | true :: _ => true | _ => false) = _
      rw [unaryEq_eq, hmy.2, ht]
      have heq_t : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) vy).val = t.val ↔ vy = Sum.inl t := by
        constructor
        · intro h
          apply finSumFinEquiv.injective
          apply Fin.ext
          simpa [finSumFinEquiv_apply_left] using h
        · intro h; rw [h]; simp [finSumFinEquiv_apply_left]
      by_cases hv : vy = Sum.inl t
      · simp [heq_t.mpr hv, hv]
      · simp [mt heq_t.mp hv, hv]
  | some vx =>
    rw [hrx] at hmx; dsimp only at hmx
    have hxt : unaryEq x_u t_u = [] := by rw [unaryEq_eq, if_neg hmx.1]
    cases hry : leafRelabel t (finSumFinEquiv.symm y) with
    | none =>
      rw [hry] at hmy; dsimp only at hmy
      have hyt : unaryEq y_u t_u = [true] := by rw [unaryEq_eq, if_pos hmy]
      rw [hxt, hyt]
      dsimp only
      change (match unaryEq (match unaryEq x_u k_u with | true :: _ => t_u | _ => match unaryLt k_u x_u with | true :: _ => x_u.tail | _ => x_u) t_u with | true :: _ => true | _ => false) = _
      rw [unaryEq_eq, hmx.2, ht]
      have heq_t : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) vx).val = t.val ↔ vx = Sum.inl t := by
        constructor
        · intro h
          apply finSumFinEquiv.injective
          apply Fin.ext
          simpa [finSumFinEquiv_apply_left] using h
        · intro h; rw [h]; simp [finSumFinEquiv_apply_left]
      by_cases hv : vx = Sum.inl t
      · simp [heq_t.mpr hv, hv]
      · simp [mt heq_t.mp hv, hv]
    | some vy =>
      rw [hry] at hmy; dsimp only at hmy
      have hyt : unaryEq y_u t_u = [] := by rw [unaryEq_eq, if_neg hmy.1]
      rw [hxt, hyt]
      dsimp only
      have hidx : (List.replicate
          ((match unaryEq x_u k_u with | true :: _ => t_u | _ => match unaryLt k_u x_u with | true :: _ => x_u.tail | _ => x_u).length *
            (k_u ++ n_u).length) true ++
          (match unaryEq y_u k_u with | true :: _ => t_u | _ => match unaryLt k_u y_u with | true :: _ => y_u.tail | _ => y_u)).length =
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) vx).val * (k + n) +
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) vy).val := by
        simp only [List.length_append, List.length_replicate, hmx.2, hmy.2, hk, hn]
      have hnb := hrep.2 (finSumFinEquiv vx) (finSumFinEquiv vy) _ hidx
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hnb
      change (match nthBit adj (List.replicate ((match unaryEq x_u k_u with | true :: _ => t_u | _ => match unaryLt k_u x_u with | true :: _ => x_u.tail | _ => x_u).length * (k_u ++ n_u).length) true ++ (match unaryEq y_u k_u with | true :: _ => t_u | _ => match unaryLt k_u y_u with | true :: _ => y_u.tail | _ => y_u)) with | true :: _ => true | _ => false) = _
      rw [hnb]
      cases G.adjacent vx vy <;> rfl

theorem flipAdjStep_rep {k n : ℕ} (G : EdgeListGraph k n) (k_u t_u st : List Bool)
    (hrep : AdjRep G (unpackSnd st)) (hk : k_u.length = k) (hn : (unpackFst st).length = n)
    (t : Fin k) (ht : t_u.length = t.val) :
    (unpackFst (flipAdjStep k_u t_u st)).length = n + 1 ∧
    AdjRep (flipEdgeList G t) (unpackSnd (flipAdjStep k_u t_u st)) := by
  refine ⟨by simp [flipAdjStep, hn], ?_⟩
  simp only [flipAdjStep, unpackSnd_packPair]
  apply adjRep_of_flatMap (flipEdgeList G t)
  have hv_len : (true :: (k_u ++ unpackFst st)).length = k + (n + 1) := by
    simp [hk, hn]; omega
  rw [concatRows_eq_flatMap _ (fun xi =>
    if hx : xi < k + (n + 1) then
      List.ofFn (fun y : Fin (k + (n + 1)) =>
        (flipEdgeList G t).adjacent (finSumFinEquiv.symm ⟨xi, hx⟩) (finSumFinEquiv.symm y))
    else [])]
  · rw [hv_len]
    congr 1
    funext x
    rw [dif_pos x.isLt]
  · intro u hu
    have hx : u.length < k + (n + 1) := by omega
    rw [dif_pos hx]
    rw [buildRow_eq_ofFn _ (fun yi =>
      if hy : yi < k + (n + 1) then
        (flipEdgeList G t).adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨yi, hy⟩)
      else false)]
    · apply List.ext_getElem
      · simp [hv_len]
      · intro i hi1 hi2
        have hi' : i < k + (n + 1) := by simp [hv_len] at hi1; omega
        simp only [List.getElem_ofFn, dif_pos hi']
    · intro w hw
      have hy : w.length < k + (n + 1) := by omega
      rw [dif_pos hy]
      exact leafAdjBit_spec G (unpackSnd st) hrep k_u (unpackFst st) t_u u w hk hn t ht ⟨u.length, hx⟩ ⟨w.length, hy⟩ rfl rfl

private theorem sort_filter_step {k : ℕ} (Y : Finset (Fin k)) (m : ℕ) (hm : m < k) :
    let t : Fin k := ⟨k - 1 - m, by omega⟩
    (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - (m + 1) ≤ x.val) =
      if t ∈ Y then t :: (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - m ≤ x.val)
      else (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - m ≤ x.val) := by
  intro t
  have hnodup : ((Y.sort (· ≤ ·)).filter (fun x : Fin k => k - (m + 1) ≤ x.val)).Nodup :=
    (Y.sort_nodup (· ≤ ·)).filter _
  have hsorted : ((Y.sort (· ≤ ·)).filter (fun x : Fin k => k - (m + 1) ≤ x.val)).Pairwise (· < ·) := by
    have hs := Y.pairwise_sort (· ≤ ·)
    have hnd := Y.sort_nodup (· ≤ ·)
    have hlt : (Y.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hs.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    exact hlt.filter _
  by_cases htY : t ∈ Y
  · rw [if_pos htY]
    have hsortedR : (t :: (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - m ≤ x.val)).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq] at hx
        exact Fin.lt_def.mpr (by dsimp [t]; omega)
      · have hs := Y.pairwise_sort (· ≤ ·)
        have hnd := Y.sort_nodup (· ≤ ·)
        exact ((hs.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)).filter _
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hsorted.imp le_of_lt) (hsortedR.imp le_of_lt)
    · rw [List.perm_ext_iff_of_nodup hnodup]
      · intro x
        simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ⟨hxY, hge⟩
          by_cases hxt : x = t
          · left; exact hxt
          · right; refine ⟨hxY, ?_⟩
            have hne : x.val ≠ k - 1 - m := fun h => hxt (Fin.ext h)
            omega
        · rintro (rfl | ⟨hxY, hge⟩)
          · exact ⟨htY, by dsimp [t]; omega⟩
          · exact ⟨hxY, by omega⟩
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, (Y.sort_nodup (· ≤ ·)).filter _⟩
        simp only [List.mem_filter, decide_eq_true_eq] at hmem
        dsimp [t] at hmem
        omega

  · rw [if_neg htY]
    apply List.filter_congr
    intro x hx
    rw [Finset.mem_sort] at hx
    have hne : x.val ≠ k - 1 - m := fun h => htY (by convert hx; exact Fin.ext h.symm)
    simp only [decide_eq_decide]
    omega

theorem flipAdjLoop_rep {k n : ℕ} (G : EdgeListGraph k n) (adj0 k_u n_u flipBits cl : List Bool)
    (hrep : AdjRep G adj0) (hk : k_u.length = k) (hn : n_u.length = n) (hcl : cl.length ≤ k) :
    let Y := BitProgram.decodeFlipSet k flipBits
    let ts := (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - cl.length ≤ x.val)
    let st := flipAdjLoop k_u flipBits (packPair n_u adj0) cl
    (unpackFst st).length = n + ts.length ∧
    AdjRep (flipEdgeListLabels G ts) (unpackSnd st) := by
  induction cl with
  | nil =>
    dsimp only [flipAdjLoop, List.length_nil, Nat.sub_zero]
    have hnil : ((BitProgram.decodeFlipSet k flipBits).sort (· ≤ ·)).filter
        (fun x : Fin k => k ≤ x.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      simp [Nat.not_le.mpr x.isLt]
    rw [hnil]
    simpa [flipEdgeListLabels, hn] using hrep
  | cons _ cs ih =>
    have hcs : cs.length < k := by simp only [List.length_cons] at hcl; omega
    obtain ⟨ih_n, ih_adj⟩ := ih (Nat.le_of_lt hcs)
    let Y := BitProgram.decodeFlipSet k flipBits
    let ts := (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - cs.length ≤ x.val)
    let ts' := (Y.sort (· ≤ ·)).filter (fun x : Fin k => k - (cs.length + 1) ≤ x.val)
    let t : Fin k := ⟨k - 1 - cs.length, by omega⟩
    have hstep_ts : ts' = if t ∈ Y then t :: ts else ts := sort_filter_step Y cs.length hcs
    have ht_len : (k_u.drop (cs.length + 1)).length = t.val := by
      simp [List.length_drop, hk, t]; omega
    have hbit : nthBit flipBits (k_u.drop (cs.length + 1)) = if t ∈ Y then [true] else [] := by
      rw [nthBit_eq_getElem?, ht_len]
      have hmem : t ∈ Y ↔ flipBits[t.val]?.getD false = true := by
        simp [Y, BitProgram.decodeFlipSet]
      by_cases htY : t ∈ Y
      · rw [if_pos htY, hmem.mp htY, if_pos rfl]
      · rw [if_neg htY]
        have hf : flipBits[t.val]?.getD false = false := by
          cases h : flipBits[t.val]?.getD false
          · rfl
          · exact absurd (hmem.mpr h) htY
        rw [hf]; rfl
    dsimp only [flipAdjLoop, List.length_cons]
    rw [hbit]
    by_cases htY : t ∈ Y
    · rw [if_pos htY]
      dsimp only
      have hstep := flipAdjStep_rep (flipEdgeListLabels G ts) k_u (k_u.drop (cs.length + 1))
        (flipAdjLoop k_u flipBits (packPair n_u adj0) cs) ih_adj hk ih_n t ht_len
      have hts_eq : ts' = t :: ts := by rw [hstep_ts, if_pos htY]
      change (unpackFst (flipAdjStep k_u (k_u.drop (cs.length + 1)) (flipAdjLoop k_u flipBits (packPair n_u adj0) cs))).length =
          n + ts'.length ∧
        AdjRep (flipEdgeListLabels G ts')
          (unpackSnd (flipAdjStep k_u (k_u.drop (cs.length + 1)) (flipAdjLoop k_u flipBits (packPair n_u adj0) cs)))
      rw [hts_eq]
      exact hstep
    · rw [if_neg htY]
      have hts_eq : ts' = ts := by rw [hstep_ts, if_neg htY]
      change (unpackFst (flipAdjLoop k_u flipBits (packPair n_u adj0) cs)).length = n + ts'.length ∧
        AdjRep (flipEdgeListLabels G ts') (unpackSnd (flipAdjLoop k_u flipBits (packPair n_u adj0) cs))
      rw [hts_eq]
      exact ⟨ih_n, ih_adj⟩

/-! ## Canonical serialization equivalence (`serializeAdjGraph`) -/

private theorem vertices_eq_ofFn (k n : ℕ) :
    EdgeListGraph.vertices k n = List.ofFn (fun i : Fin (k + n) => (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm i) := by
  apply List.ext_getElem
  · simp [EdgeListGraph.vertices]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, EdgeListGraph.vertices]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn]
      rw [finSumFinEquiv_symm_eq, dif_pos hik]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      rw [finSumFinEquiv_symm_eq, dif_neg hik]

private theorem encodeUnaryNatBits_eq_encodeBinaryNat (u : List Bool) :
    encodeUnaryNatBits u = encodeBinaryNat u.length := by
  unfold encodeUnaryNatBits encodeBinaryNat
  rw [encodeNatUnary_eq]

private theorem countTrue_adjRep {k n : ℕ} (G : EdgeListGraph k n) (adj : List Bool)
    (hrep : AdjRep G adj) :
    (countTrue adj).length = (canonicalInput G).edges.length := by
  rw [countTrue_length]
  have hadj : adj = (List.finRange (k + n)).flatMap (fun x =>
      List.ofFn (fun y : Fin (k + n) => G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))) := by
    apply List.ext_getElem
    · rw [hrep.1, flatMap_finRange_length _ (k + n) (fun _ => List.length_ofFn)]
    · intro i hi1 hi2
      have hkn_pos : 0 < k + n := by
        by_contra h0; push_neg at h0
        have hkn0 : k + n = 0 := Nat.le_zero.mp h0
        rw [hrep.1, hkn0] at hi1; omega
      let x : Fin (k + n) := ⟨i / (k + n), by
        rw [hrep.1] at hi1; exact Nat.div_lt_of_lt_mul hi1⟩
      let y : Fin (k + n) := ⟨i % (k + n), Nat.mod_lt i hkn_pos⟩
      have hxy : x.val * (k + n) + y.val = i := by
        dsimp [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod i (k + n)
      have hnb1 := nthBit_eq_of_getElem adj (List.replicate i true) (by simp [hi1])
      have hnb2 := hrep.2 x y (List.replicate i true) (by simp [hxy])
      have hget : adj[i]'hi1 = G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
        simp only [List.length_replicate] at hnb1
        rw [hnb1] at hnb2
        cases h1 : adj[i]'hi1 <;> cases h2 : G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) <;>
          simp [h1, h2] at hnb2 ⊢
      rw [hget]
      have hget2 := flatMap_finRange_getElem
        (fun x : Fin (k + n) => List.ofFn (fun y : Fin (k + n) =>
          G.adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y)))
        (fun _ => List.length_ofFn) x y (by rwa [hxy])
      simp only [List.getElem_ofFn] at hget2
      convert hget2.symm using 1
      congr 1; exact hxy.symm
  rw [hadj]
  unfold canonicalInput fromAdjacency EdgeListGraph.edgeCandidates
  rw [vertices_eq_ofFn, List.ofFn_eq_map]
  simp only [List.flatMap_map, List.map_map, Function.comp_def]
  have hcount_flat : ∀ (l : List (Fin (k + n))) (f : Fin (k + n) → List Bool),
      (l.flatMap f).count true = (l.map (fun x => (f x).count true)).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a as ih => simp [List.count_append, ih]
  have hlen_filter_flat : ∀ (l : List (Fin (k + n)))
      (f : Fin (k + n) → List (EdgeListGraph.Edge k n)) (p : EdgeListGraph.Edge k n → Bool),
      ((l.flatMap f).filter p).length = (l.map (fun x => ((f x).filter p).length)).sum := by
    intro l f p
    induction l with
    | nil => simp
    | cons a as ih => simp [List.filter_append, ih]
  rw [hcount_flat, hlen_filter_flat]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.ofFn_eq_map, List.count_eq_length_filter]
  simp only [List.filter_map, List.length_map, Function.comp_def]
  congr 1
  apply List.filter_congr
  intro y _
  simp

theorem serializeAdjGraph_eq {k n : ℕ} (G : EdgeListGraph k n) (adj k_u n_u : List Bool)
    (hrep : AdjRep G adj) (hk : k_u.length = k) (hn : n_u.length = n) :
    serializeAdjGraph k_u n_u adj = encodeGraphOutput (some ⟨n, canonicalInput G⟩) := by
  unfold serializeAdjGraph encodeGraphOutput encodeBinaryGraph
  dsimp only
  rw [encodeUnaryNatBits_eq_encodeBinaryNat, encodeUnaryNatBits_eq_encodeBinaryNat,
    encodeUnaryNatBits_eq_encodeBinaryNat, hk, hn, countTrue_adjRep G adj hrep]
  congr 1
  simp only [List.append_assoc]
  congr 3
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  rw [concatRows_eq_flatMap _ (fun xi =>
    if hx : xi < k + n then
      (List.finRange (k + n)).flatMap (fun y =>
        if G.adjacent (finSumFinEquiv.symm ⟨xi, hx⟩) (finSumFinEquiv.symm y) then
          encodeBinaryVertex (finSumFinEquiv.symm ⟨xi, hx⟩) ++
            encodeBinaryVertex (finSumFinEquiv.symm y)
        else [])
    else [])]
  · rw [hv]
    unfold canonicalInput fromAdjacency EdgeListGraph.edgeCandidates
    rw [vertices_eq_ofFn, List.ofFn_eq_map]
    simp only [List.flatMap_map, List.map_map, Function.comp_def, List.filter_flatMap,
      List.flatMap_assoc]
    congr 1
    funext x
    rw [dif_pos x.isLt]
    rw [List.filter_map, List.flatMap_map]
    have hfm : ∀ (l : List (Fin (k + n))) (p : Fin (k + n) → Bool) (f : Fin (k + n) → List Bool),
        (l.filter p).flatMap f = l.flatMap (fun y => if p y then f y else []) := by
      intro l p f
      induction l with
      | nil => rfl
      | cons a as ih =>
        cases hp : p a <;> simp [List.filter_cons, hp, ih]
    rw [hfm]
    rfl
  · intro u hu
    have hx : u.length < k + n := by omega
    rw [dif_pos hx]
    rw [concatRows_eq_flatMap _ (fun yi =>
      if hy : yi < k + n then
        if G.adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨yi, hy⟩) then
          encodeBinaryVertex (finSumFinEquiv.symm ⟨u.length, hx⟩) ++
            encodeBinaryVertex (finSumFinEquiv.symm ⟨yi, hy⟩)
        else []
      else [])]
    · rw [hv]
      congr 1
      funext y
      rw [dif_pos y.isLt]
    · intro w hw
      have hy : w.length < k + n := by omega
      rw [dif_pos hy]
      have hnb := hrep.2 ⟨u.length, hx⟩ ⟨w.length, hy⟩
        (List.replicate (u.length * (k_u ++ n_u).length) true ++ w) (by simp [hv])
      rw [hnb]
      cases G.adjacent (finSumFinEquiv.symm ⟨u.length, hx⟩) (finSumFinEquiv.symm ⟨w.length, hy⟩) with
      | false => rfl
      | true =>
        simp only [encodeUnaryNatBits_eq_encodeBinaryNat, encodeBinaryVertex,
          Equiv.apply_symm_apply, ↓reduceIte]

/-! ## Count of flip bits and `outputBoundBits` length -/

private theorem countTrue_take_decodeFlipSet (k : ℕ) (flipBits : List Bool) :
    (countTrue (flipBits.take k)).length = (BitProgram.decodeFlipSet k flipBits).card := by
  rw [countTrue_length]
  have hcard : (BitProgram.decodeFlipSet k flipBits).card =
      ((List.finRange k).filter (fun i : Fin k => flipBits[i.val]?.getD false)).length := by
    unfold BitProgram.decodeFlipSet
    rw [← Finset.length_toList]
    have hnodup : ((List.finRange k).filter (fun i : Fin k => flipBits[i.val]?.getD false)).Nodup :=
      (List.nodup_finRange k).filter _
    apply List.Perm.length_eq
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup]
    intro x
    simp [List.mem_finRange]
  rw [hcard]
  have htake : flipBits.take k =
      ((List.finRange (min k flipBits.length)).map (fun i => flipBits[i.val]'(by omega))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [List.getElem_take]
  have hcount_lt : (flipBits.take k).count true =
      ((List.finRange (min k flipBits.length)).filter (fun i => flipBits[i.val]'(by omega))).length := by
    rw [htake, List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1; apply List.filter_congr; intro i _; simp
  rw [hcount_lt]
  have hsplit : (List.finRange k).filter (fun i : Fin k => flipBits[i.val]?.getD false) =
      ((List.finRange (min k flipBits.length)).filter (fun i => flipBits[i.val]'(by omega))).map
        (fun i => ⟨i.val, by omega⟩) := by
    have h1 : ∀ (l : List (Fin k)),
        l.filter (fun i : Fin k => flipBits[i.val]?.getD false) =
        (l.filter (fun i : Fin k => decide (i.val < flipBits.length))).filter
          (fun i : Fin k => flipBits[i.val]?.getD false) := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        by_cases hlt : a.val < flipBits.length
        · simp [List.filter_cons, hlt, ih]
        · have hge : flipBits.length ≤ a.val := Nat.le_of_not_lt hlt
          simp [List.filter_cons, hlt, List.getElem?_eq_none hge, ih]
    rw [h1]
    have hprefix : (List.finRange k).filter (fun i : Fin k => decide (i.val < flipBits.length)) =
        (List.finRange (min k flipBits.length)).map (fun i => ⟨i.val, by omega⟩) := by
      have hperm : ((List.finRange k).filter (fun i : Fin k => decide (i.val < flipBits.length))).Perm
          ((List.finRange (min k flipBits.length)).map (fun i => (⟨i.val, by omega⟩ : Fin k))) := by
        have hnd2 : ((List.finRange (min k flipBits.length)).map (fun i => (⟨i.val, by omega⟩ : Fin k))).Nodup :=
          (List.nodup_finRange _).map (fun a b h => Fin.ext (Fin.mk.inj h))
        rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange k).filter _) hnd2]
        intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
        constructor
        · intro hx; exact ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨y, rfl⟩; exact Nat.lt_of_lt_of_le y.isLt (min_le_right _ _)
      have hpw2 : ((List.finRange (min k flipBits.length)).map (fun i => (⟨i.val, by omega⟩ : Fin k))).Pairwise (· ≤ ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange _).imp (fun h => le_of_lt (Fin.lt_def.mpr h))
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (((List.pairwise_lt_finRange k).filter _).imp le_of_lt) hpw2
    rw [hprefix, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    have hi : i.val < flipBits.length := by omega
    simp [List.getElem?_eq_getElem hi]
  rw [hsplit, List.length_map]

private theorem outputBoundBits_length (k_u : List Bool) :
    (outputBoundBits k_u).length = outputBound k_u.length := by
  cases k_u with
  | nil => simp [outputBoundBits, outputBound]
  | cons _ _ => simp [outputBoundBits, outputBound]

private theorem emptyFamily_checkedOutput (k : ℕ) :
    checkedOutput (some (emptyFamilyGraph k)) = some (emptyFamilyGraph k) := by
  have hle : k + 1 ≤ outputBound k := by
    cases k with
    | zero => simp [outputBound]
    | succ m =>
      unfold outputBound
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      omega
  simp only [checkedOutput, capResult, Option.bind_some, emptyFamilyGraph, hle, ↓reduceIte, canonicalSized]
  congr 1
  ext
  · rfl
  · simp [canonicalInput, fromAdjacency, EdgeListGraph.adjacent]

/-! ## Complete pointwise equivalence `restoreBitStageImpl = restoreBitStage` -/

theorem restoreBitStageImpl_eq (s : List Bool) :
    restoreBitStageImpl s = BitProgram.restoreBitStage s := by
  cases s with
  | nil => rfl
  | cons b1 rest =>
    cases b1 with
    | false => rfl
    | true =>
      cases rest with
      | nil => rfl
      | cons b2 rest2 =>
        cases b2 with
        | false =>
          unfold restoreBitStageImpl BitProgram.restoreBitStage
          dsimp only
          rw [emptyFamily_checkedOutput, encodeGraphOutput, encodeBinaryGraph]
          simp only [emptyFamilyGraph, List.flatMap_nil, List.append_nil,
            encodeUnaryNatBits_eq_encodeBinaryNat, List.length_singleton, List.length_nil]
        | true =>
          unfold restoreBitStageImpl BitProgram.restoreBitStage
          dsimp only
          generalize hk_u : unpackFst rest2 = k_u
          generalize hfl : unpackFst (unpackSnd rest2) = flipBits
          generalize hfs : unpackSnd (unpackSnd rest2) = finalState
          let k := k_u.length
          let Y := BitProgram.decodeFlipSet k flipBits
          cases finalState with
          | nil => rfl
          | cons b3 xs =>
            cases b3 with
            | false => rfl
            | true =>
              dsimp only [AdaptiveBits.decodeState]
              have hru1 := readUnary_spec xs
              cases hu1 : AdaptiveBits.readUnary xs with
              | none =>
                rw [hu1] at hru1; dsimp only at hru1
                simp [hru1, boolAnd]
              | some p1 =>
                rcases p1 with ⟨n, ys⟩
                rw [hu1] at hru1; dsimp only at hru1
                rcases hru1 with ⟨hok1, hn_len, hrest1⟩
                simp only [Option.bind_eq_bind, Option.bind_some]
                have hru2 := readUnary_spec ys
                cases hu2 : AdaptiveBits.readUnary ys with
                | none =>
                  rw [hu2] at hru2; dsimp only at hru2
                  simp [hok1, hrest1, hru2, boolAnd]
                | some p2 =>
                  rcases p2 with ⟨m, zs⟩
                  rw [hu2] at hru2; dsimp only at hru2
                  rcases hru2 with ⟨hok2, hm_len, hrest2⟩
                  simp only [Option.bind_some]
                  have hv_len : (k_u ++ readUnaryVal xs).length = k + n := by
                    simp [k, hn_len]
                  have hscan := scanUnaryEdgesOk_spec k n (k_u ++ readUnaryVal xs) (readUnaryVal ys) zs hv_len
                  rw [hm_len] at hscan
                  cases hre : AdaptiveBits.readEdges k n m zs with
                  | none =>
                    rw [hre] at hscan; dsimp only at hscan
                    simp [hok1, hok2, hrest1, hrest2, hscan, boolAnd]
                  | some pe =>
                    rcases pe with ⟨es, rest⟩
                    rw [hre] at hscan
                    simp only [hok1, hok2, hrest1, hrest2, hscan, boolAnd]
                    have hcard : (countTrue (flipBits.take k)).length = Y.card :=
                      countTrue_take_decodeFlipSet k flipBits
                    have hsort_len : (Y.sort (· ≤ ·)).length = Y.card := Finset.length_sort _
                    have hbound_len : (k_u ++ readUnaryVal xs ++ countTrue (flipBits.take k)).length =
                        k + (n + (Y.sort (· ≤ ·)).length) := by
                      simp [k, hn_len, hcard, hsort_len]; try omega
                    have hob_len : (outputBoundBits k_u).length = outputBound k :=
                      outputBoundBits_length k_u
                    rw [unaryLe_eq, hbound_len, hob_len]
                    by_cases hle : k + (n + (Y.sort (· ≤ ·)).length) ≤ outputBound k
                    · rw [if_pos hle]
                      simp only [Option.map_some, restoreEdges, checkedOutput, capResult, Option.bind_some]
                      rw [if_pos hle]
                      dsimp only [canonicalSized]
                      have hadj0 : AdjRep (⟨es⟩ : EdgeListGraph k n) (buildAdjMatrix (k_u ++ readUnaryVal xs) (readUnaryVal ys) zs) := by
                        apply buildAdjMatrix_rep _ _ _ hv_len es rest
                        rwa [hm_len]
                      have hloop := flipAdjLoop_rep (⟨es⟩ : EdgeListGraph k n)
                        (buildAdjMatrix (k_u ++ readUnaryVal xs) (readUnaryVal ys) zs)
                        k_u (readUnaryVal xs) flipBits k_u hadj0 rfl hn_len le_rfl
                      have hfilt : ((BitProgram.decodeFlipSet k flipBits).sort (· ≤ ·)).filter
                          (fun x : Fin k => k - k_u.length ≤ x.val) = Y.sort (· ≤ ·) := by
                        simp [k, Y]
                      rcases hloop with ⟨hloop1, hloop2⟩
                      rw [hfilt] at hloop1 hloop2
                      exact serializeAdjGraph_eq (flipEdgeListLabels ⟨es⟩ (Y.sort (· ≤ ·))) (unpackSnd _) k_u (unpackFst _) hloop2 rfl hloop1
                    · rw [if_neg hle]
                      simp only [Option.map_some, restoreEdges, checkedOutput, capResult, Option.bind_some]
                      rw [if_neg hle]
                      rfl

/-- `BitProgram.restoreBitStage` is in `BitPoly`. -/
theorem restoreBitStage_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => BitProgram.restoreBitStage (v 0)) :=
  restoreBitStageImpl_bitPoly.of_eq fun v => restoreBitStageImpl_eq (v 0)

/-- Assembly of `RandomizedEndpoint` from `BitPoly` realizations of initialization and the step loop. -/
theorem randomizedEndpoint_of_two_stages
    (hinit : BitPoly (fun v : Fin 1 → List Bool => BitProgram.initBitStage (v 0)))
    (hstep : BitPoly AdaptiveBits.stepWords) :
    RandomizedEndpoint :=
  BitProgram.randomizedEndpoint_of_three_stages hinit hstep restoreBitStage_bitPoly

end RandomizedRestoration
end MMN.RandomizedQuartic

