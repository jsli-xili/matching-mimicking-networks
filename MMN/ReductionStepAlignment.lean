/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.WeightRecoveryAlignment
import MMN.CloneMarkingEncoding

/-!
# Correctness of the bitstring reduction step

The compiled step agrees with `AdaptiveBits.stepWords`.
-/

namespace MMN.RandomizedQuartic
namespace ReductionStepAlignment

open scoped BigOperators
open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding CertificateProfileAlignment
open CertificateProfileSearchAlignment WeightRecoveryAlignment TightCutSemanticAlignment
open CloneResponseEncoding CloneMarkingEncoding

/-! ## 1. Basic Helpers -/

private def unaryNat' (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def unaryVertex' {k n : ℕ} (v : Vertex k n) : List Bool :=
  unaryNat' ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) v).val

private def unaryEdges' {k n : ℕ} : List (EdgeListGraph.Edge k n) → List Bool
  | [] => []
  | (a, b) :: es => unaryVertex' a ++ unaryVertex' b ++ unaryEdges' es

private theorem encodeState_some_eq {k n : ℕ} (es : List (EdgeListGraph.Edge k n)) :
    AdaptiveBits.encodeState (some ⟨n, ⟨es⟩⟩) =
      true :: (unaryNat' n ++ unaryNat' es.length ++ unaryEdges' es) := by
  unfold AdaptiveBits.encodeState
  dsimp only
  congr 1; congr 1
  induction es with
  | nil => rfl
  | cons e tl ih =>
    rcases e with ⟨a, b⟩
    change _ ++ _ ++ _ = unaryVertex' a ++ unaryVertex' b ++ unaryEdges' tl
    rw [ih]; rfl

private theorem leadingTrues_allTrue (xs : List Bool) : ∀ b ∈ leadingTrues xs, b = true := by
  induction xs with
  | nil => simp [leadingTrues]
  | cons b tl ih =>
    cases b
    · simp [leadingTrues]
    · intro x hx
      simp only [leadingTrues, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih x hx

private theorem countTrue_allTrue (xs : List Bool) : ∀ b ∈ countTrue xs, b = true := by
  induction xs with
  | nil => simp [countTrue]
  | cons b tl ih =>
    cases b
    · exact ih
    · intro x hx
      simp only [countTrue, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ih x hx

private theorem readEdges_length_eq {k n : ℕ} : ∀ (m : ℕ) (zs : List Bool)
    (es : List (EdgeListGraph.Edge k n)) (rest : List Bool),
    AdaptiveBits.readEdges k n m zs = some (es, rest) → es.length = m := by
  intro m
  induction m with
  | zero =>
    intro zs es rest h
    simp [AdaptiveBits.readEdges] at h
    rcases h with ⟨rfl, _⟩; rfl
  | succ m ih =>
    intro zs es rest h
    unfold AdaptiveBits.readEdges at h
    cases h1 : AdaptiveBits.readVertex k n zs with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨a, r1⟩
      rw [h1] at h; simp only [Bind.bind, Option.bind_some] at h
      cases h2 : AdaptiveBits.readVertex k n r1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨b, r2⟩
        rw [h2] at h; simp only [Bind.bind, Option.bind_some] at h
        cases h3 : AdaptiveBits.readEdges k n m r2 with
        | none => simp [h3] at h
        | some p3 =>
          rcases p3 with ⟨es', rest'⟩
          rw [h3] at h; simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, ih r2 es' rest' h3]

private theorem readUnary_bit_spec (xs : List Bool) :
    match AdaptiveBits.readUnary xs with
    | none => readUnaryOk xs = []
    | some (n, rest) =>
      readUnaryOk xs = [true] ∧
      (readUnaryVal xs).length = n ∧
      (∀ b ∈ readUnaryVal xs, b = true) ∧
      readUnaryRest xs = rest ∧
      xs = unaryNat' n ++ rest := by
  induction xs with
  | nil =>
    simp [AdaptiveBits.readUnary, readUnaryOk, leadingTrues]
  | cons b tl ih =>
    cases b
    · simp only [AdaptiveBits.readUnary, readUnaryOk, readUnaryVal, readUnaryRest,
        leadingTrues, List.length_nil, List.drop_zero, List.tail_cons, unaryNat',
        List.replicate_zero, List.nil_append, List.cons_append]
      exact ⟨trivial, trivial, fun _ h => absurd h (by simp), trivial, trivial⟩
    · simp only [AdaptiveBits.readUnary]
      cases h : AdaptiveBits.readUnary tl with
      | none =>
        rw [h] at ih
        unfold readUnaryOk at ih ⊢
        simp only [leadingTrues, List.length_cons, List.drop_succ_cons]
        exact ih
      | some p =>
        rcases p with ⟨n, rest⟩
        rw [h] at ih
        rcases ih with ⟨hok, hval, hall, hrest, hxs⟩
        simp only [Option.map_some]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · unfold readUnaryOk at hok ⊢
          simp only [leadingTrues, List.length_cons, List.drop_succ_cons]
          exact hok
        · unfold readUnaryVal at hval ⊢
          simp only [leadingTrues, List.length_cons, hval]
        · unfold readUnaryVal; exact leadingTrues_allTrue (true :: tl)
        · unfold readUnaryRest at hrest ⊢
          simp only [leadingTrues, List.length_cons, List.drop_succ_cons]
          exact hrest
        · simp only [unaryNat', List.replicate_succ, List.cons_append]
          exact congrArg (true :: ·) hxs


private theorem boolAnd_nil_right (x : List Bool) : boolAnd x [] = [] := by
  cases x with | nil => rfl | cons b _ => cases b <;> rfl


private theorem scanUnaryEdgesState_spec (k n : ℕ) (v_u m_u zs : List Bool)
    (hv : v_u.length = k + n) :
    match AdaptiveBits.readEdges k n m_u.length zs with
    | none => unpackFst (scanUnaryEdgesState v_u m_u zs) = []
    | some (es, rest) =>
      unpackFst (scanUnaryEdgesState v_u m_u zs) = [true] ∧
      unpackSnd (scanUnaryEdgesState v_u m_u zs) = rest ∧
      zs = unaryEdges' es ++ rest := by
  have hiter : ∀ (m : ℕ) (mu : List Bool), mu.length = m →
      scanUnaryEdgesState v_u mu zs = (stepEdgeValid v_u)^[m] (packPair [true] zs) := by
    intro m
    induction m with
    | zero =>
      intro mu hmu
      have : mu = [] := List.eq_nil_of_length_eq_zero hmu
      subst this; rfl
    | succ m ih =>
      intro mu hmu
      cases mu with
      | nil => simp at hmu
      | cons _ ms =>
        simp only [scanUnaryEdgesState, Function.iterate_succ_apply']
        rw [ih ms (by simp at hmu; exact hmu)]
  rw [hiter m_u.length m_u rfl]
  have hstep_nil : ∀ t r, unpackFst ((stepEdgeValid v_u)^[t] (packPair [] r)) = [] := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro r; rw [Function.iterate_succ_apply, stepEdgeValid]
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_false]
      exact ih []
  have hmain : ∀ (m : ℕ) (zs : List Bool),
      match AdaptiveBits.readEdges k n m zs with
      | none => unpackFst ((stepEdgeValid v_u)^[m] (packPair [true] zs)) = []
      | some (es, rest) =>
        unpackFst ((stepEdgeValid v_u)^[m] (packPair [true] zs)) = [true] ∧
        unpackSnd ((stepEdgeValid v_u)^[m] (packPair [true] zs)) = rest ∧
        zs = unaryEdges' es ++ rest := by
    intro m
    induction m with
    | zero =>
      intro zs
      simp [AdaptiveBits.readEdges, unaryEdges']
    | succ m ih =>
      intro zs
      rw [Function.iterate_succ_apply]
      unfold stepEdgeValid
      simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_true]
      unfold AdaptiveBits.readEdges
      have hr1 := readUnary_bit_spec zs
      cases hu1 : AdaptiveBits.readUnary zs with
      | none =>
        rw [hu1] at hr1
        have hrv : AdaptiveBits.readVertex k n zs = none := by simp [AdaptiveBits.readVertex, hu1]
        rw [hrv]; simp only [Bind.bind, Option.bind_none, hr1, boolAnd_nil_left, boolAnd_nil_right, iteBits_false]
        exact hstep_nil m _
      | some p1 =>
        rcases p1 with ⟨x1, r1⟩
        rw [hu1] at hr1
        rcases hr1 with ⟨hok1, hv1, _, hrest1, hzs1⟩
        by_cases hx1 : x1 < k + n
        · have hrv1 : AdaptiveBits.readVertex k n zs = some (finSumFinEquiv.symm ⟨x1, hx1⟩, r1) := by
            simp [AdaptiveBits.readVertex, hu1, hx1]
          rw [hrv1]; simp only [Bind.bind, Option.bind_some]
          rw [hok1, hrest1, unaryLt_eq, hv1, hv, if_pos hx1]
          have hr2 := readUnary_bit_spec r1
          cases hu2 : AdaptiveBits.readUnary r1 with
          | none =>
            rw [hu2] at hr2
            have hrv2 : AdaptiveBits.readVertex k n r1 = none := by simp [AdaptiveBits.readVertex, hu2]
            rw [hrv2]; simp only [Bind.bind, Option.bind_none, hr2, boolAnd_nil_left, boolAnd_nil_right, iteBits_false]
            exact hstep_nil m _
          | some p2 =>
            rcases p2 with ⟨x2, r2⟩
            rw [hu2] at hr2
            rcases hr2 with ⟨hok2, hv2, _, hrest2, hzs2⟩
            by_cases hx2 : x2 < k + n
            · have hrv2 : AdaptiveBits.readVertex k n r1 = some (finSumFinEquiv.symm ⟨x2, hx2⟩, r2) := by
                simp [AdaptiveBits.readVertex, hu2, hx2]
              rw [hrv2]; simp only [Bind.bind, Option.bind_some]
              rw [hok2, hrest2, unaryLt_eq, hv2, hv, if_pos hx2]
              simp only [boolAnd, iteBits_true]
              have hih := ih r2
              cases hre : AdaptiveBits.readEdges k n m r2 with
              | none =>
                rw [hre] at hih
                simp only [Bind.bind, Option.bind_none]
                exact hih
              | some p3 =>
                rcases p3 with ⟨es, rest⟩
                rw [hre] at hih
                rcases hih with ⟨hf, hs, hcat⟩
                simp only [Bind.bind, Option.bind_some]
                refine ⟨hf, hs, ?_⟩
                rw [hzs1, hzs2, hcat]
                simp only [unaryEdges', unaryVertex', Equiv.apply_symm_apply, List.append_assoc]
            · have hrv2 : AdaptiveBits.readVertex k n r1 = none := by simp [AdaptiveBits.readVertex, hu2, hx2]
              rw [hrv2]; simp only [Bind.bind, Option.bind_none]
              rw [hok2, hrest2, unaryLt_eq, hv2, hv, if_neg hx2]
              simp only [boolAnd_nil_left, boolAnd_nil_right, iteBits_false]
              exact hstep_nil m _
        · have hrv1 : AdaptiveBits.readVertex k n zs = none := by simp [AdaptiveBits.readVertex, hu1, hx1]
          rw [hrv1]; simp only [Bind.bind, Option.bind_none]
          rw [hok1, hrest1, unaryLt_eq, hv1, hv, if_neg hx1]
          simp only [boolAnd_nil_left, boolAnd_nil_right, iteBits_false]
          exact hstep_nil m _
  exact hmain m_u.length zs

/-! ## 2. `clampState` Alignment -/

private theorem clampState_bit_spec (N k : ℕ) (s : List Bool) :
    let N_u := List.replicate N true
    let k_u := List.replicate k true
    let sHead := nthBit s []
    let xs := s.tail
    let ok1 := readUnaryOk xs; let n_u := readUnaryVal xs; let ys := readUnaryRest xs
    let ok2 := readUnaryOk ys; let m_u := readUnaryVal ys; let zs := readUnaryRest ys
    let v_u := k_u ++ n_u
    let v2_u := List.replicate (v_u.length * v_u.length) true
    let stScan := scanUnaryEdgesState v_u m_u zs
    let okValid := boolAnd (boolAnd sHead (boolAnd ok1 ok2))
      (boolAnd (unpackFst stScan) (boolAnd (unaryLe v_u N_u) (unaryLe m_u v2_u)))
    match AdaptiveBits.clampState N k s with
    | none => okValid = []
    | some H =>
      okValid = [true] ∧
      n_u.length = H.1 ∧
      (∀ b ∈ n_u, b = true) ∧
      m_u.length = H.2.edges.length ∧
      k + H.1 ≤ N ∧
      H.2.edges.length ≤ (k + H.1) * (k + H.1) ∧
      s.take (s.length - (unpackSnd stScan).length) = AdaptiveBits.encodeState (some H) ∧
      RandomizedRestoration.AdjRep H.2 (buildAdjMatrix v_u m_u zs) := by
  intro N_u k_u sHead xs ok1 n_u ys ok2 m_u zs v_u v2_u stScan okValid
  cases s with
  | nil =>
    simp [AdaptiveBits.clampState, AdaptiveBits.decodeState, okValid, sHead, nthBit, boolAnd]
  | cons b tl =>
    cases b
    · simp [AdaptiveBits.clampState, AdaptiveBits.decodeState, okValid, sHead, nthBit, boolAnd]
    · have hsH : sHead = [true] := rfl
      have hxs : xs = tl := rfl
      have hr1 := readUnary_bit_spec tl
      cases hu1 : AdaptiveBits.readUnary tl with
      | none =>
        rw [hu1] at hr1
        simp [AdaptiveBits.clampState, AdaptiveBits.decodeState, hu1, okValid, hsH, ok1, hxs, hr1, boolAnd]
      | some p1 =>
        rcases p1 with ⟨n, r1⟩
        rw [hu1] at hr1
        rcases hr1 with ⟨hok1, hn_len, hn_all, hys_eq, htl_eq⟩
        have hr2 := readUnary_bit_spec r1
        cases hu2 : AdaptiveBits.readUnary r1 with
        | none =>
          rw [hu2] at hr2
          simp [AdaptiveBits.clampState, AdaptiveBits.decodeState, hu1, hu2, okValid, hsH, ok1, ok2, ys, hxs, hok1, hys_eq, hr2, boolAnd]
        | some p2 =>
          rcases p2 with ⟨m, r2⟩
          rw [hu2] at hr2
          rcases hr2 with ⟨hok2, hm_len, _, hzs_eq, hr1_eq⟩
          have hv_len : v_u.length = k + n := by simp [v_u, k_u, n_u, hxs, hn_len]
          have hm_u_len : m_u.length = m := by simp [m_u, ys, hxs, hys_eq, hm_len]
          have hzs_r2 : zs = r2 := by simp [zs, ys, hxs, hys_eq, hzs_eq]
          have hscan := scanUnaryEdgesState_spec k n v_u m_u zs hv_len
          rw [hm_u_len, hzs_r2] at hscan
          cases hre : AdaptiveBits.readEdges k n m r2 with
          | none =>
            rw [hre] at hscan
            simp only [AdaptiveBits.clampState, AdaptiveBits.decodeState, Bind.bind, hu1, hu2, hre, Option.bind_some, Option.bind_none]
            dsimp only [okValid, stScan]; rw [hzs_r2, hscan]
            simp only [boolAnd_nil_left, boolAnd_nil_right]
          | some p3 =>
            rcases p3 with ⟨es, rest⟩
            rw [hre] at hscan
            rcases hscan with ⟨hscan_ok, hscan_rest, hr2_eq⟩
            have hes_len : es.length = m := readEdges_length_eq m r2 es rest hre
            have hdec : AdaptiveBits.decodeState k (true :: tl) = some (some ⟨n, ⟨es⟩⟩) := by
              simp [AdaptiveBits.decodeState, hu1, hu2, hre]
            unfold AdaptiveBits.clampState
            rw [hdec]
            dsimp only
            by_cases hbound : k + n ≤ N ∧ es.length ≤ (k + n) * (k + n)
            · rw [if_pos hbound]
              have hokV : okValid = [true] := by
                dsimp only [okValid]
                rw [hsH, show ok1 = [true] from hok1, show ok2 = [true] by rw [show ok2 = readUnaryOk r1 by simp [ok2, ys, hxs, hys_eq]]; exact hok2,
                    show unpackFst stScan = [true] by dsimp only [stScan]; rw [hzs_r2]; exact hscan_ok, unaryLe_eq, unaryLe_eq,
                    hv_len, show N_u.length = N by simp [N_u], hm_u_len,
                    show v2_u.length = (k + n) * (k + n) by simp [v2_u, hv_len],
                    if_pos hbound.1, if_pos (by omega)]
                rfl
              have hpref : (true :: tl).take ((true :: tl).length - (unpackSnd stScan).length) =
                  AdaptiveBits.encodeState (some ⟨n, ⟨es⟩⟩) := by
                have hs_eq : true :: tl = AdaptiveBits.encodeState (some ⟨n, ⟨es⟩⟩) ++ rest := by
                  rw [encodeState_some_eq, hes_len]
                  simp only [List.cons_append, List.append_assoc]
                  rw [htl_eq, hr1_eq, hr2_eq]
                rw [show unpackSnd stScan = rest by dsimp only [stScan]; rw [hzs_r2]; exact hscan_rest, hs_eq, List.length_append]
                have hsub : (AdaptiveBits.encodeState (some ⟨n, ⟨es⟩⟩)).length + rest.length - rest.length =
                    (AdaptiveBits.encodeState (some ⟨n, ⟨es⟩⟩)).length := by omega
                rw [hsub, List.take_left]
              have hadj : RandomizedRestoration.AdjRep (⟨es⟩ : EdgeListGraph k n) (buildAdjMatrix v_u m_u zs) := by
                have hre' : AdaptiveBits.readEdges k n m_u.length zs = some (es, rest) := by
                  rw [hm_u_len, hzs_r2]; exact hre
                exact RandomizedRestoration.buildAdjMatrix_rep v_u m_u zs hv_len es rest hre'
              exact ⟨hokV, hn_len, hn_all, by rw [hm_u_len, hes_len], hbound.1, hbound.2, hpref, hadj⟩
            · rw [if_neg hbound]
              dsimp only [okValid]
              rw [unaryLe_eq, unaryLe_eq, hv_len, show N_u.length = N by simp [N_u], hm_u_len,
                  show v2_u.length = (k + n) * (k + n) by simp [v2_u, hv_len]]
              by_cases h1 : k + n ≤ N
              · have h2 : ¬(m ≤ (k + n) * (k + n)) := fun hm_le => hbound ⟨h1, by omega⟩
                rw [if_pos h1, if_neg h2]; simp only [boolAnd_nil_left, boolAnd_nil_right]
              · rw [if_neg h1]; simp only [boolAnd_nil_left, boolAnd_nil_right]

/-! ## 3. Tape Splitting Alignment (`rawRoundSeed`, `paddedAttempt`, `flatAttempt`) -/

private theorem flatAttempt_apply {k n t a c d L : ℕ} (s : Seed (attemptBits k n t a c d L)) :
    flatAttempt k n t a c d L s =
      let p1 := splitSeed ((k + n) * (k + n) * t)
        (L * ((k + n) * (k + n) * a + (k + n) * (k + n) * c) + (k + 2 * n) * (k + 2 * n) * d) s
      let p2 := splitSeed (L * ((k + n) * (k + n) * a + (k + n) * (k + n) * c)) ((k + 2 * n) * (k + 2 * n) * d) p1.2
      (p1.1, (fun i => splitSeed ((k + n) * (k + n) * a) ((k + n) * (k + n) * c)
        (roundSeeds L ((k + n) * (k + n) * a + (k + n) * (k + n) * c) p2.1 i), p2.2)) := rfl

private theorem paddedAttempt_fst {k n t a c d L bits : ℕ} (h : attemptBits k n t a c d L ≤ bits) (s : Seed bits) :
    (paddedAttempt k n t a c d L bits h s).1 =
      flatAttempt k n t a c d L (splitSeed (attemptBits k n t a c d L) (bits - attemptBits k n t a c d L)
        (cast (congrArg Seed (Nat.add_sub_of_le h).symm) s)).1 := rfl

private theorem cast_seed_apply {m1 m2 : ℕ} (heq : m1 = m2) (g : Seed m1) (i : Fin m2) :
    (cast (congrArg Seed heq) g) i = g ⟨i.val, by omega⟩ := by
  subst heq; rfl

private theorem splitSeed_fst_apply (m n : ℕ) (s : Seed (m + n)) (i : Fin m) :
    (splitSeed m n s).1 i = s ⟨i.val, by omega⟩ := by
  simp [splitSeed, finSumFinEquiv]; rfl

private theorem splitSeed_snd_apply (m n : ℕ) (s : Seed (m + n)) (j : Fin n) :
    (splitSeed m n s).2 j = s ⟨m + j.val, by omega⟩ := by
  simp [splitSeed, finSumFinEquiv]; rfl

private theorem roundSeeds_apply (L m : ℕ) (s : Seed (L * m)) (i : Fin L) (j : Fin m) :
    roundSeeds L m s i j = s ⟨i.val * m + j.val, by
      have h1 := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h1; have := j.isLt; omega⟩ := by
  simp [roundSeeds, finProdFinEquiv]; congr 1; apply Fin.ext; dsimp only; ring

private theorem roundTape_get_eq (N b j : ℕ) (tape : List Bool) (i : Fin (roundBits N b)) :
    let rb_u := roundBitsUnary (List.replicate N true) (List.replicate b true)
    let j_u := List.replicate j true
    let roundTape := padFalse rb_u (tape.drop (rb_u.length * j_u.length))
    roundTape[i.val]?.getD false = AdaptiveBits.rawRoundSeed N b tape j i := by
  intro rb_u j_u roundTape
  have hrb : rb_u.length = roundBits N b := by
    simp [rb_u, roundBitsUnary_length]
  have hj : j_u.length = j := List.length_replicate
  have hlt : i.val < rb_u.length := by rw [hrb]; exact i.isLt
  unfold AdaptiveBits.rawRoundSeed
  dsimp only [roundTape]; unfold padFalse
  rw [List.getElem?_take_of_lt hlt]
  by_cases hdrop : i.val < (tape.drop (rb_u.length * j_u.length)).length
  · rw [List.getElem?_append_left hdrop, List.getElem?_drop]
    have hidx : rb_u.length * j_u.length + i.val = i.val + roundBits N b * j := by rw [hrb, hj]; ring
    rw [hidx]
  · rw [List.getElem?_append_right (not_lt.mp hdrop)]
    have hrep_lt : i.val - (tape.drop (rb_u.length * j_u.length)).length < (List.replicate rb_u.length false).length := by
      calc i.val - (tape.drop (rb_u.length * j_u.length)).length
          ≤ i.val := Nat.sub_le _ _
        _ < rb_u.length := hlt
        _ = (List.replicate rb_u.length false).length := (List.length_replicate).symm
    rw [List.getElem?_eq_getElem hrep_lt, List.getElem_replicate]
    have hge : tape.length ≤ i.val + roundBits N b * j := by
      rw [List.length_drop, hrb, hj] at hdrop; omega
    rw [List.getElem?_eq_none hge]; rfl

private theorem attemptDraw_slices {k n t a c d L bits : ℕ}
    (h : attemptBits k n t a c d L ≤ bits)
    (roundTape : List Bool) (seed : Seed bits)
    (hseed : ∀ i : Fin bits, roundTape[i.val]?.getD false = seed i) :
    let u := (paddedAttempt k n t a c d L bits h seed).1
    let v2 := (k + n) * (k + n)
    let lenA := v2 * t
    let lenBC := L * (v2 * (a + c))
    let lenD := (k + 2 * n) * (k + 2 * n) * d
    let xTape := roundTape.take lenA
    let rest1 := roundTape.drop lenA
    let trialsTape := rest1.take lenBC
    let zTape := (rest1.drop lenBC).take lenD
    (∀ idx : Fin lenA, xTape[idx.val]?.getD false = u.1 idx) ∧
    (∀ i : Fin L,
      let slice := sliceAt (List.replicate (v2 * (a + c)) true) trialsTape (List.replicate i.val true)
      (∀ idx : Fin (v2 * a), (slice.take (v2 * a))[idx.val]?.getD false = (u.2.1 i).1 idx) ∧
      (∀ idx : Fin (v2 * c), (slice.drop (v2 * a))[idx.val]?.getD false = (u.2.1 i).2 idx)) ∧
    (∀ idx : Fin lenD, zTape[idx.val]?.getD false = u.2.2 idx) := by
  intro u v2 lenA lenBC lenD xTape rest1 trialsTape zTape
  have hbits_eq : attemptBits k n t a c d L = lenA + (lenBC + lenD) := by
    unfold attemptBits; dsimp only [v2, lenA, lenBC, lenD]; ring
  have hget_seed : ∀ (pos : ℕ) (hpos : pos < bits), roundTape[pos]?.getD false = seed ⟨pos, hpos⟩ :=
    fun pos hpos => hseed ⟨pos, hpos⟩
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    dsimp only [xTape]
    rw [List.getElem?_take_of_lt idx.isLt, hget_seed idx.val (by omega)]
    dsimp only [u]; rw [paddedAttempt_fst, flatAttempt_apply]; dsimp only
    erw [splitSeed_fst_apply, splitSeed_fst_apply, cast_seed_apply (Nat.add_sub_of_le h).symm]
  · intro i
    dsimp only
    have hi_off : i.val * (v2 * (a + c)) + v2 * (a + c) ≤ lenBC := by
      have := Nat.mul_le_mul_right (v2 * (a + c)) i.isLt
      rw [Nat.succ_mul] at this; exact this
    constructor
    · intro idx
      have hidx_lt : idx.val < v2 * (a + c) := by
        have := Nat.mul_le_mul_left v2 (Nat.le_add_right a c); omega
      unfold sliceAt
      simp only [List.length_replicate]
      rw [List.getElem?_take_of_lt idx.isLt, List.getElem?_take_of_lt hidx_lt, List.getElem?_drop]
      dsimp only [trialsTape, rest1]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [hget_seed (lenA + (i.val * (v2 * (a + c)) + idx.val)) (by omega)]
      dsimp only [u]; rw [paddedAttempt_fst, flatAttempt_apply]; dsimp only
      erw [splitSeed_fst_apply, roundSeeds_apply, splitSeed_fst_apply, splitSeed_snd_apply,
          splitSeed_fst_apply, cast_seed_apply (Nat.add_sub_of_le h).symm]
      congr 1; apply Fin.ext; dsimp only [v2, lenA]; ring
    · intro idx
      have hidx_lt : v2 * a + idx.val < v2 * (a + c) := by
        rw [Nat.mul_add]; omega
      unfold sliceAt
      simp only [List.length_replicate]
      rw [List.getElem?_drop, List.getElem?_take_of_lt hidx_lt, List.getElem?_drop]
      dsimp only [trialsTape, rest1]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [hget_seed (lenA + (i.val * (v2 * (a + c)) + (v2 * a + idx.val))) (by omega)]
      dsimp only [u]; rw [paddedAttempt_fst, flatAttempt_apply]; dsimp only
      erw [splitSeed_snd_apply, roundSeeds_apply, splitSeed_fst_apply, splitSeed_snd_apply,
          splitSeed_fst_apply, cast_seed_apply (Nat.add_sub_of_le h).symm]
      congr 1; apply Fin.ext; dsimp only [v2, lenA]; ring
  · intro idx
    dsimp only [zTape, rest1]
    rw [List.getElem?_take_of_lt idx.isLt, List.getElem?_drop, List.getElem?_drop]
    rw [hget_seed (lenA + (lenBC + idx.val)) (by omega)]
    dsimp only [u]; rw [paddedAttempt_fst, flatAttempt_apply]; dsimp only
    erw [splitSeed_snd_apply, splitSeed_snd_apply, splitSeed_fst_apply, cast_seed_apply (Nat.add_sub_of_le h).symm]
    congr 1; apply Fin.ext; dsimp only [v2, lenA, lenBC]; ring

/-! ## 4. Main Theorem: `stepWordsImpl_eq` -/

set_option maxHeartbeats 800000 in
theorem stepWordsImpl_eq (v : Fin 7 → List Bool) :
    stepWordsImpl v = AdaptiveBits.stepWords v := by
  unfold AdaptiveBits.stepWords AdaptiveBits.encodedStep
  set j := (v 0).length
  set s := v 1
  set N := (v 2).length
  set b := (v 3).length
  set k := (v 4).length
  set tape := v 5
  unfold stepWordsImpl
  dsimp only
  have hclamp := clampState_bit_spec N k s
  dsimp only at hclamp
  cases hcs : AdaptiveBits.clampState N k s with
  | none =>
    rw [hcs] at hclamp
    rw [hclamp]; rfl
  | some H =>
    rw [hcs] at hclamp
    rcases hclamp with ⟨hokV, hn_len, hn_all, hm_len, hkn_le, hm_le, hpref, hadj⟩
    rcases H with ⟨n, G⟩
    dsimp only at hn_len hm_len hkn_le hm_le hpref hadj
    rw [hokV]; simp only [boolNot, iteBits_false]
    unfold boundedRound; dsimp only
    rw [unaryLe_eq, hn_len, normalizedInternalBoundUnary_length, List.length_replicate]
    by_cases hsmall : n ≤ normalizedInternalBound k
    · rw [if_pos hsmall, if_pos hsmall, iteBits_true]
      exact hpref
    · rw [if_neg hsmall, if_neg hsmall, iteBits_false]
      unfold globalAttempt; dsimp only
      rw [if_pos hkn_le]
      set N_u := List.replicate N true
      set b_u := List.replicate b true
      set k_u := List.replicate k true
      set j_u := List.replicate j true
      set n_u := readUnaryVal s.tail
      set e_u := roundPrecisionUnary N_u b_u
      set t_u := principalWidthUnary N_u e_u
      set a_u := isolationWidthUnary N_u
      set c_u := multiplierWidthUnary N_u e_u
      set L_u := retryCountUnary e_u
      set rb_u := roundBitsUnary N_u b_u
      set ab_u := attemptBitsUnary k_u n_u t_u a_u c_u t_u L_u
      have hk_len : k_u.length = k := List.length_replicate
      have hk_all : ∀ x ∈ k_u, x = true := fun _ hx => (List.mem_replicate.mp hx).2
      have hN_len : N_u.length = N := List.length_replicate
      have hb_len : b_u.length = b := List.length_replicate
      have he_len : e_u.length = roundPrecision N b := by
        rw [roundPrecisionUnary_length, hN_len, hb_len]
      have ht_len : t_u.length = principalWidth N (roundPrecision N b) := by
        rw [principalWidthUnary_length, hN_len, he_len]
      have ha_len : a_u.length = isolationWidth N := by
        rw [isolationWidthUnary_length, hN_len]
      have hc_len : c_u.length = multiplierWidth N (roundPrecision N b) := by
        rw [multiplierWidthUnary_length, hN_len, he_len]
      have hL_len : L_u.length = retryCount (roundPrecision N b) := by
        rw [retryCountUnary_length, he_len]
      have hrb_len : rb_u.length = roundBits N b := by
        rw [roundBitsUnary_length, hN_len, hb_len]
      have hab_len : ab_u.length = attemptBits k n (principalWidth N (roundPrecision N b))
          (isolationWidth N) (multiplierWidth N (roundPrecision N b))
          (principalWidth N (roundPrecision N b)) (retryCount (roundPrecision N b)) := by
        rw [attemptBitsUnary_length, hk_len, hn_len, ht_len, ha_len, hc_len, hL_len]
      rw [unaryLe_eq, hab_len, hrb_len]
      by_cases hab_le : attemptBits k n (principalWidth N (roundPrecision N b))
          (isolationWidth N) (multiplierWidth N (roundPrecision N b))
          (principalWidth N (roundPrecision N b)) (retryCount (roundPrecision N b)) ≤ roundBits N b
      · rw [if_pos hab_le, dif_pos hab_le]; simp only [iteBits_false]
        set e := roundPrecision N b
        set t := principalWidth N e
        set a := isolationWidth N
        set c := multiplierWidth N e
        set L := retryCount e
        set roundTape := padFalse rb_u (tape.drop (rb_u.length * j_u.length))
        have hrt_eq : padFalse rb_u (tape.drop (roundBits N b * j_u.length)) = roundTape := by
          dsimp only [roundTape]; rw [hrb_len]
        rw [hrt_eq]
        have hrt_seed : ∀ idx : Fin (roundBits N b), roundTape[idx.val]?.getD false = AdaptiveBits.rawRoundSeed N b tape j idx :=
          roundTape_get_eq N b j tape
        rcases attemptDraw_slices hab_le roundTape (AdaptiveBits.rawRoundSeed N b tape j) hrt_seed with
          ⟨hxTape, htrialsTape, hzTape_raw⟩
        set u := (paddedAttempt k n t a c t L (roundBits N b) hab_le (AdaptiveBits.rawRoundSeed N b tape j)).1
        set adj := buildAdjMatrix (k_u ++ n_u) (readUnaryVal (readUnaryRest s.tail)) (readUnaryRest (readUnaryRest s.tail))
        have hv2_eq : (List.replicate ((k_u ++ n_u).length * (k_u ++ n_u).length) true).length * t_u.length = (k + n) * (k + n) * t := by
          simp only [List.length_replicate, List.length_append, hk_len, hn_len, ht_len, t, e]
        have hlenBC_eq : L_u.length * ((List.replicate ((k_u ++ n_u).length * (k_u ++ n_u).length) true).length * (a_u.length + c_u.length)) =
            L * ((k + n) * (k + n) * (a + c)) := by
          simp only [List.length_replicate, List.length_append, hL_len, hk_len, hn_len, ha_len, hc_len, L, a, c, e]
        have hlenD_eq : ((v 4).length + 2 * n) * ((v 4).length + 2 * n) * t_u.length = (k + 2 * n) * (k + 2 * n) * t := by
          simp only [ht_len, t, e, k]
        have hlenD_eq2 : (k_u.length + 2 * n_u.length) * (k_u.length + 2 * n_u.length) * t_u.length = (k + 2 * n) * (k + 2 * n) * t := by
          simp only [hk_len, hn_len, ht_len, t, e]
        rw [hv2_eq, hlenBC_eq]
        try rw [hlenD_eq2]
        try rw [hlenD_eq]
        set xTape := roundTape.take ((k + n) * (k + n) * t)
        set trialsTape := (roundTape.drop ((k + n) * (k + n) * t)).take (L * ((k + n) * (k + n) * (a + c)))
        set zTape := ((roundTape.drop ((k + n) * (k + n) * t)).drop (L * ((k + n) * (k + n) * (a + c)))).take ((k + 2 * n) * (k + 2 * n) * t)
        -- 1. Pairing extraction
        unfold attemptFromDraw; dsimp only
        have hp_spec := extractPairingDataBits_spec G k_u n_u t_u adj xTape hk_len hn_len ht_len hn_all hadj u.1 hxTape
        dsimp only at hp_spec
        cases hM : extractInternalPairing G (drawEdges k n t u.1) with
        | none =>
          rw [hM] at hp_spec
          rw [hp_spec]; rfl
        | some M =>
          rw [hM] at hp_spec
          rcases hp_spec with ⟨hp_ok, hpair⟩
          rw [hp_ok]; simp only [Option.bind_some, boolNot, iteBits_false]
          -- 2. Certificate profile selection
          obtain ⟨P, hP⟩ := selectCertificateProfile_exists G (drawEdges k n t u.1)
          rw [hP]
          simp only [Bind.bind, Option.bind_some]
          have hprof_spec := selectCertificateProfileBits_spec G k_u n_u t_u adj xTape hk_len hn_len ht_len hk_all hn_all hadj u.1 hxTape P hP
          rcases hprof_spec with ⟨_, hprof⟩
          -- 3. Zero-rank vs positive-rank branch
          unfold reduceWithRetries
          rw [unaryEq_eq, hprof.2.1, List.length_nil]
          by_cases hP0 : P.size = 0
          · rw [if_pos hP0, if_pos hP0, iteBits_true]
            unfold capResult; simp only [Bind.bind, Option.bind_some, add_zero]
            rw [unaryLe_eq, hk_len, hN_len]
            by_cases hkN : k ≤ N
            · rw [if_pos hkN, if_pos hkN, iteBits_true]
              have hzero_adj : RandomizedRestoration.AdjRep (zeroResponseGraph k) (List.replicate (k_u.length * k_u.length) false) := by
                refine ⟨by simp [hk_len], fun x y idx hidx => ?_⟩
                have hx : x.val < k := by have := x.isLt; omega
                have hy : y.val < k := by have := y.isLt; omega
                have hidx' : idx.length = x.val * k + y.val := by simpa using hidx
                have hlt : idx.length < (List.replicate (k_u.length * k_u.length) false).length := by
                  rw [List.length_replicate, hk_len, hidx']
                  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hx)
                  rw [Nat.succ_mul] at this; omega
                unfold nthBit
                rw [List.drop_eq_getElem_cons hlt, List.getElem_replicate]
                have hno : (zeroResponseGraph k).adjacent (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) = false := by
                  simp [zeroResponseGraph, EdgeListGraph.adjacent]
                rw [hno]; rfl
              unfold canonicalSized; simpa only [hk_len, k] using encodeAdjAsState_eq (zeroResponseGraph k) _ k_u [] hzero_adj hk_len rfl
            · rw [if_neg hkN, if_neg hkN, iteBits_false]; rfl
          · rw [if_neg hP0, if_neg hP0, iteBits_false]
            -- 4. Isolation recovery
            have hwMax_len : 2 ^ a ≤ (true :: true :: (isolationCapUnary N_u ++ isolationCapUnary N_u)).length := by
              have ha_eq : a = Nat.log2 ((isolationCapUnary N_u).length + 1) + 1 := by
                rw [← ha_len, show a_u = boxWidthUnary (isolationCapUnary N_u) from rfl, boxWidthUnary_length]
              rw [ha_eq, pow_succ']
              have hlog : 2 ^ Nat.log2 ((isolationCapUnary N_u).length + 1) ≤ (isolationCapUnary N_u).length + 1 := by rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
              simp only [List.length_cons, List.length_append]
              omega
            have hkn_pos : 0 < k + n := by omega
            set r_u := unpackFst (unpackSnd (BitPolyStepCore.selectCertificateProfileBits k_u n_u t_u adj xTape))
            set rowA := unpackFst (unpackSnd (unpackSnd (BitPolyStepCore.selectCertificateProfileBits k_u n_u t_u adj xTape)))
            set rowB := unpackFst (unpackSnd (unpackSnd (unpackSnd (BitPolyStepCore.selectCertificateProfileBits k_u n_u t_u adj xTape))))
            set colA := unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (BitPolyStepCore.selectCertificateProfileBits k_u n_u t_u adj xTape)))))
            set colB := unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (BitPolyStepCore.selectCertificateProfileBits k_u n_u t_u adj xTape)))))
            have hrec_spec := firstRecoveredBits_spec G P k_u n_u r_u a_u c_u L_u
              (true :: true :: (isolationCapUnary N_u ++ isolationCapUnary N_u)) adj trialsTape rowA rowB colA colB
              hk_len hn_len hprof.2.1 ha_len hc_len hL_len hwMax_len hkn_pos hk_all hadj hprof u.2.1 htrialsTape
            dsimp only at hrec_spec
            cases hfr : firstRecovered (trialRecovery G P a c) L u.2.1 with
            | none =>
              rw [hfr] at hrec_spec
              simp only [Bind.bind, Option.bind_none, capResult] at hrec_spec ⊢
              rw [hrec_spec]; simp only [boolNot, iteBits_true]; rfl
            | some u0 =>
              rcases firstRecovered_some (trialRecovery G P a c) L u.2.1 u0 hfr with ⟨_, _, f, hf⟩
              rw [hfr] at hrec_spec
              rw [Option.bind_some, hf] at hrec_spec
              simp only [Bind.bind, Option.bind_some] at hrec_spec ⊢
              rcases hrec_spec with ⟨hrec_ok, hexp⟩
              rw [hrec_ok]; simp only [boolNot, iteBits_false]
              unfold reduceFromProfile
              rw [if_neg hP0]
              have hred_eq : (do
                  let f' ← recoverProfile G P (drawIsolationWeights k n a u0.1) (drawEdges k n c u0.2) (2 ^ c)
                  reduceWithCloneDraw G M.2 (exponentEdgeWeights f') P.size (drawEdges k n t u.1)
                    (drawCloneEdges k n M.1 t (cloneTapeForPair M k t u.2.2))) =
                reduceWithCloneDraw G M.2 (exponentEdgeWeights f) P.size (drawEdges k n t u.1)
                  (drawCloneEdges k n M.1 t (cloneTapeForPair M k t u.2.2)) := by
                change (trialRecovery G P a c u0).bind _ = _; rw [hf]; rfl
              rw [hred_eq]
              -- 5. Tight cut search
              have hf_bound : ∀ e', f e' + 1 ≤ (true :: profileExponentBoundUnary k_u r_u).length := by
                intro e'
                have h1 := recoverProfile_bound G P (drawIsolationWeights k n a u0.1) (drawEdges k n c u0.2) (2 ^ c) f hf e'
                rw [List.length_cons, profileExponentBoundUnary_length, hk_len, hprof.2.1]; omega
              set p_u := unpackFst (unpackSnd (extractPairingDataBits k_u n_u t_u adj xTape))
              set pairF := unpackFst (unpackSnd (unpackSnd (extractPairingDataBits k_u n_u t_u adj xTape)))
              set pairT := unpackSnd (unpackSnd (unpackSnd (extractPairingDataBits k_u n_u t_u adj xTape)))
              have hp_all : ∀ x ∈ p_u, x = true := by
                dsimp only [p_u]; unfold extractPairingDataBits
                simp only [unpackFst_packPair, unpackSnd_packPair]
                exact countTrue_allTrue _
              have hcut_spec := findTightCutBits_spec M.2 f k_u n_u p_u (true :: profileExponentBoundUnary k_u r_u)
                pairF pairT (unpackSnd (BitPolyStepCore.firstRecoveredBits k_u n_u r_u a_u c_u L_u (true :: true :: (isolationCapUnary N_u ++ isolationCapUnary N_u)) adj trialsTape rowA rowB colA colB))
                hk_len hn_len hpair hexp hf_bound
              dsimp only at hcut_spec
              unfold reduceWithCloneDraw reduceWithIntegralWeights; dsimp only
              cases hcut : CutSearch.findTightCut (CutSearch.pairedCapacity M.2 (exponentEdgeWeights f)) (2 * (k - 1) + 1) with
              | none =>
                rw [hcut] at hcut_spec
                rw [hcut_spec]; rfl
              | some optCut =>
                cases optCut with
                | some qB =>
                  rcases qB with ⟨q, B⟩
                  rw [hcut] at hcut_spec
                  rcases hcut_spec with ⟨hc_ok, hc_some, hqCr, hqOr, hqIn, A, rfl, hreach⟩
                  rw [hc_ok]; simp only [boolNot, iteBits_false]
                  rw [hc_some, iteBits_true]
                  simp only [unpackFst_packPair, unpackSnd_packPair, boolNot, iteBits_false]
                  have hcon := contractReturnedCutBits_spec G M.2 q A k_u n_u t_u adj xTape p_u pairF pairT
                    _ _ _ _ hk_len hn_len ht_len hadj hpair hqCr hqOr hqIn hreach u.1 hxTape
                  dsimp only at hcon
                  unfold capResult; simp only [Bind.bind, Option.bind_some]
                  rw [unaryLe_eq, List.length_append, hk_len, hcon.1, hN_len]
                  by_cases hcap : k + (contractReturnedCut G M.2 q (CutSearch.liftSide q A) (drawEdges k n t u.1)).1 ≤ N
                  · rw [if_pos hcap, if_pos hcap, iteBits_true]
                    exact encodeAdjAsState_eq _ _ k_u _ hcon.2 hk_len hcon.1
                  · rw [if_neg hcap, if_neg hcap, iteBits_false]; rfl
                | none =>
                  rw [hcut] at hcut_spec
                  rcases hcut_spec with ⟨hc_ok, hc_none⟩
                  rw [hc_ok]; simp only [boolNot, iteBits_false]
                  rw [hc_none, iteBits_false]
                  -- 6. Clone marking & pair reduction
                  have hzTape_cast : ∀ idx : Fin (((k + n) + M.1 * 2) * ((k + n) + M.1 * 2) * t),
                      zTape[idx.val]?.getD false = cloneTapeForPair M k t u.2.2 idx := by
                    intro idx
                    have he := internalPairing_order M
                    have hdim : ((k + n) + M.1 * 2) * ((k + n) + M.1 * 2) * t = (k + 2 * n) * (k + 2 * n) * t := by
                      have : (k + n) + M.1 * 2 = k + 2 * n := by omega
                      rw [this]
                    have h1 := hzTape_raw ⟨idx.val, by omega⟩
                    rw [h1]
                    unfold cloneTapeForPair
                    rw [Equiv.cast_apply, cast_seed_apply hdim.symm]
                  have hclone := cloneMarkAndReduceBits_spec G M.2 k_u n_u p_u r_u t_u adj pairF pairT zTape
                    hk_len hn_len hprof.2.1 ht_len hk_all hp_all hadj hpair (cloneTapeForPair M k t u.2.2) hzTape_cast
                  dsimp only at hclone
                  cases hres : (selectIntegralUnmarked (upperPairList k)
                      (evaluatedIntegralCloneColumns G M.2 (drawCloneEdges k n M.1 t (cloneTapeForPair M k t u.2.2))).2
                      (2 * k * (k - 2) + P.size) Finset.univ).map
                      (fun j => reducePair G (M.2 (j, false)) (M.2 (j, true))) with
                  | none =>
                    rw [hres] at hclone
                    rw [hclone]; simp only [unpackFst_packPair, boolNot, iteBits_true]; rfl
                  | some H' =>
                    rw [hres] at hclone
                    rcases hclone with ⟨n'_u, adj', hcl_eq, hn'_eq, hadj'⟩
                    rw [hcl_eq]; simp only [unpackFst_packPair, unpackSnd_packPair, boolNot, iteBits_false]
                    unfold capResult; simp only [Bind.bind, Option.bind_some]
                    rw [unaryLe_eq, List.length_append, hk_len, hn'_eq, hN_len]
                    by_cases hcap : k + H'.1 ≤ N
                    · rw [if_pos hcap, if_pos hcap, iteBits_true]
                      exact encodeAdjAsState_eq H'.2 adj' k_u n'_u hadj' hk_len hn'_eq
                    · rw [if_neg hcap, if_neg hcap, iteBits_false]; rfl
      · rw [if_neg hab_le, dif_neg hab_le]; rfl

end ReductionStepAlignment
end MMN.RandomizedQuartic
