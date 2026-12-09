/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyStepEngines
import MMN.BitPolyTactic

/-!
# Edmonds’ blossom algorithm on bitstrings

Alternating paths, contraction, lifting and augmentation in `BitPoly`.
-/

namespace MMN.RandomizedQuartic
namespace BitPolyEdmonds

open BitPolyAlgebra BitPolyUtils BitPolyStepEngines

/-! ## 1. Reusable `BitPoly` Combinators & Unconditional Unpack Length Bound -/

private theorem lift1 {p : ℕ} {f : (Fin p → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun u : Fin (p + 1) → List Bool => f (Fin.tail u)) :=
  BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)

private theorem lift2 {p : ℕ} {f : (Fin p → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun u : Fin (p + 2) → List Bool => f (Fin.tail (Fin.tail u))) :=
  lift1 (lift1 hf)

/-- Fundamental length invariant of `unpackFst`/`unpackSnd` on ANY bitstring `x`. -/
theorem two_unpackFst_add_unpackSnd_le (x : List Bool) :
    2 * (unpackFst x).length + (unpackSnd x).length ≤ x.length := by
  unfold unpackFst unpackSnd
  simp only [List.length_take, List.length_drop]
  omega

private theorem iteBits_length_le (c t e : List Bool) {B : ℕ}
    (ht : t.length ≤ B) (he : e.length ≤ B) : (iteBits c t e).length ≤ B := by
  cases c with
  | nil => exact he
  | cons b _ => cases b <;> assumption

/-- Generic `BitPoly` fixed-count iteration of a state transformer `step` for `clock.length` steps. -/
def iterBits (step : List Bool → List Bool → List Bool) (clock env init : List Bool) : List Bool :=
  recBits (fun _ : Fin 1 → List Bool => init)
    (fun w => step (w 2) (w 1))
    (fun w => step (w 2) (w 1))
    clock ![env]

theorem iterBits_nil (step : List Bool → List Bool → List Bool) (env init : List Bool) :
    iterBits step [] env init = init := rfl

theorem iterBits_cons (step : List Bool → List Bool → List Bool) (b : Bool) (cs env init : List Bool) :
    iterBits step (b :: cs) env init = step env (iterBits step cs env init) := by
  cases b <;> rfl

@[bitpoly] theorem iterBits_bitPoly {m : ℕ} {step : List Bool → List Bool → List Bool}
    (hstep : BitPoly (fun w : Fin 2 → List Bool => step (w 0) (w 1)))
    {fclock fenv finit : (Fin m → List Bool) → List Bool}
    (hclock : BitPoly fclock) (henv : BitPoly fenv) (hinit : BitPoly finit)
    (C D : ℕ)
    (hlen : ∀ clock env init,
      (iterBits step clock env init).length ≤ C * (clock.length + env.length + init.length + 1) ^ D) :
    BitPoly (fun v => iterBits step (fclock v) (fenv v) (finit v)) := by
  have hbase : BitPoly (fun e : Fin 2 → List Bool => e 1) := BitPoly.proj 1
  have hst : BitPoly (fun w : Fin 4 → List Bool => step (w 2) (w 1)) :=
    BitPoly.comp hstep (hs := fun j w => if j.val = 0 then w 2 else w 1)
      (fun j => by fin_cases j <;> exact BitPoly.proj _)
  have hrec : BitPoly (fun u : Fin 3 → List Bool =>
      recBits (fun e : Fin 2 → List Bool => e 1)
        (fun w => step (w 2) (w 1))
        (fun w => step (w 2) (w 1))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec C D hbase hst hst
    intro clock e
    have heq : recBits (fun e : Fin 2 → List Bool => e 1)
        (fun w => step (w 2) (w 1)) (fun w => step (w 2) (w 1)) clock e =
        iterBits step clock (e 0) (e 1) := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (change step (e 0) (recBits _ _ _ cs e) = _; rw [ih, iterBits_cons])
    rw [heq]
    have h0 : (e 0).length + (e 1).length = tupleLen e := by
      simp [tupleLen, Fin.sum_univ_two]
    have h1 := hlen clock (e 0) (e 1)
    have hEq : clock.length + (e 0).length + (e 1).length + 1 = clock.length + tupleLen e + 1 := by omega
    rwa [← hEq]
  have hcore : BitPoly (fun u : Fin 3 → List Bool => iterBits step (u 0) (u 1) (u 2)) := by
    refine hrec.of_eq fun u => ?_
    generalize u 0 = clock
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;> (change step (u 1) (recBits _ _ _ cs (Fin.tail u)) = _; rw [ih, iterBits_cons])
  refine (BitPoly.comp hcore (hs := fun j v => if j.val = 0 then fclock v else if j.val = 1 then fenv v else finit v) ?_).of_eq fun _ => rfl
  intro j; fin_cases j
  · exact hclock
  · exact henv
  · exact hinit

/-- Helper: if every step grows `st.length` by at most `B(env)`, then `iterBits` has linear growth in `clock`. -/
private theorem iterBits_length_of_step_add {step : List Bool → List Bool → List Bool}
    (B : List Bool → ℕ)
    (hstep : ∀ env st, (step env st).length ≤ st.length + B env)
    (clock env init : List Bool) :
    (iterBits step clock env init).length ≤ init.length + clock.length * B env := by
  induction clock with
  | nil => simp [iterBits_nil]
  | cons b cs ih =>
    rw [iterBits_cons, List.length_cons]
    have h1 := hstep env (iterBits step cs env init)
    have h2 : (cs.length + 1) * B env = cs.length * B env + B env := by ring
    omega

/-- Bit-level adjacency lookup `adj[u * m + v]`. -/
def adjGetBits (m_u adj u_u v_u : List Bool) : List Bool :=
  nthBit adj (List.replicate (u_u.length * m_u.length) true ++ v_u)

@[bitpoly] theorem adjGetBits_bitPoly {m : ℕ} {fm fadj fu fv : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hadj : BitPoly fadj) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun v => adjGetBits (fm v) (fadj v) (fu v) (fv v)) := by bitpoly

/-- Check if unary index `x_u` appears in a `cyc` table `(len_u, elems)`. -/
def memCycBits (m_u cycLen_u cycElems x_u : List Bool) : List Bool :=
  unpackFst (firstIdxAux (fun i_u => unaryEq (readPaddedIdx m_u cycElems i_u) x_u) cycLen_u)

@[bitpoly] theorem memCycBits_bitPoly {m : ℕ} {fm fl fe fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hl : BitPoly fl) (he : BitPoly fe) (hx : BitPoly fx) :
    BitPoly (fun v => memCycBits (fm v) (fl v) (fe v) (fx v)) := by bitpoly

/-- Find index of `x_u` in `cyc` table `(cycLen_u, cycElems)`: returns `packPair found idx_u`. -/
def idxOfCycBits (m_u cycLen_u cycElems x_u : List Bool) : List Bool :=
  firstIdxAux (fun i_u => unaryEq (readPaddedIdx m_u cycElems i_u) x_u) cycLen_u

@[bitpoly] theorem idxOfCycBits_bitPoly {m : ℕ} {fm fl fe fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hl : BitPoly fl) (he : BitPoly fe) (hx : BitPoly fx) :
    BitPoly (fun v => idxOfCycBits (fm v) (fl v) (fe v) (fx v)) := by bitpoly

/-- Unary parity test: `[true]` iff `x.length % 2 = 1`. -/
def unaryIsOddBits (x : List Bool) : List Bool :=
  recBits (fun _ : Fin 0 → List Bool => [])
    (fun w => boolNot (w 1))
    (fun w => boolNot (w 1))
    x Fin.elim0

theorem unaryIsOddBits_eq (x : List Bool) :
    unaryIsOddBits x = if x.length % 2 = 1 then [true] else [] := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    have hstep : unaryIsOddBits (b :: xs) = boolNot (unaryIsOddBits xs) := by cases b <;> rfl
    rw [hstep, ih, List.length_cons]
    by_cases h : xs.length % 2 = 1
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega)]; rfl

@[bitpoly] theorem unaryIsOddBits_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool} (hx : BitPoly fx) :
    BitPoly (fun v => unaryIsOddBits (fx v)) := by
  have hcore : BitPoly (fun u : Fin 1 → List Bool => unaryIsOddBits (u 0)) := by
    refine (BitPoly.boundedRec 1 0 BitPoly.nil
      (BitPoly.boolNot (BitPoly.proj 1)) (BitPoly.boolNot (BitPoly.proj 1)) ?_).of_eq (fun u => by
        change recBits _ _ _ (u 0) (Fin.tail u) = recBits _ _ _ (u 0) Fin.elim0
        congr 1; funext i; exact Fin.elim0 i)
    intro clock e
    have he : e = Fin.elim0 := funext fun i => Fin.elim0 i
    subst he
    change (unaryIsOddBits clock).length ≤ 1 * (clock.length + tupleLen Fin.elim0 + 1) ^ 0
    rw [unaryIsOddBits_eq]; split_ifs <;> simp
  exact BitPoly.comp hcore (hs := fun _ v => fx v) (fun _ => hx)

/-- Pad/truncate bitstring `x` to length `n_u.length` with `false`s. -/
def padFalse (n_u x : List Bool) : List Bool :=
  buildRow (fun i_u => match nthBit x i_u with | true :: _ => true | _ => false) n_u

theorem padFalse_length (n_u x : List Bool) : (padFalse n_u x).length = n_u.length :=
  buildRow_length _ n_u

@[bitpoly] theorem padFalse_bitPoly {m : ℕ} {fn fx : (Fin m → List Bool) → List Bool}
    (hn : BitPoly fn) (hx : BitPoly fx) :
    BitPoly (fun v => padFalse (fn v) (fx v)) := by bitpoly

theorem readPaddedIdx_length_le (w_u table idx_u : List Bool) :
    (readPaddedIdx w_u table idx_u).length ≤ w_u.length := by
  unfold readPaddedIdx
  exact (countTrue_length_le _).trans (by simp [BitPolyArith.sliceAt])

/-- Unary subtraction `a - b` (dropping `b.length` elements from `a`). -/
def unarySub (a b : List Bool) : List Bool :=
  iterBits (fun _ s => s.tail) b [] a

private theorem list_drop_tail_eq (k : ℕ) (a : List Bool) : (a.drop k).tail = a.drop (k + 1) := by
  induction k generalizing a with
  | zero => cases a <;> rfl
  | succ k ih => cases a <;> simp [ih]

theorem unarySub_eq_drop (a b : List Bool) : unarySub a b = a.drop b.length := by
  unfold unarySub
  induction b with
  | nil => simp [iterBits_nil]
  | cons _ bs ih =>
    rw [iterBits_cons, ih, List.length_cons, list_drop_tail_eq]

@[bitpoly] theorem unarySub_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => unarySub (fa v) (fb v)) := by
  apply iterBits_bitPoly (BitPoly.tail (BitPoly.proj 1)) hb BitPoly.nil ha 1 1
  intro clock env init
  have h1 : (iterBits (fun _ s => s.tail) clock env init).length ≤ init.length := by
    induction clock with
    | nil => simp [iterBits_nil]
    | cons _ cs ih =>
      rw [iterBits_cons]
      cases h : iterBits (fun _ s => s.tail) cs env init with
      | nil => simp
      | cons _ xs => rw [h] at ih; simp at ih ⊢; omega
  simp; omega

theorem concatRows_length_const (f : List Bool → List Bool) (n_u : List Bool) (L : ℕ)
    (hf : ∀ x, (f x).length = L) : (concatRows f n_u).length = n_u.length * L := by
  induction n_u with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    simp only [concatRows, List.length_append, List.length_cons, ih, hf]
    ring

theorem firstIdxAux_snd_length_le (pred : List Bool → List Bool) (cl : List Bool) :
    (unpackSnd (firstIdxAux pred cl)).length ≤ cl.length := by
  induction cl with
  | nil => simp [firstIdxAux]
  | cons b cs ih =>
    unfold firstIdxAux
    simp only [List.length_cons]
    cases unpackFst (firstIdxAux pred cs) with
    | nil =>
      simp only [iteBits]
      cases pred cs with
      | nil => simp [iteBits]
      | cons b2 _ => cases b2 <;> simp [iteBits]
    | cons b1 _ =>
      cases b1
      · simp only [iteBits]
        cases pred cs with
        | nil => simp [iteBits]
        | cons b2 _ => cases b2 <;> simp [iteBits]
      · simp only [iteBits]; omega

/-- Unary `a % L` when `a < 2 * L` (and `0 < L`): `if a < L then a else a - L`. -/
def unaryModSmall (a L : List Bool) : List Bool :=
  iteBits (unaryLt a L) a (unarySub a L)

@[bitpoly] theorem unaryModSmall_bitPoly {m : ℕ} {fa fL : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hL : BitPoly fL) :
    BitPoly (fun v => unaryModSmall (fa v) (fL v)) := by bitpoly

/-! ## 2. Tree Paths (`pathToRootBits`) & Augmentation (`augmentAlongPathsBits`) -/

def pathToRootStep (env st : List Bool) : List Bool :=
  let m_u := unpackFst env
  let par := unpackSnd env
  let done := unpackFst st
  let rest := unpackSnd st
  let cur := unpackFst rest
  let rest2 := unpackSnd rest
  let len_u := unpackFst rest2
  let elems := unpackSnd rest2
  iteBits done st
    (let p := readPaddedIdx m_u par cur
     iteBits (unaryEq p cur)
       (packPair [true] (packPair cur (packPair len_u elems)))
       (packPair [] (packPair p (packPair (true :: len_u) (elems ++ padFalse m_u p)))))

@[bitpoly] theorem pathToRootStep_bitPoly :
    BitPoly (fun w : Fin 2 → List Bool => pathToRootStep (w 0) (w 1)) := by bitpoly

/-- `pathToRootBits m_u par x_u` returns `packPair pathLen_u pathElems` (matching `pathToRoot parent (6 * m) x`). -/
def pathToRootBits (m_u par x_u : List Bool) : List Bool :=
  let clock := m_u ++ m_u ++ m_u ++ m_u ++ m_u ++ m_u
  let env := packPair m_u par
  let init := packPair [] (packPair x_u (packPair [true] (padFalse m_u x_u)))
  let fin := iterBits pathToRootStep clock env init
  unpackSnd (unpackSnd fin)

@[bitpoly] theorem pathToRootBits_bitPoly {m : ℕ} {fm fpar fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hpar : BitPoly fpar) (hx : BitPoly fx) :
    BitPoly (fun v => pathToRootBits (fm v) (fpar v) (fx v)) := by
  have hclock := BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hm hm) hm) hm) hm) hm
  have henv := BitPoly.packPair hm hpar
  have hinit := BitPoly.packPair BitPoly.nil (BitPoly.packPair hx (BitPoly.packPair (BitPoly.const [true]) (padFalse_bitPoly hm hx)))
  have hiter : BitPoly (fun v => iterBits pathToRootStep
      (fm v ++ fm v ++ fm v ++ fm v ++ fm v ++ fm v)
      (packPair (fm v) (fpar v))
      (packPair [] (packPair (fx v) (packPair [true] (padFalse (fm v) (fx v)))))) := by
    apply iterBits_bitPoly pathToRootStep_bitPoly hclock henv hinit 10 2
    intro clock env init
    have hstep_add : ∀ e st, (pathToRootStep e st).length ≤ st.length + (3 * e.length + 7) := by
      intro e st
      have h1 := two_unpackFst_add_unpackSnd_le st
      have h2 := two_unpackFst_add_unpackSnd_le (unpackSnd st)
      have h3 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd st))
      have hm_le : (unpackFst e).length ≤ e.length := by
        have := two_unpackFst_add_unpackSnd_le e; omega
      have hp_le := readPaddedIdx_length_le (unpackFst e) (unpackSnd e) (unpackFst (unpackSnd st))
      unfold pathToRootStep
      cases unpackFst st with
      | cons b _ =>
        cases b
        · simp only [iteBits]
          cases unaryEq (readPaddedIdx (unpackFst e) (unpackSnd e) (unpackFst (unpackSnd st))) (unpackFst (unpackSnd st)) with
          | cons b2 _ =>
            cases b2
            · simp only [iteBits, packPair_length, List.length_nil, List.length_cons, List.length_append, padFalse_length]
              omega
            · simp only [iteBits, packPair_length, List.length_cons, List.length_nil]; omega
          | nil =>
            simp only [iteBits, packPair_length, List.length_nil, List.length_cons, List.length_append, padFalse_length]
            omega
        · simp only [iteBits]; omega
      | nil =>
        simp only [iteBits]
        cases unaryEq (readPaddedIdx (unpackFst e) (unpackSnd e) (unpackFst (unpackSnd st))) (unpackFst (unpackSnd st)) with
        | cons b2 _ =>
          cases b2
          · simp only [iteBits, packPair_length, List.length_nil, List.length_cons, List.length_append, padFalse_length]
            omega
          · simp only [iteBits, packPair_length, List.length_cons, List.length_nil]; omega
        | nil =>
          simp only [iteBits, packPair_length, List.length_nil, List.length_cons, List.length_append, padFalse_length]
          omega
    have hlin := iterBits_length_of_step_add (fun e => 3 * e.length + 7) hstep_add clock env init
    nlinarith
  exact BitPoly.unpackSnd (BitPoly.unpackSnd hiter)

/-- Look up partner of `x_u` along the odd pairs `[(p[1], p[2]), (p[3], p[4]), ...]` of a path `(pLen, pElems)`.
Returns `packPair found partner_u`. -/
def oddPairsLookupBits (m_u pLen pElems x_u : List Bool) : List Bool :=
  let idxRes := idxOfCycBits m_u pLen pElems x_u
  let found := unpackFst idxRes
  let idx := unpackSnd idxRes
  iteBits (boolAnd found (boolNot (unaryEq idx [])))
    (iteBits (unaryIsOddBits idx)
      (packPair [true] (readPaddedIdx m_u pElems (true :: idx)))
      (packPair [true] (readPaddedIdx m_u pElems idx.tail)))
    (packPair [] [])

@[bitpoly] theorem oddPairsLookupBits_bitPoly {m : ℕ} {fm fl fe fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hl : BitPoly fl) (he : BitPoly fe) (hx : BitPoly fx) :
    BitPoly (fun v => oddPairsLookupBits (fm v) (fl v) (fe v) (fx v)) := by bitpoly

/-- Augment `mate` table along `pathToRootBits m_u par u_u`, `pathToRootBits m_u par v_u`, and `(u_u, v_u)`. -/
def augmentAlongPathsBits (m_u mate par u_u v_u : List Bool) : List Bool :=
  let pu := pathToRootBits m_u par u_u
  let pv := pathToRootBits m_u par v_u
  let puLen := unpackFst pu; let puElems := unpackSnd pu
  let pvLen := unpackFst pv; let pvElems := unpackSnd pv
  concatRows (fun x_u =>
    let newM :=
      iteBits (unaryEq x_u u_u) v_u
        (iteBits (unaryEq x_u v_u) u_u
          (let lu := oddPairsLookupBits m_u puLen puElems x_u
           iteBits (unpackFst lu) (unpackSnd lu)
             (let lv := oddPairsLookupBits m_u pvLen pvElems x_u
              iteBits (unpackFst lv) (unpackSnd lv)
                (readPaddedIdx m_u mate x_u))))
    padFalse m_u newM) m_u

@[bitpoly] theorem augmentAlongPathsBits_bitPoly {m : ℕ} {fm fmate fpar fu fv : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hmate : BitPoly fmate) (hpar : BitPoly fpar) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => augmentAlongPathsBits (fm w) (fmate w) (fpar w) (fu w) (fv w)) := by bitpoly

/-! ## 3. Blossom Cycle Extraction (`findBlossomCycleBits`) & Contraction (`contractAdjBits`) -/

/-- Extract `(b_u, cycLen_u, cycElems)` matching `findBlossomCycle parent u v`. -/
def findBlossomCycleBits (m_u par u_u v_u : List Bool) : List Bool :=
  let pu := pathToRootBits m_u par u_u
  let pv := pathToRootBits m_u par v_u
  let puLen := unpackFst pu; let puElems := unpackSnd pu
  let pvLen := unpackFst pv; let pvElems := unpackSnd pv
  let findB := firstIdxAux (fun i_u => memCycBits m_u pvLen pvElems (readPaddedIdx m_u puElems i_u)) puLen
  let segULen := iteBits (unpackFst findB) (unpackSnd findB) []
  let b_u := iteBits (unpackFst findB) (readPaddedIdx m_u puElems segULen) u_u
  let findBV := idxOfCycBits m_u pvLen pvElems b_u
  let segVLen := iteBits (unpackFst findBV) (unpackSnd findBV) []
  let cycLen := true :: (segULen ++ segVLen)
  let segURev := concatRows (fun i_u =>
    padFalse m_u (readPaddedIdx m_u puElems (unarySub segULen (true :: i_u)))) segULen
  let segVElems := concatRows (fun i_u =>
    padFalse m_u (readPaddedIdx m_u pvElems i_u)) segVLen
  let cycElems := padFalse m_u b_u ++ segURev ++ segVElems
  packPair b_u (packPair cycLen cycElems)

@[bitpoly] theorem findBlossomCycleBits_bitPoly {m : ℕ} {fm fpar fu fv : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hpar : BitPoly fpar) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => findBlossomCycleBits (fm w) (fpar w) (fu w) (fv w)) := by
  have hpu := pathToRootBits_bitPoly hm hpar hu
  have hpv := pathToRootBits_bitPoly hm hpar hv
  have hpuL := BitPoly.unpackFst hpu; have hpuE := BitPoly.unpackSnd hpu
  have hpvL := BitPoly.unpackFst hpv; have hpvE := BitPoly.unpackSnd hpv
  have hfindB := firstIdxAux_bitPoly
    (memCycBits_bitPoly (lift1 hm) (lift1 hpvL) (lift1 hpvE)
      (readPaddedIdx_bitPoly (lift1 hm) (lift1 hpuE) (BitPoly.proj 0))) hpuL
  have hsegUL := iteBits_bitPoly (BitPoly.unpackFst hfindB) (BitPoly.unpackSnd hfindB) BitPoly.nil
  have hb := iteBits_bitPoly (BitPoly.unpackFst hfindB) (readPaddedIdx_bitPoly hm hpuE hsegUL) hu
  have hfindBV := idxOfCycBits_bitPoly hm hpvL hpvE hb
  have hsegVL := iteBits_bitPoly (BitPoly.unpackFst hfindBV) (BitPoly.unpackSnd hfindBV) BitPoly.nil
  have hcycL := BitPoly.cons true (BitPoly.append hsegUL hsegVL)
  have hsegURev := concatRows_bitPoly
    (padFalse_bitPoly (lift1 hm) (readPaddedIdx_bitPoly (lift1 hm) (lift1 hpuE)
      (unarySub_bitPoly (lift1 hsegUL) (BitPoly.cons true (BitPoly.proj 0))))) hsegUL
  have hsegVE := concatRows_bitPoly
    (padFalse_bitPoly (lift1 hm) (readPaddedIdx_bitPoly (lift1 hm) (lift1 hpvE) (BitPoly.proj 0))) hsegVL
  have hcycE := BitPoly.append (BitPoly.append (padFalse_bitPoly hm hb) hsegURev) hsegVE
  exact BitPoly.packPair hb (BitPoly.packPair hcycL hcycE)

/-- Contracted adjacency matrix matching `Edmonds.contractAdj`. -/
def contractAdjBits (m_u act cadj cycLen cycElems b_u : List Bool) : List Bool :=
  concatRows (fun x_u =>
    buildRow (fun y_u =>
      let bit :=
        iteBits (unaryEq x_u y_u) []
          (iteBits (unaryEq x_u b_u)
            (boolAnd (boolAnd (unpackFst (firstIdxAux (fun i_u =>
              adjGetBits m_u cadj (readPaddedIdx m_u cycElems i_u) y_u) cycLen))
              (boolNot (memCycBits m_u cycLen cycElems y_u))) (nthBit act y_u))
            (iteBits (unaryEq y_u b_u)
              (boolAnd (boolAnd (unpackFst (firstIdxAux (fun i_u =>
                adjGetBits m_u cadj x_u (readPaddedIdx m_u cycElems i_u)) cycLen))
                (boolNot (memCycBits m_u cycLen cycElems x_u))) (nthBit act x_u))
              (boolAnd (boolAnd (boolAnd (boolAnd (adjGetBits m_u cadj x_u y_u)
                (boolNot (memCycBits m_u cycLen cycElems x_u)))
                (boolNot (memCycBits m_u cycLen cycElems y_u)))
                (nthBit act x_u)) (nthBit act y_u))))
      match bit with | true :: _ => true | _ => false) m_u) m_u

@[bitpoly] theorem contractAdjBits_bitPoly {m : ℕ} {fm fact fcadj fcl fce fb : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hact : BitPoly fact) (hcadj : BitPoly fcadj)
    (hcl : BitPoly fcl) (hce : BitPoly fce) (hb : BitPoly fb) :
    BitPoly (fun w => contractAdjBits (fm w) (fact w) (fcadj w) (fcl w) (fce w) (fb w)) := by bitpoly

/-! ## 4. Odd-Cycle Lifting (`liftOneBlossomBits` & `liftBlossomStackBits`) -/

/-- Factor-critical odd-cycle partner matching `Edmonds.cyclePartner`. -/
def cyclePartnerBits (m_u cycLen cycElems idx_u x_u : List Bool) : List Bool :=
  iteBits (unaryEq cycLen []) x_u
    (let posRes := idxOfCycBits m_u cycLen cycElems x_u
     iteBits (boolNot (unpackFst posRes)) x_u
       (let p := unpackSnd posRes
        let d := unaryModSmall (unarySub (p ++ cycLen) idx_u) cycLen
        iteBits (unaryEq d []) x_u
          (iteBits (unaryIsOddBits d)
            (readPaddedIdx m_u cycElems (unaryModSmall (true :: p) cycLen))
            (readPaddedIdx m_u cycElems (unaryModSmall (unarySub (p ++ cycLen) [true]) cycLen)))))

@[bitpoly] theorem cyclePartnerBits_bitPoly {m : ℕ} {fm fl fe fi fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hl : BitPoly fl) (he : BitPoly fe) (hi : BitPoly fi) (hx : BitPoly fx) :
    BitPoly (fun w => cyclePartnerBits (fm w) (fl w) (fe w) (fi w) (fx w)) := by bitpoly

/-- Lift a matching table across one blossom record `packPair b_u (packPair (packPair cycLen cycElems) preAdj)`. -/
def liftOneBlossomBits (m_u rec mate : List Bool) : List Bool :=
  let b_u := unpackFst rec
  let r1 := unpackSnd rec
  let cycPair := unpackFst r1
  let preAdj := unpackSnd r1
  let cycLen := unpackFst cycPair
  let cycElems := unpackSnd cycPair
  let partner := readPaddedIdx m_u mate b_u
  let isExp := unaryEq partner b_u
  let findE := firstIdxAux (fun i_u => adjGetBits m_u preAdj (readPaddedIdx m_u cycElems i_u) partner) cycLen
  let entryIdx := iteBits isExp [] (iteBits (unpackFst findE) (unpackSnd findE) [])
  let entryV := iteBits (unaryLt entryIdx cycLen) (readPaddedIdx m_u cycElems entryIdx) b_u
  concatRows (fun x_u =>
    let newM :=
      iteBits (memCycBits m_u cycLen cycElems x_u)
        (iteBits (unaryEq x_u entryV)
          (iteBits isExp x_u partner)
          (cyclePartnerBits m_u cycLen cycElems entryIdx x_u))
        (iteBits (boolAnd (boolNot isExp) (unaryEq x_u partner))
          entryV
          (readPaddedIdx m_u mate x_u))
    padFalse m_u newM) m_u

@[bitpoly] theorem liftOneBlossomBits_bitPoly {m : ℕ} {fm frec fmate : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hrec : BitPoly frec) (hmate : BitPoly fmate) :
    BitPoly (fun w => liftOneBlossomBits (fm w) (frec w) (fmate w)) := by bitpoly

/-- One step of popping and lifting from the blossom stack `packPair blossoms mate`. -/
def liftStackStep (m_u st : List Bool) : List Bool :=
  let blossoms := unpackFst st
  let mate := unpackSnd st
  iteBits (unaryEq blossoms []) st
    (let brec := unpackFst blossoms
     let rest := unpackSnd blossoms
     packPair rest (liftOneBlossomBits m_u brec mate))

@[bitpoly] theorem liftStackStep_bitPoly :
    BitPoly (fun w : Fin 2 → List Bool => liftStackStep (w 0) (w 1)) := by bitpoly

def liftBlossomStackBits (m_u blossoms mate : List Bool) : List Bool :=
  let clock := true :: (m_u ++ m_u ++ m_u)
  unpackSnd (iterBits liftStackStep clock m_u (packPair blossoms mate))

@[bitpoly] theorem liftBlossomStackBits_bitPoly {m : ℕ} {fm fbl fmate : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hbl : BitPoly fbl) (hmate : BitPoly fmate) :
    BitPoly (fun w => liftBlossomStackBits (fm w) (fbl w) (fmate w)) := by
  have hclock := BitPoly.cons true (BitPoly.append (BitPoly.append hm hm) hm)
  have hinit := BitPoly.packPair hbl hmate
  have hiter : BitPoly (fun w => iterBits liftStackStep (true :: (fm w ++ fm w ++ fm w)) (fm w) (packPair (fbl w) (fmate w))) := by
    apply iterBits_bitPoly liftStackStep_bitPoly hclock hm hinit 10 3
    intro clock m_u init
    have hstep_add : ∀ e st, (liftStackStep e st).length ≤ st.length + (e.length * e.length + 2) := by
      intro e st
      have h1 := two_unpackFst_add_unpackSnd_le st
      have h2 := two_unpackFst_add_unpackSnd_le (unpackFst st)
      have hlift_len : ∀ r mt, (liftOneBlossomBits e r mt).length = e.length * e.length := fun r mt => by
        unfold liftOneBlossomBits; dsimp only
        exact concatRows_length_const _ _ e.length (fun _ => padFalse_length _ _)
      unfold liftStackStep; dsimp only
      cases unaryEq (unpackFst st) [] with
      | nil => simp only [iteBits, packPair_length, hlift_len]; omega
      | cons b _ =>
        cases b
        · simp only [iteBits, packPair_length, hlift_len]; omega
        · simp only [iteBits]; omega
    have hlin := iterBits_length_of_step_add (fun e => e.length * e.length + 2) hstep_add clock m_u init
    set N := clock.length + m_u.length + init.length + 1
    have h1 : m_u.length * m_u.length + 2 ≤ 3 * (N * N) := by
      have : m_u.length * m_u.length ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
      have : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      omega
    have h2 : clock.length * (m_u.length * m_u.length + 2) ≤ N * (3 * (N * N)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : init.length ≤ N * (N * N) := by
      have : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      exact (by omega : init.length ≤ N).trans (Nat.le_mul_of_pos_right N this)
    have hmul3 : N * (3 * (N * N)) = 3 * (N * (N * N)) := by ring
    have hpow : N ^ 3 = N * (N * N) := by ring
    rw [hpow]; omega
  exact BitPoly.unpackSnd hiter

/-! ## 5. Flat-Loop Blossom Step (`blossomStepBits`), `edmondsAugmentBits`, `edmondsHasPerfectMatchingBits` -/

/-- Find first active edge `(u, v)` with `u ∈ S`, `v ∉ T`:
returns `packPair found (packPair u_u v_u)`. -/
def findActiveEdgeBits (m_u act cadj inS inT : List Bool) : List Bool :=
  let outer := firstIdxAux (fun u_u =>
    boolAnd (boolAnd (nthBit act u_u) (nthBit inS u_u))
      (unpackFst (firstIdxAux (fun v_u =>
        boolAnd (boolAnd (nthBit act v_u) (boolNot (nthBit inT v_u))) (adjGetBits m_u cadj u_u v_u)) m_u))) m_u
  let found := unpackFst outer
  let u_u := unpackSnd outer
  let inner := firstIdxAux (fun v_u =>
    boolAnd (boolAnd (nthBit act v_u) (boolNot (nthBit inT v_u))) (adjGetBits m_u cadj u_u v_u)) m_u
  packPair found (packPair u_u (unpackSnd inner))

@[bitpoly] theorem findActiveEdgeBits_bitPoly {m : ℕ} {fm fact fcadj fS fT : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hact : BitPoly fact) (hcadj : BitPoly fcadj) (hS : BitPoly fS) (hT : BitPoly fT) :
    BitPoly (fun w => findActiveEdgeBits (fm w) (fact w) (fcadj w) (fS w) (fT w)) := by bitpoly

/-- Pack the 9-field blossom search state:
`packPair status (packPair act (packPair cadj (packPair cmate (packPair inS (packPair inT (packPair par (packPair rt blossoms)))))))`.
`status`: `[]` = running, `packPair [true] (packPair u v)` = augment, `[false]` = stuck. -/
def packBlossomSt (status act cadj cmate inS inT par rt blossoms : List Bool) : List Bool :=
  packPair status (packPair act (packPair cadj (packPair cmate (packPair inS
    (packPair inT (packPair par (packPair rt blossoms)))))))

@[bitpoly] theorem packBlossomSt_bitPoly {m : ℕ}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 : (Fin m → List Bool) → List Bool}
    (h0 : BitPoly f0) (h1 : BitPoly f1) (h2 : BitPoly f2) (h3 : BitPoly f3) (h4 : BitPoly f4)
    (h5 : BitPoly f5) (h6 : BitPoly f6) (h7 : BitPoly f7) (h8 : BitPoly f8) :
    BitPoly (fun w => packBlossomSt (f0 w) (f1 w) (f2 w) (f3 w) (f4 w) (f5 w) (f6 w) (f7 w) (f8 w)) := by bitpoly

/-- Case 3 core: contract blossom given precomputed `bc = (b_u, (cycLen, cycElems))`. -/
def blossomContractCore (m_u act cadj cmate inS inT par rt blossoms bc : List Bool) : List Bool :=
  let b_u := unpackFst bc
  let cycPair := unpackSnd bc
  let cycLen := unpackFst cycPair
  let cycElems := unpackSnd cycPair
  let act' := buildRow (fun x_u =>
    match boolAnd (nthBit act x_u)
      (boolOr (unaryEq x_u b_u) (boolNot (memCycBits m_u cycLen cycElems x_u))) with
    | true :: _ => true | _ => false) m_u
  let cadj' := contractAdjBits m_u act cadj cycLen cycElems b_u
  let cmate' := concatRows (fun x_u =>
    padFalse m_u (iteBits (boolAnd (memCycBits m_u cycLen cycElems x_u) (boolNot (unaryEq x_u b_u)))
      x_u (readPaddedIdx m_u cmate x_u))) m_u
  let inS' := buildRow (fun x_u =>
    match iteBits (memCycBits m_u cycLen cycElems x_u) (unaryEq x_u b_u) (nthBit inS x_u) with
    | true :: _ => true | _ => false) m_u
  let inT' := buildRow (fun x_u =>
    match iteBits (memCycBits m_u cycLen cycElems x_u) [] (nthBit inT x_u) with
    | true :: _ => true | _ => false) m_u
  let par' := concatRows (fun x_u =>
    padFalse m_u (iteBits (memCycBits m_u cycLen cycElems x_u)
      (iteBits (unaryEq x_u b_u) (readPaddedIdx m_u par b_u) x_u)
      (iteBits (boolAnd (nthBit inT x_u) (memCycBits m_u cycLen cycElems (readPaddedIdx m_u par x_u)))
        b_u (readPaddedIdx m_u par x_u)))) m_u
  let cadjCap := padFalse (concatRows (fun _ => m_u) m_u) cadj
  let brec := packPair b_u (packPair cycPair cadjCap)
  packBlossomSt [] act' cadj' cmate' inS' inT' par' rt (packPair brec blossoms)

@[bitpoly] theorem blossomContractCore_bitPoly :
    BitPoly (fun w : Fin 10 → List Bool =>
      blossomContractCore (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9)) := by bitpoly

/-- Case 3 helper: contract blossom in place and push blossom record. -/
def blossomContractBits (m_u act cadj cmate inS inT par rt blossoms u_u v_u : List Bool) : List Bool :=
  blossomContractCore m_u act cadj cmate inS inT par rt blossoms (findBlossomCycleBits m_u par u_u v_u)

@[bitpoly] theorem blossomContractBits_bitPoly {m : ℕ}
    {fm fact fcadj fcmate fS fT fpar frt fbl fu fv : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hact : BitPoly fact) (hcadj : BitPoly fcadj) (hcmate : BitPoly fcmate)
    (hS : BitPoly fS) (hT : BitPoly fT) (hpar : BitPoly fpar) (hrt : BitPoly frt)
    (hbl : BitPoly fbl) (hu : BitPoly fu) (hv : BitPoly fv) :
    BitPoly (fun w => blossomContractBits (fm w) (fact w) (fcadj w) (fcmate w)
      (fS w) (fT w) (fpar w) (frt w) (fbl w) (fu w) (fv w)) := by
  have hbc := findBlossomCycleBits_bitPoly hm hpar hu hv
  refine (BitPoly.comp blossomContractCore_bitPoly
    (hs := fun j w =>
      if j.val = 0 then fm w else if j.val = 1 then fact w else if j.val = 2 then fcadj w
      else if j.val = 3 then fcmate w else if j.val = 4 then fS w else if j.val = 5 then fT w
      else if j.val = 6 then fpar w else if j.val = 7 then frt w else if j.val = 8 then fbl w
      else findBlossomCycleBits (fm w) (fpar w) (fu w) (fv w)) ?_).of_eq fun _ => rfl
  intro j; fin_cases j
  · exact hm
  · exact hact
  · exact hcadj
  · exact hcmate
  · exact hS
  · exact hT
  · exact hpar
  · exact hrt
  · exact hbl
  · exact hbc

/-- One step of Edmonds' flat-loop blossom search (`blossomStepBits`). -/
def blossomStepBits (m_u st : List Bool) : List Bool :=
  let status := unpackFst st
  let r1 := unpackSnd st; let act := unpackFst r1
  let r2 := unpackSnd r1; let cadj := unpackFst r2
  let r3 := unpackSnd r2; let cmate := unpackFst r3
  let r4 := unpackSnd r3; let inS := unpackFst r4
  let r5 := unpackSnd r4; let inT := unpackFst r5
  let r6 := unpackSnd r5; let par := unpackFst r6
  let r7 := unpackSnd r6; let rt := unpackFst r7; let blossoms := unpackSnd r7
  iteBits (boolNot (unaryEq status [])) st
    (let fe := findActiveEdgeBits m_u act cadj inS inT
     iteBits (boolNot (unpackFst fe))
       (packBlossomSt [false] act cadj cmate inS inT par rt blossoms)
       (let u_u := unpackFst (unpackSnd fe)
        let v_u := unpackSnd (unpackSnd fe)
        iteBits (boolNot (nthBit inS v_u))
          (let w_u := readPaddedIdx m_u cmate v_u
           let rtu := readPaddedIdx m_u rt u_u
           let inT' := maskWithBit m_u inT v_u
           let inS' := maskWithBit m_u inS w_u
           let par' := concatRows (fun x_u =>
             padFalse m_u (iteBits (unaryEq x_u v_u) u_u
               (iteBits (unaryEq x_u w_u) v_u (readPaddedIdx m_u par x_u)))) m_u
           let rt' := concatRows (fun x_u =>
             padFalse m_u (iteBits (boolOr (unaryEq x_u v_u) (unaryEq x_u w_u)) rtu
               (readPaddedIdx m_u rt x_u))) m_u
           packBlossomSt [] act cadj cmate inS' inT' par' rt' blossoms)
          (let rtu := readPaddedIdx m_u rt u_u
           let rtv := readPaddedIdx m_u rt v_u
           iteBits (boolNot (unaryEq rtu rtv))
             (packBlossomSt (packPair [true] (packPair u_u v_u)) act cadj cmate inS inT par rt blossoms)
             (blossomContractBits m_u act cadj cmate inS inT par rt blossoms u_u v_u))))

@[bitpoly] theorem blossomStepBits_bitPoly :
    BitPoly (fun w : Fin 2 → List Bool => blossomStepBits (w 0) (w 1)) := by bitpoly

/-- Initial bit-level blossom state for `(m_u, adj, mate)`. -/
def initBlossomStateBits (m_u adj mate : List Bool) : List Bool :=
  let act := List.replicate m_u.length true
  let inS := buildRow (fun x_u =>
    match unaryEq (readPaddedIdx m_u mate x_u) x_u with | true :: _ => true | _ => false) m_u
  let inT := List.replicate m_u.length false
  let idTab := concatRows (fun x_u => padFalse m_u x_u) m_u
  packBlossomSt [] act adj mate inS inT idTab idTab []

@[bitpoly] theorem initBlossomStateBits_bitPoly {m : ℕ} {fm fadj fmate : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hadj : BitPoly fadj) (hmate : BitPoly fmate) :
    BitPoly (fun w => initBlossomStateBits (fm w) (fadj w) (fmate w)) := by
  have hact := buildRow_bitPoly (BitPoly.const [true]) hm
  have hS := buildRow_bitPoly (BitPoly.unaryEq (readPaddedIdx_bitPoly (lift1 hm) (lift1 hmate) (BitPoly.proj 0)) (BitPoly.proj 0)) hm
  have hT := buildRow_bitPoly BitPoly.nil hm
  have hid := concatRows_bitPoly (padFalse_bitPoly (lift1 hm) (BitPoly.proj 0)) hm
  have hres := BitPoly.packPair BitPoly.nil (BitPoly.packPair hact (BitPoly.packPair hadj
    (BitPoly.packPair hmate (BitPoly.packPair hS (BitPoly.packPair hT
      (BitPoly.packPair hid (BitPoly.packPair hid BitPoly.nil)))))))
  refine hres.of_eq fun w => ?_
  have hconst : ∀ (b : Bool) (xs : List Bool), buildRow (fun _ => b) xs = List.replicate xs.length b := by
    intro b xs
    have haux : buildRowAux (fun _ => b) xs = List.replicate xs.length b := by
      induction xs with
      | nil => rfl
      | cons _ cs ih => simp [buildRowAux, ih, List.replicate_succ]
    simp [buildRow, haux]
  have h1 := hconst true (fm w)
  have h2 := hconst false (fm w)
  simp only [initBlossomStateBits, packBlossomSt, ← h1, ← h2]
  rfl

/-- One augmentation phase (`edmondsAugmentBits`), returning the updated `mate` table
(unchanged if no augmenting path exists). -/
def edmondsAugmentStepBits (env mate : List Bool) : List Bool :=
  let m_u := unpackFst env
  let adj := unpackSnd env
  let clock := true :: (m_u ++ m_u ++ m_u)
  let fin := iterBits blossomStepBits clock m_u (initBlossomStateBits m_u adj mate)
  let status := unpackFst fin
  let r1 := unpackSnd fin
  let r2 := unpackSnd r1
  let r3 := unpackSnd r2; let cmate := unpackFst r3
  let r4 := unpackSnd r3
  let r5 := unpackSnd r4
  let r6 := unpackSnd r5; let par := unpackFst r6
  let r7 := unpackSnd r6; let blossoms := unpackSnd r7
  iteBits (unpackFst status)
    (let uv := unpackSnd status
     let u_u := unpackFst uv; let v_u := unpackSnd uv
     liftBlossomStackBits m_u blossoms (augmentAlongPathsBits m_u cmate par u_u v_u))
    mate

private theorem findBlossomCycleBits_len_le (m_u par u_u v_u : List Bool) :
    (findBlossomCycleBits m_u par u_u v_u).length ≤
      2 * (u_u.length + m_u.length) + 2 * (12 * m_u.length + 2) + (12 * m_u.length + 3) * m_u.length + 20 := by
  -- Bound each root path first; the cycle estimate then follows from these bounds.
  have hptr_len : ∀ x_u, (unpackFst (pathToRootBits m_u par x_u)).length ≤ 6 * m_u.length + 1 := by
    intro x_u
    unfold pathToRootBits
    have hinv : ∀ (ck : List Bool) (d c l e : List Bool),
        (unpackFst (unpackSnd (unpackSnd (iterBits pathToRootStep ck (packPair m_u par) (packPair d (packPair c (packPair l e))))))).length ≤
          l.length + ck.length := by
      intro ck
      induction ck with
      | nil => intro d c l e; simp [iterBits_nil]
      | cons b cs ih =>
        intro d c l e
        rw [iterBits_cons, List.length_cons]
        have h1 := ih d c l e
        set st := iterBits pathToRootStep cs (packPair m_u par) (packPair d (packPair c (packPair l e)))
        unfold pathToRootStep
        simp only [unpackFst_packPair, unpackSnd_packPair]
        cases unpackFst st with
        | cons bd _ =>
          cases bd
          · simp only [iteBits]
            cases unaryEq (readPaddedIdx m_u par (unpackFst (unpackSnd st))) (unpackFst (unpackSnd st)) with
            | nil => simp only [iteBits, unpackFst_packPair, unpackSnd_packPair, List.length_cons]; omega
            | cons bq _ =>
              cases bq
              · simp only [iteBits, unpackFst_packPair, unpackSnd_packPair, List.length_cons]; omega
              · simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]; omega
          · simp only [iteBits]; omega
        | nil =>
          simp only [iteBits]
          cases unaryEq (readPaddedIdx m_u par (unpackFst (unpackSnd st))) (unpackFst (unpackSnd st)) with
          | nil => simp only [iteBits, unpackFst_packPair, unpackSnd_packPair, List.length_cons]; omega
          | cons bq _ =>
            cases bq
            · simp only [iteBits, unpackFst_packPair, unpackSnd_packPair, List.length_cons]; omega
            · simp only [iteBits, unpackFst_packPair, unpackSnd_packPair]; omega
    have h2 := hinv (m_u ++ m_u ++ m_u ++ m_u ++ m_u ++ m_u) [] x_u [true] (padFalse m_u x_u)
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    dsimp only; omega
  unfold findBlossomCycleBits
  set pu := pathToRootBits m_u par u_u
  set pv := pathToRootBits m_u par v_u
  have hpuL : (unpackFst pu).length ≤ 6 * m_u.length + 1 := hptr_len u_u
  have hpvL : (unpackFst pv).length ≤ 6 * m_u.length + 1 := hptr_len v_u
  have hfindB_le : (unpackSnd (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu))).length ≤ (unpackFst pu).length :=
    firstIdxAux_snd_length_le _ _
  have hsegUL : (iteBits (unpackFst (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu)))
      (unpackSnd (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu))) []).length ≤ 6 * m_u.length + 1 := by
    cases unpackFst (firstIdxAux _ _) with
    | nil => simp [iteBits]
    | cons b _ => cases b <;> simp [iteBits] <;> omega
  have hb_le : ∀ z, (iteBits (unpackFst (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu)))
      (readPaddedIdx m_u (unpackSnd pu) z) u_u).length ≤ u_u.length + m_u.length := by
    intro z
    have hr := readPaddedIdx_length_le m_u (unpackSnd pu) z
    apply iteBits_length_le
    · omega
    · simp
  have hb_le' := hb_le (iteBits (unpackFst (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu)))
      (unpackSnd (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu))) [])
  have hsegVL : ∀ b_u, (iteBits (unpackFst (idxOfCycBits m_u (unpackFst pv) (unpackSnd pv) b_u))
      (unpackSnd (idxOfCycBits m_u (unpackFst pv) (unpackSnd pv) b_u)) []).length ≤ 6 * m_u.length + 1 := by
    intro b_u
    have h1 : (unpackSnd (idxOfCycBits m_u (unpackFst pv) (unpackSnd pv) b_u)).length ≤ (unpackFst pv).length :=
      firstIdxAux_snd_length_le (fun i_u => unaryEq (readPaddedIdx m_u (unpackSnd pv) i_u) b_u) (unpackFst pv)
    apply iteBits_length_le
    · omega
    · simp
  have h1 := hsegVL (iteBits (unpackFst (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu)))
      (readPaddedIdx m_u (unpackSnd pu) (iteBits (unpackFst (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu)))
      (unpackSnd (firstIdxAux (fun i_u => memCycBits m_u (unpackFst pv) (unpackSnd pv)
      (readPaddedIdx m_u (unpackSnd pu) i_u)) (unpackFst pu))) [])) u_u)
  have hpad : ∀ z, (padFalse m_u z).length = m_u.length := fun _ => padFalse_length _ _
  simp only [packPair_length, List.length_cons, List.length_append, hpad,
    concatRows_length_const _ _ m_u.length (fun _ => hpad _)]
  nlinarith

private theorem blossomContractBits_len (m_u act cadj cmate inS inT par rt blossoms u_u v_u : List Bool)
    (hu : u_u.length ≤ m_u.length) :
    (blossomContractBits m_u act cadj cmate inS inT par rt blossoms u_u v_u).length ≤
      2 * rt.length + blossoms.length + (300 * ((m_u.length + 1) * (m_u.length + 1)) + 200) := by
  have hbuild : ∀ (f : List Bool → Bool), (buildRow f m_u).length = m_u.length := fun _ => buildRow_length _ _
  have hcadj3 : (contractAdjBits m_u act cadj
      (unpackFst (unpackSnd (findBlossomCycleBits m_u par u_u v_u)))
      (unpackSnd (unpackSnd (findBlossomCycleBits m_u par u_u v_u)))
      (unpackFst (findBlossomCycleBits m_u par u_u v_u))).length = m_u.length * m_u.length := by
    unfold contractAdjBits
    exact concatRows_length_const _ _ m_u.length (fun _ => buildRow_length _ _)
  have hmul : (concatRows (fun _ => m_u) m_u).length = m_u.length * m_u.length :=
    concatRows_length_const _ _ m_u.length (fun _ => rfl)
  have hbc := findBlossomCycleBits_len_le m_u par u_u v_u
  have hbc2 := two_unpackFst_add_unpackSnd_le (findBlossomCycleBits m_u par u_u v_u)
  unfold blossomContractBits blossomContractCore; dsimp only
  simp only [packBlossomSt, packPair_length, hbuild, hcadj3, padFalse_length, hmul,
    concatRows_length_const _ _ m_u.length (fun _ => padFalse_length _ _), List.length_nil]
  nlinarith

private theorem blossomStepBits_len_add (m_u st : List Bool) :
    (blossomStepBits m_u st).length ≤ st.length + (300 * ((m_u.length + 1) * (m_u.length + 1)) + 200) := by
  have h0 := two_unpackFst_add_unpackSnd_le st
  have h1 := two_unpackFst_add_unpackSnd_le (unpackSnd st)
  have h2 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd st))
  have h3 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd (unpackSnd st)))
  have h4 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))
  have h5 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
  have h6 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))
  have h7 := two_unpackFst_add_unpackSnd_le (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))
  have hrt_bl : 2 * (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))).length +
      (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))).length ≤ st.length := by
    omega
  have hmask : ∀ (bs idx : List Bool), (maskWithBit m_u bs idx).length = m_u.length := fun _ _ => by
    unfold maskWithBit; exact buildRow_length _ _
  unfold blossomStepBits; dsimp only
  apply iteBits_length_le
  · omega
  · apply iteBits_length_le
    · simp only [packBlossomSt, packPair_length, List.length_cons, List.length_nil]; nlinarith
    · apply iteBits_length_le
      · simp only [packBlossomSt, packPair_length, hmask,
          concatRows_length_const _ _ m_u.length (fun _ => padFalse_length _ _), List.length_nil]
        nlinarith
      · have hfe_u : (unpackFst (unpackSnd (findActiveEdgeBits m_u (unpackFst (unpackSnd st))
            (unpackFst (unpackSnd (unpackSnd st)))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))))).length ≤ m_u.length := by
          unfold findActiveEdgeBits; simp only [unpackSnd_packPair, unpackFst_packPair]
          exact firstIdxAux_snd_length_le _ _
        have hfe_v : (unpackSnd (unpackSnd (findActiveEdgeBits m_u (unpackFst (unpackSnd st))
            (unpackFst (unpackSnd (unpackSnd st)))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))))).length ≤ m_u.length := by
          unfold findActiveEdgeBits; simp only [unpackSnd_packPair]
          exact firstIdxAux_snd_length_le _ _
        apply iteBits_length_le
        · simp only [packBlossomSt, packPair_length, List.length_cons, List.length_nil]
          nlinarith
        · have hc := blossomContractBits_len m_u
            (unpackFst (unpackSnd st))
            (unpackFst (unpackSnd (unpackSnd st)))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd st))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))
            (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))))
            (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))))))
            (unpackFst (unpackSnd (findActiveEdgeBits m_u (unpackFst (unpackSnd st))
              (unpackFst (unpackSnd (unpackSnd st)))
              (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
              (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))))
            (unpackSnd (unpackSnd (findActiveEdgeBits m_u (unpackFst (unpackSnd st))
              (unpackFst (unpackSnd (unpackSnd st)))
              (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))
              (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st)))))))))
            hfe_u
          exact hc.trans (Nat.add_le_add_right hrt_bl _)

private theorem edmondsAugment_iter_len (clock m_u init : List Bool) :
    (iterBits blossomStepBits clock m_u init).length ≤ 600 * (clock.length + m_u.length + init.length + 1) ^ 3 := by
  have hlin := @iterBits_length_of_step_add blossomStepBits
    (fun e => 300 * ((e.length + 1) * (e.length + 1)) + 200) blossomStepBits_len_add clock m_u init
  refine hlin.trans ?_
  generalize clock.length = c
  generalize m_u.length = m
  generalize init.length = i
  set N := c + m + i + 1
  have hN1 : 1 ≤ N := by omega
  have hNN1 : 1 ≤ N * N := Nat.mul_pos hN1 hN1
  have hsq : (m + 1) * (m + 1) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have h1 : 300 * ((m + 1) * (m + 1)) + 200 ≤ 500 * (N * N) := by omega
  have h2 : c * (300 * ((m + 1) * (m + 1)) + 200) ≤ N * (500 * (N * N)) :=
    Nat.mul_le_mul (by omega) h1
  have hmul500 : N * (500 * (N * N)) = 500 * (N * (N * N)) := by ring
  have h3 : i ≤ N * (N * N) := (by omega : i ≤ N).trans (Nat.le_mul_of_pos_right N hNN1)
  have hpow : N ^ 3 = N * (N * N) := by ring
  rw [hpow]; omega

@[bitpoly] theorem edmondsAugmentStepBits_bitPoly :
    BitPoly (fun w : Fin 2 → List Bool => edmondsAugmentStepBits (w 0) (w 1)) := by
  have hm := BitPoly.unpackFst (BitPoly.proj (m := 2) 0)
  have hadj := BitPoly.unpackSnd (BitPoly.proj (m := 2) 0)
  have hmate := BitPoly.proj (m := 2) 1
  have hclock := BitPoly.cons true (BitPoly.append (BitPoly.append hm hm) hm)
  have hinit := initBlossomStateBits_bitPoly hm hadj hmate
  have hfin : BitPoly (fun w : Fin 2 → List Bool =>
      iterBits blossomStepBits (true :: (unpackFst (w 0) ++ unpackFst (w 0) ++ unpackFst (w 0)))
        (unpackFst (w 0)) (initBlossomStateBits (unpackFst (w 0)) (unpackSnd (w 0)) (w 1))) := by
    exact iterBits_bitPoly blossomStepBits_bitPoly hclock hm hinit 600 3 edmondsAugment_iter_len
  have hstat := BitPoly.unpackFst hfin
  have hr1 := BitPoly.unpackSnd hfin
  have hr2 := BitPoly.unpackSnd hr1
  have hr3 := BitPoly.unpackSnd hr2; have hcmate := BitPoly.unpackFst hr3
  have hr4 := BitPoly.unpackSnd hr3
  have hr5 := BitPoly.unpackSnd hr4
  have hr6 := BitPoly.unpackSnd hr5; have hpar := BitPoly.unpackFst hr6
  have hr7 := BitPoly.unpackSnd hr6; have hbl := BitPoly.unpackSnd hr7
  have huv := BitPoly.unpackSnd hstat
  exact iteBits_bitPoly (BitPoly.unpackFst hstat)
    (liftBlossomStackBits_bitPoly hm hbl
      (augmentAlongPathsBits_bitPoly hm hcmate hpar (BitPoly.unpackFst huv) (BitPoly.unpackSnd huv)))
    hmate

private theorem liftOneBlossomBits_length (m_u brec mate : List Bool) :
    (liftOneBlossomBits m_u brec mate).length = m_u.length * m_u.length := by
  unfold liftOneBlossomBits; dsimp only
  exact concatRows_length_const _ _ m_u.length (fun _ => padFalse_length _ _)

private theorem liftBlossomStackBits_length_of_len (m_u blossoms mate : List Bool)
    (hmate : mate.length = m_u.length * m_u.length) :
    (liftBlossomStackBits m_u blossoms mate).length = m_u.length * m_u.length := by
  unfold liftBlossomStackBits
  have hinv : ∀ (ck : List Bool) (st : List Bool),
      (unpackSnd st).length = m_u.length * m_u.length →
      (unpackSnd (iterBits liftStackStep ck m_u st)).length = m_u.length * m_u.length := by
    intro ck
    induction ck with
    | nil => intro st h; simpa [iterBits_nil] using h
    | cons b cs ih =>
      intro st h
      rw [iterBits_cons]
      have h1 := ih st h
      set st' := iterBits liftStackStep cs m_u st
      unfold liftStackStep; dsimp only
      cases unaryEq (unpackFst st') [] with
      | nil =>
        simp only [iteBits, unpackSnd_packPair]
        exact liftOneBlossomBits_length _ _ _
      | cons bv _ =>
        cases bv
        · simp only [iteBits, unpackSnd_packPair]
          exact liftOneBlossomBits_length _ _ _
        · simpa [iteBits] using h1
  exact hinv _ _ (by simpa [unpackSnd_packPair] using hmate)

/-- Full deterministic Edmonds' maximum matching on `m_u` vertices with `m × m` adjacency `adj`. -/
def edmondsMaxMatchingBits (m_u adj : List Bool) : List Bool :=
  let initMate := concatRows (fun x_u => padFalse m_u x_u) m_u
  iterBits edmondsAugmentStepBits m_u (packPair m_u adj) initMate

@[bitpoly] theorem edmondsMaxMatchingBits_bitPoly {m : ℕ} {fm fadj : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hadj : BitPoly fadj) :
    BitPoly (fun w => edmondsMaxMatchingBits (fm w) (fadj w)) := by
  have hinit := concatRows_bitPoly (padFalse_bitPoly (lift1 hm) (BitPoly.proj 0)) hm
  have henv := BitPoly.packPair hm hadj
  apply iterBits_bitPoly edmondsAugmentStepBits_bitPoly hm henv hinit 4 3
  intro clock env init
  have hstep : ∀ e mate, (edmondsAugmentStepBits e mate).length ≤
      mate.length + (unpackFst e).length * (unpackFst e).length := by
    intro e mate
    unfold edmondsAugmentStepBits
    apply iteBits_length_le
    · rw [liftBlossomStackBits_length_of_len]
      · omega
      · unfold augmentAlongPathsBits
        exact concatRows_length_const _ _ (unpackFst e).length (fun _ => padFalse_length _ _)
    · omega
  have hlin := iterBits_length_of_step_add (fun e => (unpackFst e).length * (unpackFst e).length)
    hstep clock env init
  have hfst : (unpackFst env).length ≤ env.length := by
    have := two_unpackFst_add_unpackSnd_le env; omega
  set N := clock.length + env.length + init.length + 1
  have hsq : (unpackFst env).length * (unpackFst env).length ≤ N * N :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : clock.length * ((unpackFst env).length * (unpackFst env).length) ≤ N * (N * N) :=
    Nat.mul_le_mul (by omega) hsq
  have h3 : init.length ≤ N * (N * N) := by
    have : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
    exact (by omega : init.length ≤ N).trans (Nat.le_mul_of_pos_right N this)
  have hpow : N ^ 3 = N * (N * N) := by ring
  rw [hpow]; omega

/-- Returns `[true]` iff the `m × m` adjacency matrix `adj` has a perfect matching. -/
def edmondsHasPerfectMatchingBits (m_u adj : List Bool) : List Bool :=
  let mate := edmondsMaxMatchingBits m_u adj
  boolNot (unpackFst (firstIdxAux (fun x_u => unaryEq (readPaddedIdx m_u mate x_u) x_u) m_u))

@[bitpoly] theorem edmondsHasPerfectMatchingBits_bitPoly {m : ℕ} {fm fadj : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hadj : BitPoly fadj) :
    BitPoly (fun w => edmondsHasPerfectMatchingBits (fm w) (fadj w)) := by bitpoly

/-- Perfect-matching query on an induced subgraph specified by `(v_u, adj, activeMask)`
on `v_u.length` total vertices. Compacts active vertices in increasing order and runs
deterministic Edmonds' Blossom Algorithm. -/
def edmondsActiveMatchingBits (v_u adj activeMask : List Bool) : List Bool :=
  let actRow := buildRow (fun x_u => match nthBit activeMask x_u with | true :: _ => true | _ => false) v_u
  let m_u := countTrue actRow
  let activeElems := concatRows (fun x_u => iteBits (nthBit activeMask x_u) (padFalse v_u x_u) []) v_u
  let adjSub := concatRows (fun i_u =>
    buildRow (fun j_u =>
      match adjGetBits v_u adj (readPaddedIdx v_u activeElems i_u) (readPaddedIdx v_u activeElems j_u) with
      | true :: _ => true | _ => false) m_u) m_u
  edmondsHasPerfectMatchingBits m_u adjSub

@[bitpoly] theorem edmondsActiveMatchingBits_bitPoly {m : ℕ} {fv fadj fact : (Fin m → List Bool) → List Bool}
    (hv : BitPoly fv) (hadj : BitPoly fadj) (hact : BitPoly fact) :
    BitPoly (fun w => edmondsActiveMatchingBits (fv w) (fadj w) (fact w)) := by bitpoly

end BitPolyEdmonds
end MMN.RandomizedQuartic
