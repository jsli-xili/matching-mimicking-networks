/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CertificateProfileAlignment

/-! # Semantic alignment: Certificate profile search

Proves exact semantic equivalence between `selectCertificateProfileBits` and
`selectCertificateProfile G (drawEdges k n w t)`.
-/

namespace MMN.RandomizedQuartic
namespace CertificateProfileSearchAlignment

open BitPolyAlignKit BitPolyAlgebra BitPolyArith BitPolyBird BitPolyUtils BitPolyMatching
open BitPolyRankAndRecovery
open BitPolyStepCore BitPolyStepEngines BitProgramSemanticAlignment CutWeightEncoding CertificateProfileAlignment

/-! ## 1. `ProfileRep` extension and `certExtNonzero_spec` -/

private theorem sliceAt_append_lt {w a b idx : List Bool} {r : ℕ}
    (ha : a.length = r * w.length) (hlt : idx.length < r) :
    sliceAt w (a ++ b) idx = sliceAt w a idx := by
  unfold sliceAt
  have hle : idx.length * w.length + w.length ≤ a.length := by
    rw [ha]
    have h1 : (idx.length + 1) * w.length ≤ r * w.length := Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at h1; exact h1
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem sliceAt_append_eq {w a b idx : List Bool} {r : ℕ}
    (ha : a.length = r * w.length) (hb : b.length = w.length) (heq : idx.length = r) :
    sliceAt w (a ++ b) idx = b := by
  unfold sliceAt
  rw [show idx.length * w.length = a.length by rw [ha, heq], List.drop_left,
    List.take_of_length_le (le_of_eq hb)]

theorem profileRep_empty {k n : ℕ} (G : EdgeListGraph k n) (v_u : List Bool) (hv : v_u.length = k + n) :
    ProfileRep (G := G) RankProfile.empty v_u [] [] [] [] [] := by
  refine ⟨hv, rfl, by simp [RankProfile.empty], by simp [RankProfile.empty],
    by simp [RankProfile.empty], by simp [RankProfile.empty], ?_, ?_⟩
  · intro a; exact Fin.elim0 a
  · intro b; exact Fin.elim0 b

theorem profileRep_extend {k n : ℕ} {G : EdgeListGraph k n} {P : CertificateProfile G}
    {v_u r_u rowA rowB colA colB ti_u tj_u ea_u eb_u : List Bool}
    (hprof : ProfileRep P v_u r_u rowA rowB colA colB)
    (q : UpperPair (Fin k)) (e : OrientedEdge G)
    (hti : ti_u.length = q.val.1.val) (htj : tj_u.length = q.val.2.val)
    (hea : ea_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val)
    (heb : eb_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val)
    (hti_t : ∀ b ∈ ti_u, b = true) (htj_t : ∀ b ∈ tj_u, b = true)
    (hea_t : ∀ b ∈ ea_u, b = true) (heb_t : ∀ b ∈ eb_u, b = true) :
    ProfileRep (P.extend q e) v_u (true :: r_u)
      (rowA ++ padFalse v_u ti_u) (rowB ++ padFalse v_u tj_u)
      (colA ++ padFalse v_u ea_u) (colB ++ padFalse v_u eb_u) := by
  rcases hprof with ⟨hv, hr, hrA, hrB, hcA, hcB, hrows, hcols⟩
  have hlenA : (rowA ++ padFalse v_u ti_u).length = (P.size + 1) * (k + n) := by
    rw [List.length_append, hrA, padFalse_length, hv]; ring
  have hlenB : (rowB ++ padFalse v_u tj_u).length = (P.size + 1) * (k + n) := by
    rw [List.length_append, hrB, padFalse_length, hv]; ring
  have hlenC : (colA ++ padFalse v_u ea_u).length = (P.size + 1) * (k + n) := by
    rw [List.length_append, hcA, padFalse_length, hv]; ring
  have hlenD : (colB ++ padFalse v_u eb_u).length = (P.size + 1) * (k + n) := by
    rw [List.length_append, hcB, padFalse_length, hv]; ring
  refine ⟨hv, by simp [RankProfile.extend, hr], hlenA, hlenB, hlenC, hlenD, ?_, ?_⟩
  · intro a a_u ha
    by_cases hlt : a.val < P.size
    · rw [sliceAt_append_lt (by rw [hrA, hv]) (by omega), sliceAt_append_lt (by rw [hrB, hv]) (by omega)]
      have hbe : (borderEquiv P.size).symm (a : Fin (P.size + 1)) = Sum.inl ⟨a.val, hlt⟩ := by
        exact (borderEquiv P.size).symm_apply_eq.mpr (Fin.ext (by simp [borderEquiv, finSumFinEquiv]))
      have hExt : (P.extend q e).rows a = P.rows ⟨a.val, hlt⟩ := by
        change Sum.elim P.rows (fun _ => q) ((borderEquiv P.size).symm a) = _
        rw [hbe]; rfl
      rw [hExt]
      exact hrows ⟨a.val, hlt⟩ a_u ha
    · have heq : a.val = P.size := by have := a.isLt; simp [RankProfile.extend] at this; omega
      rw [sliceAt_append_eq (by rw [hrA, hv]) (padFalse_length _ _) (by omega),
        sliceAt_append_eq (by rw [hrB, hv]) (padFalse_length _ _) (by omega)]
      have hbe : (borderEquiv P.size).symm (a : Fin (P.size + 1)) = Sum.inr () := by
        exact (borderEquiv P.size).symm_apply_eq.mpr (Fin.ext (by simp [borderEquiv, finSumFinEquiv, heq]))
      have hExt : (P.extend q e).rows a = q := by
        change Sum.elim P.rows (fun _ => q) ((borderEquiv P.size).symm a) = _
        rw [hbe]; rfl
      rw [hExt, countTrue_padFalse_allTrue v_u ti_u hti_t (by omega),
        countTrue_padFalse_allTrue v_u tj_u htj_t (by omega)]
      exact ⟨hti, htj⟩
  · intro b b_u hb
    by_cases hlt : b.val < P.size
    · rw [sliceAt_append_lt (by rw [hcA, hv]) (by omega), sliceAt_append_lt (by rw [hcB, hv]) (by omega)]
      have hbe : (borderEquiv P.size).symm (b : Fin (P.size + 1)) = Sum.inl ⟨b.val, hlt⟩ := by
        exact (borderEquiv P.size).symm_apply_eq.mpr (Fin.ext (by simp [borderEquiv, finSumFinEquiv]))
      have hExt : (P.extend q e).cols b = P.cols ⟨b.val, hlt⟩ := by
        change Sum.elim P.cols (fun _ => e) ((borderEquiv P.size).symm b) = _
        rw [hbe]; rfl
      rw [hExt]
      exact hcols ⟨b.val, hlt⟩ b_u hb
    · have heq : b.val = P.size := by have := b.isLt; simp [RankProfile.extend] at this; omega
      rw [sliceAt_append_eq (by rw [hcA, hv]) (padFalse_length _ _) (by omega),
        sliceAt_append_eq (by rw [hcB, hv]) (padFalse_length _ _) (by omega)]
      have hbe : (borderEquiv P.size).symm (b : Fin (P.size + 1)) = Sum.inr () := by
        exact (borderEquiv P.size).symm_apply_eq.mpr (Fin.ext (by simp [borderEquiv, finSumFinEquiv, heq]))
      have hExt : (P.extend q e).cols b = e := by
        change Sum.elim P.cols (fun _ => e) ((borderEquiv P.size).symm b) = _
        rw [hbe]; rfl
      rw [hExt, countTrue_padFalse_allTrue v_u ea_u hea_t (by omega),
        countTrue_padFalse_allTrue v_u eb_u heb_t (by omega)]
      exact ⟨hea, heb⟩

private theorem weightMatRep_zero {k n : ℕ} (v_u : List Bool) (hv : v_u.length = k + n) :
    WeightMatRep (fun _ : EdgeLabel k n => 0) v_u [] [] := by
  refine ⟨hv, ?_⟩
  intro e e_u _
  simp [sliceAt, countTrue]

theorem certExtNonzero_spec {k n w : ℕ} (G : EdgeListGraph k n) (P : CertificateProfile G)
    (k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size) (ht : t_u.length = w)
    (hk_true : ∀ b ∈ k_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * w), xTape[idx.val]?.getD false = t idx)
    (q : UpperPair (Fin k)) (e : OrientedEdge G)
    (hti : ti_u.length = q.val.1.val) (htj : tj_u.length = q.val.2.val)
    (hea : ea_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val)
    (heb : eb_u.length = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val)
    (hti_t : ∀ b ∈ ti_u, b = true) (htj_t : ∀ b ∈ tj_u, b = true)
    (hea_t : ∀ b ∈ ea_u, b = true) (heb_t : ∀ b ∈ eb_u, b = true) :
    let x := drawEdges k n w t
    certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u =
      if ((P.extend q e).minor (evaluateCertificateMatrix G x)).det ≠ 0 then [true] else [] := by
  intro x
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hprof' := profileRep_extend hprof q e hti htj hea heb hti_t htj_t hea_t heb_t
  set W_in := birdWidthUnary (true :: n_u) (true :: t_u)
  set W_out := birdWidthUnary (true :: r_u) (W_in ++ W_in ++ [true, true])
  have hWin : birdEntryBits (n + 1) (w + 0 * 0 + 1) (n + 1) + 1 ≤ W_in.length := by
    rw [birdWidthUnary_length]; simp [hn, ht]
  have hWout : birdEntryBits (P.extend q e).size (2 * W_in.length + 2) (P.extend q e).size + 1 ≤ W_out.length := by
    have h := birdWidthUnary_length (true :: r_u) (W_in ++ W_in ++ [true, true])
    have hlen : (W_in ++ W_in ++ [true, true]).length = 2 * W_in.length + 2 := by simp; omega
    have hsz : (true :: r_u).length = (P.extend q e).size := by simp [RankProfile.extend, hr]
    rw [hsz, hlen] at h; exact le_of_eq h.symm
  have hval := clearedNumeratorDetBits_val (k := k) (n := n) (c := w) (j := 0)
    G (P.extend q e) (fun _ => 0) 0 (fun _ => le_rfl)
    k_u n_u (true :: r_u) t_u [] [] W_in W_out adj xTape []
    (rowA ++ padFalse (k_u ++ n_u) ti_u) (rowB ++ padFalse (k_u ++ n_u) tj_u)
    (colA ++ padFalse (k_u ++ n_u) ea_u) (colB ++ padFalse (k_u ++ n_u) eb_u)
    hk hn (by simp [RankProfile.extend, hr]) ht rfl hk_true hadj hprof'
    (weightMatRep_zero (k_u ++ n_u) hv) t htape hWin hWout
  have hdet_eq : evaluateNumeratorFromBorders (certificateInternal G) (certificateBorder G ∘ (P.extend q e).rows)
      (orientedEdgeLabel ∘ (P.extend q e).cols) (fun a => x a * ((2 : ℤ) ^ 0) ^ (0 : ℕ)) =
      ((P.extend q e).minor (evaluateCertificateMatrix G x)).det := by
    unfold evaluateNumeratorFromBorders
    rw [tabulatedDet_eq_det]
    apply congrArg Matrix.det
    ext a b
    simp [RankProfile.minor, evaluateCertificateMatrix, readMatrix, tabulateMatrix, Function.comp]
  unfold certExtNonzero
  dsimp only
  rw [signedIsZeroBits_eq, hval, hdet_eq]
  by_cases hnz : ((P.extend q e).minor (evaluateCertificateMatrix G x)).det ≠ 0
  · rw [if_neg hnz, if_pos hnz]; rfl
  · push_neg at hnz
    rw [if_pos hnz, if_neg (not_not.mpr hnz)]; rfl

/-! ## 2. Sorted list and `firstIdxAux` helpers (key-based, no `LinearOrder` instance clashes) -/

private theorem list_find?_eq_some_of_key {α : Type*} (key : α → ℕ)
    (l : List α) (hsorted : l.Pairwise (fun x y => key x < key y)) (p : α → Bool) (x : α)
    (hx_mem : x ∈ l) (hx_p : p x = true)
    (hmin : ∀ y ∈ l, p y = true → key x ≤ key y) :
    l.find? p = some x := by
  induction l with
  | nil => cases hx_mem
  | cons a tl ih =>
    rw [List.pairwise_cons] at hsorted
    simp only [List.find?]
    rcases List.mem_cons.mp hx_mem with rfl | hx_tl
    · simp [hx_p]
    · cases hpa : p a with
      | true =>
        have hle := hmin a (List.mem_cons_self ..) hpa
        have hlt := hsorted.1 x hx_tl
        omega
      | false =>
        exact ih hsorted.2 hx_tl (fun y hy hpy => hmin y (List.mem_cons_of_mem a hy) hpy)

private theorem find?_flatMap_eq_some_of_key {α β : Type*} (keyA : α → ℕ) (keyB : β → ℕ)
    (as : List α) (bs : List β)
    (has : as.Pairwise (fun x y => keyA x < keyA y))
    (hbs : bs.Pairwise (fun x y => keyB x < keyB y))
    (p : α × β → Bool) (a0 : α) (b0 : β)
    (ha0 : a0 ∈ as) (hb0 : b0 ∈ bs) (hp0 : p (a0, b0) = true)
    (hmin : ∀ a ∈ as, ∀ b ∈ bs, p (a, b) = true → keyA a0 < keyA a ∨ (keyA a0 = keyA a ∧ keyB b0 ≤ keyB b)) :
    (as.flatMap fun a => bs.map fun b => (a, b)).find? p = some (a0, b0) := by
  induction as with
  | nil => cases ha0
  | cons a tl ih =>
    rw [List.pairwise_cons] at has
    rw [List.flatMap_cons, List.find?_append]
    rcases List.mem_cons.mp ha0 with rfl | ha_tl
    · have hmap : (bs.map fun b => (a0, b)).find? p = some (a0, b0) := by
        have hfb : bs.find? (fun b => p (a0, b)) = some b0 :=
          list_find?_eq_some_of_key keyB bs hbs (fun b => p (a0, b)) b0 hb0 hp0
            (fun b hb hpb => by
              rcases hmin a0 (List.mem_cons_self ..) b hb hpb with hlt | ⟨_, hle⟩
              · omega
              · exact hle)
        have hfind_map : ∀ (l : List β), (l.map fun b => (a0, b)).find? p = (l.find? (fun b => p (a0, b))).map (fun b => (a0, b)) := by
          intro l; induction l with
          | nil => rfl
          | cons b bs' ihb =>
            simp only [List.map_cons, List.find?]
            cases p (a0, b) <;> simp [ihb]
        rw [hfind_map, hfb]; rfl
      rw [hmap]; rfl
    · have hnone : (bs.map fun b => (a, b)).find? p = none := by
        rw [List.find?_eq_none]
        intro z hz
        rcases List.mem_map.mp hz with ⟨b, hb, rfl⟩
        intro hpb
        have hlt_a := has.1 a0 ha_tl
        rcases hmin a (List.mem_cons_self ..) b hb hpb with hlt | ⟨heq, _⟩ <;> omega
      rw [hnone]
      exact ih has.2 ha_tl (fun x hx y hy hpy => hmin x (List.mem_cons_of_mem a hx) y hy hpy)

private theorem finProdFinEquiv_val {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).val = p.1.val * n + p.2.val := by simp [finProdFinEquiv]; ring

private theorem upperPairList_pairwise_key (k : ℕ) :
    (upperPairList k).Pairwise (fun a b => (finProdFinEquiv a.val).val < (finProdFinEquiv b.val).val) := by
  letI ord : LinearOrder (UpperPair (Fin k)) :=
    LinearOrder.lift' (fun q : UpperPair (Fin k) => finProdFinEquiv q.val)
      (fun _ _ h => Subtype.ext (finProdFinEquiv.injective h))
  letI : LE (UpperPair (Fin k)) := ord.toLE
  haveI : Std.Total (fun a b : UpperPair (Fin k) => a ≤ b) := ⟨le_total⟩
  haveI : IsTrans (UpperPair (Fin k)) (fun a b => a ≤ b) := ⟨fun _ _ _ => @le_trans _ ord.toPreorder _ _ _⟩
  haveI : Std.Antisymm (fun a b : UpperPair (Fin k) => a ≤ b) := ⟨fun _ _ => @le_antisymm _ ord.toPartialOrder _ _⟩
  unfold upperPairList
  have hle : ((Finset.univ : Finset (UpperPair (Fin k))).sort (fun a b => a ≤ b)).Pairwise (fun a b => a ≤ b) :=
    Finset.pairwise_sort _ _
  have hnd : ((Finset.univ : Finset (UpperPair (Fin k))).sort (fun a b => a ≤ b)).Nodup :=
    Finset.sort_nodup _ _
  refine (hle.and hnd).imp ?_
  intro a b ⟨h1, h2⟩
  have h1' : finProdFinEquiv a.val ≤ finProdFinEquiv b.val := h1
  have hne : finProdFinEquiv a.val ≠ finProdFinEquiv b.val := fun heq => h2 (Subtype.ext (finProdFinEquiv.injective heq))
  exact lt_of_le_of_ne h1' (Fin.val_ne_of_ne hne)

private theorem orientedEdgeList_pairwise_key {k n : ℕ} (G : EdgeListGraph k n) :
    (orientedEdgeList G).Pairwise (fun a b =>
      (finProdFinEquiv ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) a.val.1,
                        (finSumFinEquiv : Vertex k n ≃ Fin (k + n)) a.val.2)).val <
      (finProdFinEquiv ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) b.val.1,
                        (finSumFinEquiv : Vertex k n ≃ Fin (k + n)) b.val.2)).val) := by
  let key : OrientedEdge G → Fin ((k + n) * (k + n)) := fun e =>
    finProdFinEquiv ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1,
                     (finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2)
  have hkey_inj : Function.Injective key := fun a b h => by
    have hpr := finProdFinEquiv.injective h
    exact Subtype.ext (Prod.ext (finSumFinEquiv.injective (congrArg Prod.fst hpr))
      (finSumFinEquiv.injective (congrArg Prod.snd hpr)))
  letI ord : LinearOrder (OrientedEdge G) := LinearOrder.lift' key hkey_inj
  letI : LE (OrientedEdge G) := ord.toLE
  haveI : Std.Total (fun a b : OrientedEdge G => a ≤ b) := ⟨le_total⟩
  haveI : IsTrans (OrientedEdge G) (fun a b => a ≤ b) := ⟨fun _ _ _ => @le_trans _ ord.toPreorder _ _ _⟩
  haveI : Std.Antisymm (fun a b : OrientedEdge G => a ≤ b) := ⟨fun _ _ => @le_antisymm _ ord.toPartialOrder _ _⟩
  unfold orientedEdgeList
  have hle : ((Finset.univ : Finset (OrientedEdge G)).sort (fun a b => a ≤ b)).Pairwise (fun a b => a ≤ b) :=
    Finset.pairwise_sort _ _
  have hnd : ((Finset.univ : Finset (OrientedEdge G)).sort (fun a b => a ≤ b)).Nodup :=
    Finset.sort_nodup _ _
  refine (hle.and hnd).imp ?_
  intro a b ⟨h1, h2⟩
  have h1' : key a ≤ key b := h1
  have hne : key a ≠ key b := fun heq => h2 (hkey_inj heq)
  exact lt_of_le_of_ne h1' (Fin.val_ne_of_ne hne)

private theorem finRange_find?_min {m : ℕ} {f : ℕ → Bool} {x y : Fin m}
    (hfx : (List.finRange m).find? (fun i => f i.val) = some x) (hfy : f y.val = true) :
    x.val ≤ y.val := by
  rw [List.find?_eq_some_iff_append] at hfx
  rcases hfx with ⟨_, as, bs, happ, hnone⟩
  by_contra hgt
  have hlt : y.val < x.val := by omega
  have hlt_as : as.length < m := by
    have := congrArg List.length happ; simp at this; omega
  have hlen_as : as.length = x.val := by
    have hget := congrArg (fun l => l[as.length]?) happ
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hlt_as), List.getElem_finRange,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hget
    exact congrArg Fin.val hget
  have hymem : y ∈ as := by
    have hget := congrArg (fun l => l[y.val]?) happ
    simp only [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact y.isLt), List.getElem_finRange,
      List.getElem?_append_left (by omega : y.val < as.length),
      List.getElem?_eq_getElem (by omega : y.val < as.length), Option.some.injEq, Fin.cast_mk, Fin.eta] at hget
    rw [hget]; exact List.getElem_mem _
  have := hnone y hymem
  rw [hfy] at this; simp at this

private theorem orientedEdgeTest_mk {k n : ℕ} (G : EdgeListGraph k n) {ea eb : ℕ}
    (hea : ea < k + n) (heb : eb < k + n) (hlt : ea < eb)
    (had : G.adjacent ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea, hea⟩)
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb, heb⟩) = true) :
    orientedEdgeTest G ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea, hea⟩,
      (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb, heb⟩) = true := by
  unfold orientedEdgeTest
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨had, ?_⟩
  change ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea, hea⟩)) <
    ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb, heb⟩))
  simp [Fin.lt_iff_val_lt_val, hlt]

/-! ## 3. `selectProfileStep_spec` and `selectCertificateProfileBits_spec` -/

theorem selectProfileStep_spec {k n w : ℕ} (G : EdgeListGraph k n) (P : CertificateProfile G)
    (k_u n_u t_u adj xTape r_u rowA rowB colA colB : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (hr : r_u.length = P.size) (ht : t_u.length = w)
    (hk_true : ∀ b ∈ k_u, b = true) (hn_true : ∀ b ∈ n_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (hprof : ProfileRep P (k_u ++ n_u) r_u rowA rowB colA colB)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * w), xTape[idx.val]?.getD false = t idx) :
    let x := drawEdges k n w t
    let st := packPair [] (packPair r_u (packPair rowA (packPair rowB (packPair colA colB))))
    let st' := selectProfileStep k_u n_u t_u adj xTape st
    match P.next (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) with
    | none =>
      st' = packPair [true] (packPair r_u (packPair rowA (packPair rowB (packPair colA colB))))
    | some (q, e) =>
      unpackFst st' = [] ∧
      ProfileRep (P.extend q e) (k_u ++ n_u)
        (unpackFst (unpackSnd st'))
        (unpackFst (unpackSnd (unpackSnd st')))
        (unpackFst (unpackSnd (unpackSnd (unpackSnd st'))))
        (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st')))))
        (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st'))))) := by
  intro x st st'
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  have hv_true : ∀ b ∈ k_u ++ n_u, b = true := fun b hb =>
    (List.mem_append.mp hb).elim (hk_true b) (hn_true b)
  let ok4 : ℕ → ℕ → ℕ → ℕ → Bool := fun ti tj ea eb =>
    if h1 : ti < tj ∧ tj < k then
      if h2 : ea < eb ∧ eb < k + n then
        if h3 : G.adjacent ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea, by omega⟩)
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb, h2.2⟩) = true then
          let q : UpperPair (Fin k) := ⟨(⟨ti, by omega⟩, ⟨tj, h1.2⟩), h1.1⟩
          let e : OrientedEdge G :=
            ⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea, by omega⟩,
              (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb, h2.2⟩),
              orientedEdgeTest_mk G (by omega) h2.2 h2.1 h3⟩
          (P.extend q e).nonzero (evaluateCertificateMatrix G x)
        else false
      else false
    else false
  let ok3 : ℕ → ℕ → ℕ → Bool := fun ti tj ea => ((List.finRange (k + n)).find? (fun eb => ok4 ti tj ea eb.val)).isSome
  let ok2 : ℕ → ℕ → Bool := fun ti tj => ((List.finRange (k + n)).find? (fun ea => ok3 ti tj ea.val)).isSome
  let ok1 : ℕ → Bool := fun ti => ((List.finRange k).find? (fun tj => ok2 ti tj.val)).isSome
  have h4 : ∀ (ti_u tj_u ea_u : List Bool),
      ti_u.length < tj_u.length → tj_u.length < k → ea_u.length < k + n →
      (∀ b ∈ ti_u, b = true) → (∀ b ∈ tj_u, b = true) → (∀ b ∈ ea_u, b = true) →
      ∀ eb_u, eb_u.length < k + n → (∀ b ∈ eb_u, b = true) →
        (match boolAnd (boolAnd (unaryLt ea_u eb_u)
            (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
            (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u) with
          | true :: _ => true | _ => false) = ok4 ti_u.length tj_u.length ea_u.length eb_u.length := by
    intro ti_u tj_u ea_u h1a h1b hea_lt hti_t htj_t hea_t eb_u heb_kn heb_t
    have hidx : (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u).length =
        ea_u.length * (k + n) + eb_u.length := by simp [hv]
    rw [unaryLt_eq, hadj.2 ⟨ea_u.length, hea_lt⟩ ⟨eb_u.length, heb_kn⟩ _ hidx]
    dsimp only [ok4]
    rw [dif_pos ⟨h1a, h1b⟩]
    by_cases hlt : ea_u.length < eb_u.length
    · rw [if_pos hlt, dif_pos ⟨hlt, heb_kn⟩]
      by_cases had : G.adjacent ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea_u.length, hea_lt⟩)
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb_u.length, heb_kn⟩) = true
      · rw [if_pos had, dif_pos had]
        let q : UpperPair (Fin k) := ⟨(⟨ti_u.length, by omega⟩, ⟨tj_u.length, h1b⟩), h1a⟩
        let e : OrientedEdge G :=
          ⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨ea_u.length, hea_lt⟩,
            (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨eb_u.length, heb_kn⟩),
            orientedEdgeTest_mk G hea_lt heb_kn hlt had⟩
        have hce := certExtNonzero_spec G P k_u n_u r_u t_u adj xTape rowA rowB colA colB
          ti_u tj_u ea_u eb_u hk hn hr ht hk_true hadj hprof t htape q e rfl rfl
          (by simp [e]) (by simp [e]) hti_t htj_t hea_t heb_t
        rw [hce]
        by_cases hnz : ((P.extend q e).minor (evaluateCertificateMatrix G x)).det ≠ 0
        · rw [if_pos hnz, (RankProfile.nonzero_eq_true _ _).mpr hnz]; rfl
        · rw [if_neg hnz]
          have hnf : (P.extend q e).nonzero (evaluateCertificateMatrix G x) = false := by
            by_contra htr; simp only [Bool.not_eq_false] at htr
            exact hnz ((RankProfile.nonzero_eq_true _ _).mp htr)
          rw [hnf]; rfl
      · simp [had, boolAnd]
    · simp [hlt, boolAnd]
  have h3 : ∀ (ti_u tj_u : List Bool),
      ti_u.length < tj_u.length → tj_u.length < k →
      (∀ b ∈ ti_u, b = true) → (∀ b ∈ tj_u, b = true) →
      ∀ ea_u, ea_u.length < k + n → (∀ b ∈ ea_u, b = true) →
        (match unpackFst (firstIdxAux (fun eb_u =>
            boolAnd (boolAnd (unaryLt ea_u eb_u)
              (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
              (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u)) with
          | true :: _ => true | _ => false) = ok3 ti_u.length tj_u.length ea_u.length := by
    intro ti_u tj_u h1a h1b hti_t htj_t ea_u hea_lt hea_t
    have hsp := firstIdxAux_spec_allTrue_eq _ (ok4 ti_u.length tj_u.length ea_u.length) (k_u ++ n_u) hv hv_true
      (h4 ti_u tj_u ea_u h1a h1b hea_lt hti_t htj_t hea_t)
    dsimp only [ok3]
    cases hf : (List.finRange (k + n)).find? (fun eb => ok4 ti_u.length tj_u.length ea_u.length eb.val) with
    | none => rw [hf] at hsp; rw [hsp]; rfl
    | some _ => rw [hf] at hsp; rw [hsp.1]; rfl
  have h2 : ∀ (ti_u : List Bool), ti_u.length < k → (∀ b ∈ ti_u, b = true) →
      ∀ tj_u, tj_u.length < k → (∀ b ∈ tj_u, b = true) →
        (match boolAnd (unaryLt ti_u tj_u)
            (unpackFst (firstIdxAux (fun ea_u =>
              unpackFst (firstIdxAux (fun eb_u =>
                boolAnd (boolAnd (unaryLt ea_u eb_u)
                  (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
                  (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))) (k_u ++ n_u))) with
          | true :: _ => true | _ => false) = ok2 ti_u.length tj_u.length := by
    intro ti_u hti_lt hti_t tj_u htj_lt htj_t
    rw [unaryLt_eq]
    by_cases hlt : ti_u.length < tj_u.length
    · rw [if_pos hlt]
      have hsp := firstIdxAux_spec_allTrue_eq _ (ok3 ti_u.length tj_u.length) (k_u ++ n_u) hv hv_true
        (h3 ti_u tj_u hlt htj_lt hti_t htj_t)
      dsimp only [ok2]
      cases hf : (List.finRange (k + n)).find? (fun ea => ok3 ti_u.length tj_u.length ea.val) with
      | none => rw [hf] at hsp; rw [hsp]; rfl
      | some _ => rw [hf] at hsp; rw [hsp.1]; rfl
    · rw [if_neg hlt]
      have hnone : (List.finRange (k + n)).find? (fun ea => ok3 ti_u.length tj_u.length ea.val) = none := by
        rw [List.find?_eq_none]; intro ea _
        have hn2 : (List.finRange (k + n)).find? (fun eb => ok4 ti_u.length tj_u.length ea.val eb.val) = none := by
          rw [List.find?_eq_none]; intro eb _; simp [ok4, hlt]
        simp [ok3, hn2]
      simp [ok2, hnone, boolAnd]
  have h1 : ∀ ti_u, ti_u.length < k → (∀ b ∈ ti_u, b = true) →
      (match unpackFst (firstIdxAux (fun tj_u =>
          boolAnd (unaryLt ti_u tj_u)
            (unpackFst (firstIdxAux (fun ea_u =>
              unpackFst (firstIdxAux (fun eb_u =>
                boolAnd (boolAnd (unaryLt ea_u eb_u)
                  (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
                  (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))) (k_u ++ n_u)))) k_u) with
        | true :: _ => true | _ => false) = ok1 ti_u.length := by
    intro ti_u hti_lt hti_t
    have hsp := firstIdxAux_spec_allTrue_eq _ (ok2 ti_u.length) k_u hk hk_true (h2 ti_u hti_lt hti_t)
    dsimp only [ok1]
    cases hf : (List.finRange k).find? (fun tj => ok2 ti_u.length tj.val) with
    | none => rw [hf] at hsp; rw [hsp]; rfl
    | some _ => rw [hf] at hsp; rw [hsp.1]; rfl
  have houter := firstIdxAux_spec_allTrue_eq _ ok1 k_u hk hk_true h1
  -- Helper: any nonzero extension (q, e) yields ok4 = true
  have hok4_of_nz : ∀ (q : UpperPair (Fin k)) (e : OrientedEdge G),
      (P.extend q e).nonzero (evaluateCertificateMatrix G x) = true →
      ok4 q.val.1.val q.val.2.val
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val = true := by
    intro q e hnz
    have hlt_e : ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val <
        ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val := orientedEdge_lt e
    have had_e : G.adjacent e.val.1 e.val.2 = true := by
      have := e.property; simp only [orientedEdgeTest, Bool.and_eq_true] at this; exact this.1
    dsimp only [ok4]
    rw [dif_pos ⟨q.property, q.val.2.isLt⟩,
      dif_pos ⟨hlt_e, ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).isLt⟩,
      dif_pos (by simpa using had_e)]
    have hq_eq : (⟨(⟨q.val.1.val, by omega⟩, ⟨q.val.2.val, q.val.2.isLt⟩), q.property⟩ : UpperPair (Fin k)) = q := by
      apply Subtype.ext; exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    have he_eq : (⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val, by omega⟩,
        (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val,
          ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).isLt⟩),
        orientedEdgeTest_mk G (by omega) ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).isLt hlt_e
          (by simpa using had_e)⟩ : OrientedEdge G) = e := by
      apply Subtype.ext; exact Prod.ext (by simp) (by simp)
    simpa [hq_eq, he_eq] using hnz
  dsimp only [st', selectProfileStep, st]
  simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_false]
  cases hf1 : (List.finRange k).find? (fun ti => ok1 ti.val) with
  | none =>
    rw [hf1] at houter
    have hnext_none : P.next (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) = none := by
      unfold RankProfile.next
      rw [List.find?_eq_none]
      intro z hz
      rcases List.mem_flatMap.mp hz with ⟨q, _, hq2⟩
      rcases List.mem_map.mp hq2 with ⟨e, _, rfl⟩
      by_contra hnz
      simp only [Bool.not_eq_false] at hnz
      have h1f := List.find?_eq_none.mp hf1 q.val.1 (List.mem_finRange _)
      have hok4 := hok4_of_nz q e hnz
      have hok3 : ok3 q.val.1.val q.val.2.val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val = true := by
        dsimp only [ok3]
        cases hc : (List.finRange (k + n)).find? (fun eb => ok4 q.val.1.val q.val.2.val
            ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val eb.val) with
        | some _ => rfl
        | none =>
          have := List.find?_eq_none.mp hc ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2) (List.mem_finRange _)
          exact False.elim (this hok4)
      have hok2 : ok2 q.val.1.val q.val.2.val = true := by
        dsimp only [ok2]
        cases hc : (List.finRange (k + n)).find? (fun ea => ok3 q.val.1.val q.val.2.val ea.val) with
        | some _ => rfl
        | none =>
          have := List.find?_eq_none.mp hc ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1) (List.mem_finRange _)
          exact False.elim (this hok3)
      have hok1 : ok1 q.val.1.val = true := by
        dsimp only [ok1]
        cases hc : (List.finRange k).find? (fun tj => ok2 q.val.1.val tj.val) with
        | some _ => rfl
        | none =>
          have := List.find?_eq_none.mp hc q.val.2 (List.mem_finRange _)
          exact False.elim (this hok2)
      exact h1f hok1
    rw [hnext_none]
    dsimp only
    rw [houter, iteBits_false]
  | some ti0 =>
    rw [hf1] at houter
    rcases houter with ⟨hfound_ok, hti_len⟩
    have hok1_ti0 : ok1 ti0.val = true := List.find?_some (p := fun ti : Fin k => ok1 ti.val) hf1
    cases hf2 : (List.finRange k).find? (fun tj => ok2 ti0.val tj.val) with
    | none => simp [ok1, hf2] at hok1_ti0
    | some tj0 =>
      have hok2_tj0 : ok2 ti0.val tj0.val = true := List.find?_some (p := fun tj : Fin k => ok2 ti0.val tj.val) hf2
      cases hf3 : (List.finRange (k + n)).find? (fun ea => ok3 ti0.val tj0.val ea.val) with
      | none => simp [ok2, hf3] at hok2_tj0
      | some ea0 =>
        have hok3_ea0 : ok3 ti0.val tj0.val ea0.val = true := List.find?_some (p := fun ea : Fin (k + n) => ok3 ti0.val tj0.val ea.val) hf3
        cases hf4 : (List.finRange (k + n)).find? (fun eb => ok4 ti0.val tj0.val ea0.val eb.val) with
        | none => simp [ok3, hf4] at hok3_ea0
        | some eb0 =>
          have hok4_eb0 : ok4 ti0.val tj0.val ea0.val eb0.val = true := List.find?_some (p := fun eb : Fin (k + n) => ok4 ti0.val tj0.val ea0.val eb.val) hf4
          have h1v : ti0.val < tj0.val ∧ tj0.val < k := by
            by_contra hc; dsimp only [ok4] at hok4_eb0; rw [dif_neg hc] at hok4_eb0; cases hok4_eb0
          have h2v : ea0.val < eb0.val ∧ eb0.val < k + n := by
            by_contra hc; dsimp only [ok4] at hok4_eb0; rw [dif_pos h1v, dif_neg hc] at hok4_eb0; cases hok4_eb0
          have h3v : G.adjacent ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ea0)
              ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm eb0) = true := by
            by_contra hc
            dsimp only [ok4] at hok4_eb0
            rw [dif_pos h1v, dif_pos h2v] at hok4_eb0
            simp only [Fin.eta] at hok4_eb0
            rw [dif_neg hc] at hok4_eb0
            cases hok4_eb0
          let q0 : UpperPair (Fin k) := ⟨(ti0, tj0), h1v.1⟩
          let e0 : OrientedEdge G :=
            ⟨((finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm ea0,
              (finSumFinEquiv : Vertex k n ≃ Fin (k + n)).symm eb0),
              orientedEdgeTest_mk G ea0.isLt eb0.isLt h2v.1 h3v⟩
          have hnz0 : (P.extend q0 e0).nonzero (evaluateCertificateMatrix G x) = true := by
            simpa [ok4, h1v, h2v, h3v, q0, e0] using hok4_eb0
          have hnext_some : P.next (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) = some (q0, e0) := by
            unfold RankProfile.next
            refine find?_flatMap_eq_some_of_key
              (fun q : UpperPair (Fin k) => (finProdFinEquiv q.val).val)
              (fun e : OrientedEdge G => (finProdFinEquiv ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1,
                                                           (finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2)).val)
              (upperPairList k) (orientedEdgeList G)
              (upperPairList_pairwise_key k) (orientedEdgeList_pairwise_key G) _ q0 e0
              (mem_upperPairList q0) (mem_orientedEdgeList G e0) hnz0 ?_
            intro q _ e _ hnz
            have hok4_qe := hok4_of_nz q e hnz
            have hok3_qe : ok3 q.val.1.val q.val.2.val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val = true := by
              dsimp only [ok3]
              cases hc : (List.finRange (k + n)).find? (fun eb => ok4 q.val.1.val q.val.2.val
                  ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val eb.val) with
              | some _ => rfl
              | none =>
                have := List.find?_eq_none.mp hc ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2) (List.mem_finRange _)
                exact False.elim (this hok4_qe)
            have hok2_qe : ok2 q.val.1.val q.val.2.val = true := by
              dsimp only [ok2]
              cases hc : (List.finRange (k + n)).find? (fun ea => ok3 q.val.1.val q.val.2.val ea.val) with
              | some _ => rfl
              | none =>
                have := List.find?_eq_none.mp hc ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1) (List.mem_finRange _)
                exact False.elim (this hok3_qe)
            have hok1_qe : ok1 q.val.1.val = true := by
              dsimp only [ok1]
              cases hc : (List.finRange k).find? (fun tj => ok2 q.val.1.val tj.val) with
              | some _ => rfl
              | none =>
                have := List.find?_eq_none.mp hc q.val.2 (List.mem_finRange _)
                exact False.elim (this hok2_qe)
            have hti_le : ti0.val ≤ q.val.1.val := finRange_find?_min hf1 hok1_qe
            simp only [q0, e0, Equiv.apply_symm_apply]
            rw [finProdFinEquiv_val, finProdFinEquiv_val, finProdFinEquiv_val, finProdFinEquiv_val]; dsimp only
            have hq2lt := q.val.2.isLt; have htj0lt := tj0.isLt
            by_cases hti_lt : ti0.val < q.val.1.val
            · left
              have hmul : (ti0.val + 1) * k ≤ q.val.1.val * k := Nat.mul_le_mul_right k hti_lt
              rw [Nat.succ_mul] at hmul; omega
            · have hti_eq : ti0.val = q.val.1.val := by omega
              have hok2' : ok2 ti0.val q.val.2.val = true := by rw [hti_eq]; exact hok2_qe
              have htj_le : tj0.val ≤ q.val.2.val := finRange_find?_min hf2 hok2'
              by_cases htj_lt : tj0.val < q.val.2.val
              · left; rw [hti_eq]; omega
              · have htj_eq : tj0.val = q.val.2.val := by omega
                right
                refine ⟨by rw [hti_eq, htj_eq], ?_⟩
                have hok3' : ok3 ti0.val tj0.val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val = true := by
                  rw [hti_eq, htj_eq]; exact hok3_qe
                have hea_le : ea0.val ≤ ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val :=
                  finRange_find?_min hf3 hok3'
                have heb0lt := eb0.isLt
                have he2lt := ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).isLt
                by_cases hea_lt : ea0.val < ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val
                · have hmul : (ea0.val + 1) * (k + n) ≤ ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val * (k + n) :=
                    Nat.mul_le_mul_right (k + n) hea_lt
                  rw [Nat.succ_mul] at hmul; omega
                · have hea_eq : ea0.val = ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.1).val := by omega
                  have hok4' : ok4 ti0.val tj0.val ea0.val ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val = true := by
                    rw [hti_eq, htj_eq, hea_eq]; exact hok4_qe
                  have heb_le : eb0.val ≤ ((finSumFinEquiv : Vertex k n ≃ Fin (k + n)) e.val.2).val :=
                    finRange_find?_min hf4 hok4'
                  rw [hea_eq]; omega
          rw [hnext_some]
          dsimp only
          rw [hfound_ok, iteBits_true]
          simp only [unpackFst_packPair, unpackSnd_packPair, true_and]
          set ti_u := unpackSnd (firstIdxAux (fun ti_u =>
            unpackFst (firstIdxAux (fun tj_u =>
              boolAnd (unaryLt ti_u tj_u)
                (unpackFst (firstIdxAux (fun ea_u =>
                  unpackFst (firstIdxAux (fun eb_u =>
                    boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
                      (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))) (k_u ++ n_u)))) k_u)) k_u)
          have hti_t : ∀ b ∈ ti_u, b = true := firstIdxAux_snd_allTrue _ k_u hk_true
          have hsp2 := firstIdxAux_spec_allTrue_eq _ (ok2 ti_u.length) k_u hk hk_true (h2 ti_u (by omega) hti_t)
          rw [hti_len, hf2] at hsp2
          set tj_u := unpackSnd (firstIdxAux (fun tj_u =>
            boolAnd (unaryLt ti_u tj_u)
              (unpackFst (firstIdxAux (fun ea_u =>
                unpackFst (firstIdxAux (fun eb_u =>
                  boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
                    (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))) (k_u ++ n_u)))) k_u)
          have htj_t : ∀ b ∈ tj_u, b = true := firstIdxAux_snd_allTrue _ k_u hk_true
          have htj_len : tj_u.length = tj0.val := hsp2.2
          have hsp3 := firstIdxAux_spec_allTrue_eq _ (ok3 ti_u.length tj_u.length) (k_u ++ n_u) hv hv_true
            (h3 ti_u tj_u (by omega) (by omega) hti_t htj_t)
          rw [hti_len, htj_len, hf3] at hsp3
          set ea_u := unpackSnd (firstIdxAux (fun ea_u =>
            unpackFst (firstIdxAux (fun eb_u =>
              boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
                (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))) (k_u ++ n_u))
          have hea_t : ∀ b ∈ ea_u, b = true := firstIdxAux_snd_allTrue _ (k_u ++ n_u) hv_true
          have hea_len : ea_u.length = ea0.val := hsp3.2
          have hsp4 := firstIdxAux_spec_allTrue_eq _ (ok4 ti_u.length tj_u.length ea_u.length) (k_u ++ n_u) hv hv_true
            (h4 ti_u tj_u ea_u (by omega) (by omega) (by omega) hti_t htj_t hea_t)
          rw [hti_len, htj_len, hea_len, hf4] at hsp4
          set eb_u := unpackSnd (firstIdxAux (fun eb_u =>
            boolAnd (boolAnd (unaryLt ea_u eb_u) (nthBit adj (List.replicate (ea_u.length * (k_u ++ n_u).length) true ++ eb_u)))
              (certExtNonzero k_u n_u r_u t_u adj xTape rowA rowB colA colB ti_u tj_u ea_u eb_u)) (k_u ++ n_u))
          have heb_t : ∀ b ∈ eb_u, b = true := firstIdxAux_snd_allTrue _ (k_u ++ n_u) hv_true
          have heb_len : eb_u.length = eb0.val := by simpa [eb_u, hea_len] using hsp4.2
          exact profileRep_extend hprof q0 e0 hti_len htj_len (by simpa [e0] using hea_len)
            (by simpa [e0] using heb_len) hti_t htj_t hea_t heb_t

/-- Top-level alignment of `selectCertificateProfileBits` with `selectCertificateProfile G x`. -/
theorem selectCertificateProfileBits_spec {k n w : ℕ} (G : EdgeListGraph k n)
    (k_u n_u t_u adj xTape : List Bool)
    (hk : k_u.length = k) (hn : n_u.length = n) (ht : t_u.length = w)
    (hk_true : ∀ b ∈ k_u, b = true) (hn_true : ∀ b ∈ n_u, b = true)
    (hadj : RandomizedRestoration.AdjRep G adj)
    (t : Seed (((k + n) * (k + n)) * w))
    (htape : ∀ idx : Fin (((k + n) * (k + n)) * w), xTape[idx.val]?.getD false = t idx)
    (P : CertificateProfile G)
    (hP : selectCertificateProfile G (drawEdges k n w t) = some P) :
    let res := selectCertificateProfileBits k_u n_u t_u adj xTape
    unpackFst res = [true] ∧
    ProfileRep P (k_u ++ n_u)
      (unpackFst (unpackSnd res))
      (unpackFst (unpackSnd (unpackSnd res)))
      (unpackFst (unpackSnd (unpackSnd (unpackSnd res))))
      (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd res)))))
      (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd res))))) := by
  intro res
  set x := drawEdges k n w t
  have hv : (k_u ++ n_u).length = k + n := by simp [hk, hn]
  set fuel := k.choose 2
  set fuel_u := true :: List.replicate (k_u.length.choose 2) true
  set cap := List.replicate (10 * fuel_u.length * ((k_u ++ n_u).length + 1) + 40) true
  set initSt := packPair [] (packPair [] (packPair [] (packPair [] (packPair [] []))))
  have hst_len : ∀ {Q : CertificateProfile G} {done r_u rA rB cA cB : List Bool},
      done.length ≤ 1 →
      ProfileRep Q (k_u ++ n_u) r_u rA rB cA cB →
      Q.size ≤ fuel_u.length →
      (packPair done (packPair r_u (packPair rA (packPair rB (packPair cA cB))))).length ≤ cap.length := by
    intro Q done r_u rA rB cA cB hdl hQ hsz
    rcases hQ with ⟨_, hr, hrA, hrB, hcA, hcB, _, _⟩
    simp only [packPair_length, cap, List.length_replicate, hv, hr, hrA, hrB, hcA, hcB]
    have hmul : Q.size * (k + n) ≤ fuel_u.length * (k + n + 1) :=
      Nat.mul_le_mul hsz (Nat.le_succ _)
    have hmul2 : Q.size ≤ fuel_u.length * (k + n + 1) :=
      le_trans hsz (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hmul3 : 10 * fuel_u.length * (k + n + 1) = 10 * (fuel_u.length * (k + n + 1)) := by ring
    omega
  have hloop : ∀ (cl : List Bool), cl.length ≤ fuel + 1 →
      ∃ (Q : CertificateProfile G) (done : List Bool),
        (done = [true] ∨ done = []) ∧
        Q.size ≤ cl.length ∧
        rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl =
          packPair done (packPair (unpackFst (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))
            (packPair (unpackFst (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl))))
              (packPair (unpackFst (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))))
                (packPair (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl))))))
                  (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))))))))) ∧
        ProfileRep Q (k_u ++ n_u)
          (unpackFst (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))
          (unpackFst (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl))))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) cl)))))) ∧
        (done = [true] → RankProfile.search (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) fuel RankProfile.empty = some Q) ∧
        (done = [] → cl.length ≤ fuel →
          RankProfile.search (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) fuel RankProfile.empty =
          RankProfile.search (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) (fuel - cl.length) Q) := by
    intro cl hcl
    induction cl with
    | nil =>
      refine ⟨RankProfile.empty, [], Or.inr rfl, Nat.zero_le _, ?_, ?_, (fun h => by cases h), (fun _ _ => rfl)⟩
      · simp [rawLoop, initSt]
      · simpa [rawLoop, initSt] using profileRep_empty G (k_u ++ n_u) hv
    | cons b cs ih =>
      rcases ih (by simp at hcl; omega) with ⟨Q, done, hdone, hQsz, hpack, hQrep, hifT, hifF⟩
      set st := rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) cs
      set r_u := unpackFst (unpackSnd st)
      set rA := unpackFst (unpackSnd (unpackSnd st))
      set rB := unpackFst (unpackSnd (unpackSnd (unpackSnd st)))
      set cA := unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))
      set cB := unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st))))
      have hst_eq : rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (b :: cs) =
          selectProfileStep k_u n_u t_u adj xTape st := rfl
      rcases hdone with rfl | rfl
      · have hstep_id : selectProfileStep k_u n_u t_u adj xTape st = st := by
          conv_lhs => rw [hpack]
          unfold selectProfileStep
          simp only [unpackFst_packPair, iteBits_true]
          exact hpack.symm
        rw [hst_eq, hstep_id]
        exact ⟨Q, [true], Or.inl rfl, Nat.le_succ_of_le hQsz, hpack, hQrep, (fun _ => hifT rfl), (fun h => by cases h)⟩
      · have hsp := selectProfileStep_spec G Q k_u n_u t_u adj xTape r_u rA rB cA cB
          hk hn hQrep.2.1 ht hk_true hn_true hadj hQrep t htape
        have hcs_le : cs.length ≤ fuel := by simp at hcl; omega
        have hsearch := hifF rfl hcs_le
        rw [hst_eq, hpack]
        cases hnx : Q.next (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) with
        | none =>
          dsimp only [x] at hnx hsp
          rw [hnx] at hsp
          dsimp only at hsp
          rw [hsp]
          refine ⟨Q, [true], Or.inl rfl, Nat.le_succ_of_le hQsz, ?_, ?_, ?_, (fun h => by cases h)⟩
          · simp
          · simpa using hQrep
          · intro _
            dsimp only [x] at hsearch
            rw [hsearch]
            cases hrem : fuel - cs.length with
            | zero => simp [RankProfile.search, hnx]
            | succ m => simp [RankProfile.search, hnx]
        | some qe =>
          rcases qe with ⟨q, e⟩
          dsimp only [x] at hnx hsp
          rw [hnx] at hsp
          dsimp only at hsp
          rcases hsp with ⟨hfst', hrep'⟩
          set st' := selectProfileStep k_u n_u t_u adj xTape (packPair [] (packPair r_u (packPair rA (packPair rB (packPair cA cB)))))
          have hpack' : st' = packPair [] (packPair (unpackFst (unpackSnd st'))
              (packPair (unpackFst (unpackSnd (unpackSnd st')))
                (packPair (unpackFst (unpackSnd (unpackSnd (unpackSnd st'))))
                  (packPair (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd st')))))
                    (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd st'))))))))) := by
            unfold st' selectProfileStep at hfst' ⊢
            simp only [unpackFst_packPair, unpackSnd_packPair, iteBits_false] at hfst' ⊢
            cases hf : unpackFst (firstIdxAux _ k_u) with
            | nil => rw [hf, iteBits_false, unpackFst_packPair] at hfst'; cases hfst'
            | cons c cs' =>
              cases c with
              | false => rw [hf] at hfst'; simp [iteBits, unpackFst_packPair] at hfst'
              | true => simp [hf, iteBits]
          refine ⟨Q.extend q e, [], Or.inr rfl, by simp [RankProfile.extend]; omega, hpack', hrep',
            (fun h => by cases h), ?_⟩
          intro _ hlen_le
          have hcs_lt : cs.length < fuel := by simp at hlen_le; omega
          have hsub : fuel - cs.length = (fuel - (b :: cs).length) + 1 := by simp; omega
          rw [hsearch, hsub, RankProfile.search, hnx]
  have hfuel_len : fuel_u.length = fuel + 1 := by simp [fuel_u, fuel, hk]
  have hfixed : fixedLoop cap initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) fuel_u =
      rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) fuel_u := by
    apply fixedLoop_eq_rawLoop_of_len
    intro p hp
    rcases hloop p (by omega) with ⟨Q, done, hdone, hQsz, hpack, hQrep, _, _⟩
    rw [hpack]
    exact hst_len (by rcases hdone with rfl | rfl <;> simp) hQrep (by omega)
  have hres_eq : res = rawLoop initSt (fun _ st => selectProfileStep k_u n_u t_u adj xTape st) fuel_u := by
    unfold res selectCertificateProfileBits
    exact hfixed
  rw [hres_eq]
  rcases hloop fuel_u (le_of_eq hfuel_len) with ⟨Q, done, hdone, hQsz, hpack, hQrep, hifT, _⟩
  have hcard : Fintype.card (UpperPair (Fin k)) = fuel := by
    rw [Fintype.card_subtype]
    have hbi : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hm1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
        have hm2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (ne_of_lt hp1)
        · exact Prod.ext h1 h2
        · exact absurd (lt_trans hp1 (by rw [h1, h2]; exact hp2)) (lt_irrefl _)
        · exact absurd (h1.trans h2.symm) (ne_of_lt hp1)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
    rw [hbi, Finset.card_powersetCard, Finset.card_fin]
  have hsearch_P : RankProfile.search (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) fuel RankProfile.empty = some P := by
    rw [← hcard]; exact hP
  rcases hdone with rfl | rfl
  · have hQP : Q = P := Option.some.inj ((hifT rfl).symm.trans hsearch_P)
    subst hQP
    refine ⟨?_, hQrep⟩
    rw [hpack, unpackFst_packPair]
  · exfalso
    have hprev := hloop (List.replicate fuel true) (by simp)
    rcases hprev with ⟨Qf, donef, hdonef, _, hpackf, hQfre, hifTf, hifFf⟩
    have hfuel_eq : fuel_u = true :: List.replicate fuel true := by simp [fuel_u, fuel, hk]
    rw [hfuel_eq] at hpack
    rcases hdonef with rfl | rfl
    · have hstep_id : selectProfileStep k_u n_u t_u adj xTape
          (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true)) =
          rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true) := by
        conv_lhs => rw [hpackf]
        unfold selectProfileStep
        simp only [unpackFst_packPair, iteBits_true]
        exact hpackf.symm
      have h1 := congrArg unpackFst hpack
      simp only [rawLoop, hstep_id, unpackFst_packPair] at h1
      rw [hpackf, unpackFst_packPair] at h1
      cases h1
    · have hsp_f := selectProfileStep_spec G Qf k_u n_u t_u adj xTape
        (unpackFst (unpackSnd (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true))))
        (unpackFst (unpackSnd (unpackSnd (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true)))))
        (unpackFst (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true))))))
        (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true)))))))
        (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (rawLoop initSt (fun _ s => selectProfileStep k_u n_u t_u adj xTape s) (List.replicate fuel true)))))))
        hk hn hQfre.2.1 ht hk_true hn_true hadj hQfre t htape
      have hsearch_f := hifFf rfl (by simp)
      simp only [List.length_replicate, Nat.sub_self, RankProfile.search] at hsearch_f
      rw [hsearch_P] at hsearch_f
      cases hnx : Qf.next (evaluateCertificateMatrix G x) (upperPairList k) (orientedEdgeList G) with
      | none =>
        dsimp only [x] at hnx hsp_f
        rw [hnx] at hsp_f; dsimp only at hsp_f
        have h1 := congrArg unpackFst hpack
        simp only [rawLoop] at h1
        rw [hpackf, hsp_f, unpackFst_packPair, unpackFst_packPair] at h1
        cases h1
      | some qe =>
        simp [hnx] at hsearch_f

end CertificateProfileSearchAlignment
end MMN.RandomizedQuartic
