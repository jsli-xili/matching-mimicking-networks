/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.DeficiencyBarrier

/-!
# Tight terminal barriers

Transfers an even-deficiency barrier from a padded graph to the original graph and
derives the tight odd-block system used in the quadratic lower bound.
-/

namespace MMN

variable {k n : ℕ}

/-- Vertices of terminals omitted from a state, in the ambient graph. -/
def omittedVertices (X : Finset (Fin k)) (n : ℕ) : Finset (Vertex k n) :=
  Xᶜ |>.map ⟨Sum.inl,Sum.inl_injective⟩

@[simp] theorem omittedVertices_card (X : Finset (Fin k)) :
    (omittedVertices X n).card = k-X.card := by
  simp [omittedVertices,Finset.card_compl]

theorem retained_eq_compl_omitted (X : Finset (Fin k)) :
    retained (n := n) X = (omittedVertices X n : Set (Vertex k n))ᶜ := by
  ext x
  cases x <;> simp [retained,omittedVertices,Finset.mem_map]

private def originalEmbedding (k n q : ℕ) : Vertex k n ↪ PaddingVertex k n q :=
  ⟨Sum.inl,Sum.inl_injective⟩

private def auxiliaryEmbedding (k n q : ℕ) : Fin q ↪ PaddingVertex k n q :=
  ⟨Sum.inr,Sum.inr_injective⟩

private theorem paddingActive_ncard {q : ℕ} (A : Finset (Fin q)) :
    (paddingActive (k := k) (n := n) A).ncard = k+n+A.card := by
  let e := originalEmbedding k n q
  let a := auxiliaryEmbedding k n q
  let P := (Finset.univ : Finset (Vertex k n)).map e
  let Q := A.map a
  have h : (paddingActive (k := k) (n := n) A) = (↑(P ∪ Q) : Set (PaddingVertex k n q)) := by
    ext v
    cases v <;> simp [paddingActive,P,Q,e,a,originalEmbedding,auxiliaryEmbedding,Finset.mem_map]
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨d,_,he⟩ := Finset.mem_map.mp hw
    cases he
  rw [h,Set.ncard_coe_finset,Finset.card_union_of_disjoint hd]
  simp [P,Q,Vertex]

/-- A maximum-cardinality feasible state omitting at least two terminals
produces a tight closed odd-block system on the original graph. The resulting
system is indexed entirely by vertices of the original graph. -/
theorem exists_tight_terminal_barrier (G : SimpleGraph (Vertex k n))
    (Y : Finset (Fin k)) (hY : Feasible G Y)
    (hmax : ∀ X, Feasible G X → X.card ≤ Y.card)
    (hq : 2 ≤ k-Y.card) :
    ∃ C : OddBarrier G Set.univ, C.m = C.B.card + (k-Y.card) := by
  classical
  let q := k-Y.card
  have hYk : Y.card ≤ k := by simpa using Finset.card_le_univ Y
  obtain ⟨A,E,hA,hE,hdis,hmAE,hnA⟩ := exists_padding_split G Y hY hmax hq
  have heven : Even (paddingActive (k := k) (n := n) A).ncard := by
    obtain ⟨b,hb⟩ := padding_even_of_feasible G Y hY
    rw [paddingActive_ncard,hA]
    exact ⟨b-1,by omega⟩
  obtain ⟨C,hgap⟩ := exists_even_deficiency_barrier (terminalPadding G q) (paddingActive A) heven hnA
  let e := originalEmbedding k n q
  let a := auxiliaryEmbedding k n q
  have hall : A.map a ⊆ C.B := by
    exact paddingBarrier_contains_aux G A E hdis (by rw [hE]; decide) C hmAE
  let B : Finset (Vertex k n) := Finset.univ.filter (fun v => e v ∈ C.B)
  let D (c : Fin C.m) : Finset (Vertex k n) := Finset.univ.filter (fun v => e v ∈ C.D c)
  have hbmem (v : Vertex k n) : v ∈ B ↔ e v ∈ C.B := by simp [B]
  have hdmem (c : Fin C.m) (v : Vertex k n) : v ∈ D c ↔ e v ∈ C.D c := by simp [D]
  have hBmap : B.map e ∪ A.map a = C.B := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
        exact (hbmem x).mp hx
      · exact hall hv
    · intro hv
      cases v with
      | inl x =>
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,(hbmem x).mpr hv,rfl⟩)
      | inr i =>
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,C.Bsub hv,rfl⟩)
  have hBdis : Disjoint (B.map e) (A.map a) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp hw
    cases he
  have hBcard : C.B.card = B.card + A.card := by
    rw [← hBmap,Finset.card_union_of_disjoint hBdis,Finset.card_map,Finset.card_map]
  have hDmap (c : Fin C.m) : (D c).map e = C.D c := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (hdmem c x).mp hx
    · intro hv
      cases v with
      | inl x => exact Finset.mem_map.mpr ⟨x,(hdmem c x).mpr hv,rfl⟩
      | inr i =>
        have hi : i ∈ A := C.Dsub c hv
        have hiB : (Sum.inr i : PaddingVertex k n q) ∈ C.B :=
          hall (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
        exact False.elim (C.Dout c _ hv hiB)
  have hlow : B.card + q ≤ C.m := by
    rw [hBcard,hA] at hgap
    change 2 ≤ q at hq
    omega
  let C' : OddBarrier G Set.univ := by
    refine ⟨B,C.m,D,fun _ _ => trivial,fun _ _ _ => trivial,?_,?_,?_,?_,?_⟩
    · intro c v hv hb
      exact C.Dout c (e v) ((hdmem c v).mp hv) ((hbmem v).mp hb)
    · intro c d hcd
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact Finset.disjoint_left.mp (C.Ddis c d hcd) ((hdmem c v).mp hv) ((hdmem d v).mp hw)
    · intro c
      have h := C.Dodd c
      rw [← hDmap c,Finset.card_map] at h
      exact h
    · intro c x hx y _ hxy hyB
      apply (hdmem c y).mpr
      exact C.Dclosed c (e x) ((hdmem c x).mp hx) (e y) (by trivial) hxy
        (fun hy => hyB ((hbmem y).mpr hy))
    · change 2 ≤ q at hq
      omega
  have hmY : MatchingOn G (omittedVertices Y n : Set (Vertex k n))ᶜ := by
    rw [← retained_eq_compl_omitted]
    exact (feasible_iff_matchingOn G Y).mp hY
  have hup := C'.deficiency_le (omittedVertices Y n) hmY
  have hu := Finset.card_union_le C'.B (omittedVertices Y n)
  rw [omittedVertices_card] at hu
  change C.m ≤ (B ∪ omittedVertices Y n).card at hup
  change (B ∪ omittedVertices Y n).card ≤ B.card + (k-Y.card) at hu
  exact ⟨C',by change C.m = B.card + (k-Y.card); dsimp [q] at hlow; omega⟩

end MMN
