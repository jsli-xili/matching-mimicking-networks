/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.Complete
import Mathlib.Tactic.Tauto

/-!
# Single-block replacement

Proves matching-lifting equivalences for replacing an odd block by a selected root and
characterizes the resulting feasible states.
-/

namespace MMN
open scoped Classical

section Fibers

variable {V W : Type*}

/-- Assemble local matchings on the inverse images of the edges of a matching.
The inverse images are restricted to the desired output vertex set. -/
theorem matchingOn_of_pair_preimages [LinearOrder W]
    (G : SimpleGraph V) (P : SimpleGraph W) (q : V → W)
    (Z : Set V) (T : Set W) (hq : ∀ x ∈ Z, q x ∈ T)
    (hP : MatchingOn P T)
    (hedge : ∀ a b, a ∈ T → b ∈ T → P.Adj a b →
      MatchingOn G {x | x ∈ Z ∧ (q x = a ∨ q x = b)}) :
    MatchingOn G Z := by
  classical
  obtain ⟨p,hp,ha⟩ := hP
  let R := {w : W // w ∈ T ∧ w < p w}
  let B (i : R) : Set V := {x | x ∈ Z ∧ (q x = i.val ∨ q x = p i.val)}
  have hcover : ∀ x ∈ Z, ∃ i, x ∈ B i := by
    intro x hx
    have ht := hq x hx
    by_cases hlt : q x < p (q x)
    · exact ⟨⟨q x,ht,hlt⟩,hx,Or.inl rfl⟩
    · have hlt' : p (q x) < q x :=
        lt_of_le_of_ne (le_of_not_gt hlt) (ha _ ht).1.ne.symm
      let i : R := ⟨p (q x),(ha _ ht).2,by rw [hp]; exact hlt'⟩
      refine ⟨i,hx,Or.inr ?_⟩
      change q x = p (p (q x))
      rw [hp]
  have hmin (i : R) (x : V) (hx : x ∈ B i) : min (q x) (p (q x)) = i.val := by
    rcases hx.2 with h | h
    · rw [h, min_eq_left i.prop.2.le]
    · rw [h,hp,min_eq_right i.prop.2.le]
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (Subtype.ext ((hmin i x hx).symm.trans (hmin j x hy)))
  exact matchingOn_of_disjoint_cover G Z B (fun _ _ hx => hx.1) hcover hdis
    (fun i => hedge i.val (p i.val) i.prop.1 (ha _ i.prop.1).2 (ha _ i.prop.1).1)

end Fibers

section SingleRoot

variable {V : Type*} [LinearOrder V]

/-- Collapse one block onto its root. Only the root and the vertices outside
`D` are active in the quotient. -/
noncomputable def rootCollapse (D : Set V) (r : V) (x : V) : V := by
  classical
  exact if x ∈ D then r else x

noncomputable def rootQuotient (G : SimpleGraph V) (D : Set V) (r : V) : SimpleGraph V :=
  fiberQuotient G (fun x => some (rootCollapse D r x))

/-- The state of the quotient on the original label type, with deleted
vertices excluded. -/
def rootState (D : Set V) (r : V) (Y : Set V) : Set V :=
  {x | x ∈ Y ∧ (x ∉ D ∨ x = r)}

theorem rootCollapse_fiber_root (D : Set V) (r : V) (hr : r ∈ D) :
    compressionFiber (fun x => some (rootCollapse D r x)) r = D := by
  classical
  ext x
  change (some (rootCollapse D r x) = some r) ↔ x ∈ D
  by_cases hx : x ∈ D
  · simp [rootCollapse,hx]
  · have hne : x ≠ r := fun h => hx (h.symm ▸ hr)
    simp [rootCollapse,hx,hne]

theorem rootCollapse_fiber_outside (D : Set V) (r v : V) (hr : r ∈ D) (hv : v ∉ D) :
    compressionFiber (fun x => some (rootCollapse D r x)) v = {v} := by
  classical
  ext x
  change (some (rootCollapse D r x) = some v) ↔ x = v
  by_cases hx : x ∈ D
  · have hrv : r ≠ v := fun h => hv (h ▸ hr)
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    simp [rootCollapse,hx,hrv,hxv]
  · simp [rootCollapse,hx]

private theorem matchingOn_pair_iff {G : SimpleGraph V} {x y : V} (hne : x ≠ y) :
    MatchingOn G ({x} ∪ {y} : Set V) ↔ G.Adj x y := by
  constructor
  · rintro ⟨p,_,hp⟩
    have h := hp x (Or.inl rfl)
    rcases h.2 with he | he
    · exact False.elim (h.1.ne he.symm)
    · rw [show p x = y from he] at h
      exact h.1
  · intro h
    apply matchingOn_insert_pair h (Or.inl rfl) (Or.inr rfl)
    have he : ({x} ∪ {y} : Set V) ∩ away x y = ∅ := by
      ext z; simp [away]; tauto
    rw [he]
    exact ⟨id,fun _ => rfl,fun _ hz => False.elim hz⟩

/-- On surviving nonroot vertices the candidate uses exactly the original edges. -/
theorem rootQuotient_adj_outside (G : SimpleGraph V) (D : Set V) (r : V) (hr : r ∈ D)
    {x y : V} (hx : x ∉ D) (hy : y ∉ D) :
    (rootQuotient G D r).Adj x y ↔ G.Adj x y := by
  change (x ≠ y ∧ MatchingOn G
    (compressionFiber (fun x => some (rootCollapse D r x)) x ∪
      compressionFiber (fun x => some (rootCollapse D r x)) y)) ↔ _
  rw [rootCollapse_fiber_outside D r x hr hx,rootCollapse_fiber_outside D r y hr hy]
  constructor
  · rintro ⟨hne,hm⟩
    exact (matchingOn_pair_iff hne).mp hm
  · intro h
    exact ⟨h.ne,(matchingOn_pair_iff h.ne).mpr h⟩

/-- A root edge is precisely one perfect-matching query on the block plus
one external vertex. -/
theorem rootQuotient_adj_root (G : SimpleGraph V) (D : Set V) (r : V) (hr : r ∈ D)
    {y : V} (hy : y ∉ D) :
    (rootQuotient G D r).Adj r y ↔ MatchingOn G (D ∪ {y}) := by
  change (r ≠ y ∧ MatchingOn G
    (compressionFiber (fun x => some (rootCollapse D r x)) r ∪
      compressionFiber (fun x => some (rootCollapse D r x)) y)) ↔ _
  rw [rootCollapse_fiber_root D r hr,rootCollapse_fiber_outside D r y hr hy]
  exact ⟨And.right,fun h => ⟨fun he => hy (he ▸ hr),h⟩⟩

/-- Root replacement never introduces a new matching state. -/
theorem matchingOn_of_rootQuotient (G : SimpleGraph V) (D : Set V) (r : V) (hr : r ∈ D)
    (Y : Set V) (hD : D ⊆ Y)
    (h : MatchingOn (rootQuotient G D r) (rootState D r Y)) : MatchingOn G Y := by
  classical
  let q : V → Option V := fun x => some (rootCollapse D r x)
  have he : deletedFiber q = ∅ := by ext x; simp [deletedFiber,q]
  have hm : MatchingOn G (deletedFiber q) := by
    rw [he]
    exact ⟨id,fun _ => rfl,fun _ hx => False.elim hx⟩
  have hl := matchingOn_fiberQuotient_lift G q (rootState D r Y) hm h
  have hs : liftedState q (rootState D r Y) = Y := by
    ext x
    change (q x = none ∨ ∃ w ∈ rootState D r Y, q x = some w) ↔ x ∈ Y
    have hq : q x ≠ none := by simp [q]
    constructor
    · rintro (hn | ⟨w,hw,he⟩)
      · exact False.elim (hq hn)
      · by_cases hx : x ∈ D
        · exact hD hx
        · have h : x = w := by simpa [q,rootCollapse,hx] using he
          exact h.symm ▸ hw.1
    · intro hx
      right
      by_cases hd : x ∈ D
      · exact ⟨r,⟨hD hr,Or.inr rfl⟩,by simp [q,rootCollapse,hd]⟩
      · exact ⟨x,⟨hx,Or.inl hd⟩,by simp [q,rootCollapse,hd]⟩
  rw [hs] at hl
  exact hl

/-- A matching supported outside the block is unchanged by root replacement. -/
private theorem matchingOn_rootQuotient_outside (G : SimpleGraph V) (D : Set V) (r : V)
    (hr : r ∈ D) (A : Set V) (hA : ∀ x ∈ A, x ∉ D) (hm : MatchingOn G A) :
    MatchingOn (rootQuotient G D r) A := by
  obtain ⟨p,hp,ha⟩ := hm
  exact ⟨p,hp,fun x hx => ⟨(rootQuotient_adj_outside G D r hr
    (hA x hx) (hA _ (ha x hx).2)).mpr (ha x hx).1,(ha x hx).2⟩⟩

/-- Lift a matching of the simultaneous compression to the quotient retaining
all blocks except `D`. The root `r` is matched to a singleton fiber; the
local matching on `D` together with that singleton certifies the quotient edge. -/
theorem matchingOn_single_root_of_supported (G P : SimpleGraph V) (cv : V → V)
    (Y D : Set V) (r : V) (hr : r ∈ D) (hD : D ⊆ Y)
    (hFiber : ∀ x, cv x = r ↔ x ∈ D)
    (hid : ∀ x, cv (cv x) = cv x) (hY : ∀ x, cv x ∈ Y ↔ x ∈ Y)
    (hclosed : ∀ x y, cv x = x → P.Adj x y → cv y = y)
    (hedge : ∀ x y, cv x = x → cv y = y → P.Adj x y →
      MatchingOn G ({v | cv v = x} ∪ {v | cv v = y}))
    (hroot : ∀ y, cv y = y → P.Adj r y → {v | cv v = y} = {y})
    (hP : MatchingOn P Y) : MatchingOn (rootQuotient G D r) (rootState D r Y) := by
  classical
  let T : Set V := {x | x ∈ Y ∧ cv x = x}
  let Z := rootState D r Y
  have hT : MatchingOn P T := by
    obtain ⟨p,hp,ha⟩ := hP
    exact ⟨p,hp,fun x hx => ⟨(ha x hx.1).1,(ha x hx.1).2,hclosed x (p x) hx.2 (ha x hx.1).1⟩⟩
  have hq : ∀ x ∈ Z, cv x ∈ T := fun x hx => ⟨(hY x).mpr hx.1,hid x⟩
  apply matchingOn_of_pair_preimages (rootQuotient G D r) P cv Z T hq hT
  intro a b ha hb hab
  have hm := hedge a b ha.2 hb.2 hab
  have hlocal (x y : V) (hx : x ∈ T) (hy : y ∈ T) (hxy : P.Adj x y)
      (hxr : x = r) : MatchingOn (rootQuotient G D r) {v | v ∈ Z ∧ (cv v = x ∨ cv v = y)} := by
    subst x
    have hyD : y ∉ D := fun h => hxy.ne (((hFiber y).mpr h).symm.trans hy.2)
    have hsy := hroot y hy.2 hxy
    have hpair : ({v | cv v = r} : Set V) = D := by ext v; exact hFiber v
    have hM := hedge r y hx.2 hy.2 hxy
    rw [hpair,hsy] at hM
    have hadj := (rootQuotient_adj_root G D r hr hyD).mpr hM
    have he : {v | v ∈ Z ∧ (cv v = r ∨ cv v = y)} = ({r} ∪ {y} : Set V) := by
      ext v
      constructor
      · rintro ⟨hv,h | h⟩
        · rcases hv.2 with hn | he
          · exact False.elim (hn ((hFiber v).mp h))
          · exact Or.inl he
        · right
          have hv' : v ∈ ({w | cv w = y} : Set V) := h
          rw [hsy] at hv'
          exact hv'
      · rintro (he | he)
        · have he' : v = r := he
          subst v
          exact ⟨⟨hD hr,Or.inr rfl⟩,Or.inl ((hFiber r).mpr hr)⟩
        · have he' : v = y := he
          subst v
          exact ⟨⟨hy.1,Or.inl hyD⟩,Or.inr hy.2⟩
    rw [he]
    exact (matchingOn_pair_iff hadj.ne).mpr hadj
  by_cases har : a = r
  · exact hlocal a b ha hb hab har
  by_cases hbr : b = r
  · have h := hlocal b a hb ha hab.symm hbr
    simpa only [or_comm] using h
  let A : Set V := {v | cv v = a} ∪ {v | cv v = b}
  have hA : ∀ v ∈ A, v ∉ D := by
    intro v hv hd
    have hc := (hFiber v).mpr hd
    rcases hv with h | h
    · exact har (h.symm.trans hc)
    · exact hbr (h.symm.trans hc)
  have hAZ : A = {v | v ∈ Z ∧ (cv v = a ∨ cv v = b)} := by
    ext v
    constructor
    · intro hv
      have hvY : cv v ∈ Y := by
        rcases hv with h | h
        · exact h.symm ▸ ha.1
        · exact h.symm ▸ hb.1
      exact ⟨⟨(hY v).mp hvY,Or.inl (hA v hv)⟩,hv⟩
    · exact fun h => h.2
  rw [← hAZ]
  exact matchingOn_rootQuotient_outside G D r hr A hA hm

end SingleRoot
end MMN

namespace MMN
open scoped Classical

namespace RegularLayout

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} {S I : Set V} {C : OddBarrier G S}
variable {f : V → V} {k : ℕ}

/-- Root-to-root entries in the padded support are zero. Hence the partner
of an omitted root has a singleton fiber. -/
theorem singleton_fiber_of_root_adj (L : RegularLayout (I := I) C f k)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V) (r : L.Roots) (y : V)
    (hy : L.collapseV B y = y)
    (h : (L.support B a).Adj (f (L.a r)) y) :
    {v | L.collapseV B v = y} = {y} := by
  rw [L.collapseV_fiber B y]
  have hy' := (L.collapseV_fixed_iff B y).mp hy
  have hn : ¬ L.isOmittedRoot B (L.e.symm y) := by
    rintro ⟨s,_,hs⟩
    have he : y = L.e (.inr (.inr s)) := (L.e.symm_apply_eq).mp hs
    have hh : (L.support B a).Adj (L.e (.inr (.inr r))) (L.e (.inr (.inr s))) := by
      rw [L.eR,← he]
      exact h
    have hz := (L.support_iff B a _ _).mp hh
    exact hz rfl
  rw [L.fiber_singleton B _ hy' hn, Equiv.apply_symm_apply]

/-- The simultaneous algebraic certificate implies safety of each omitted
regular odd block, without constructing an algebraic matrix in the algorithm. -/
theorem omitted_root_safe (L : RegularLayout (I := I) C f k)
    (hI : I ⊆ S) (hf : Function.Involutive f)
    (B : Finset L.Roots) (a : L.Roots → FieldExt V) (ha : ∀ r ∈ B, a r ≠ 0)
    (r : L.Roots) (hr : r ∉ B) (Y : Set V) (hY : I ⊆ Y)
    (hforward : MatchingOn G Y → MatchingOn (L.support B a) Y) :
    MatchingOn G Y ↔ MatchingOn (rootQuotient G (C.D r.val) (f (L.a r)))
      (rootState (C.D r.val) (f (L.a r)) Y) := by
  have hD : (C.D r.val : Set V) ⊆ Y := (L.blockInternal r).trans hY
  have hFiber : {v | L.collapseV B v = f (L.a r)} = (C.D r.val : Set V) := by
    rw [L.collapseV_fiber B,← L.eR r,Equiv.symm_apply_apply,L.fiber_root B r hr]
  have hcv (x : V) : L.collapseV B x ∈ Y ↔ x ∈ Y := by
    rcases L.collapseV_eq_or_internal B x with he | ⟨hx,hcx⟩
    · rw [he]
    · exact ⟨fun _ => hY hx,fun _ => hY hcx⟩
  constructor
  · intro hm
    apply matchingOn_single_root_of_supported G (L.support B a) (L.collapseV B)
      Y (C.D r.val) (f (L.a r)) (L.rootD r) hD
    · intro x
      change x ∈ ({v | L.collapseV B v = f (L.a r)} : Set V) ↔ x ∈ (C.D r.val : Set V)
      rw [hFiber]
    · exact L.collapseV_idem B
    · exact hcv
    · exact L.collapseV_closed hI B a
    · exact L.collapseV_edge hI hf B a ha
    · exact fun y hy h => L.singleton_fiber_of_root_adj B a r y hy h
    · exact hforward hm
  · exact matchingOn_of_rootQuotient G _ _ (L.rootD r) Y hD

/-- The bound on the selected family forces a nonsingleton omitted block, giving a safe
    root replacement. -/
theorem exists_safe_regular_root (L : RegularLayout (I := I) C f k)
    (hI : I ⊆ S) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (hlarge : (5*k).choose 2 < regularLargeCount C I f) :
    ∃ r : L.Roots, (C.D r.val).card ≠ 1 ∧
      ∀ Y : Set V, I ⊆ Y →
        (MatchingOn G Y ↔ MatchingOn (rootQuotient G (C.D r.val) (f (L.a r)))
          (rootState (C.D r.val) (f (L.a r)) Y)) := by
  classical
  obtain ⟨B,hB,a,ha,hforward⟩ := L.actual_selection hI hf hm
  let large : Finset L.Roots := Finset.univ.filter (fun r => (C.D r.val).card ≠ 1)
  have hc : large.card = regularLargeCount C I f := rfl
  have hlt : B.card < large.card := by
    rw [hc]
    exact lt_of_le_of_lt (hB.trans (Nat.choose_le_choose 2 L.Wcard)) hlarge
  have hn : ¬ large ⊆ B := fun h => (not_lt_of_ge (Finset.card_le_card h)) hlt
  obtain ⟨r,hrlarge,hrB⟩ : ∃ r ∈ large, r ∉ B := by
    by_contra! h
    exact hn h
  exact ⟨r,(Finset.mem_filter.mp hrlarge).2,fun Y hY =>
    L.omitted_root_safe hI hf B a ha r hrB Y hY (hforward Y hY)⟩

end RegularLayout
end MMN

namespace MMN
open scoped Classical

/-- The retained labels of a root replacement; the root itself is never removed. -/
def rootReplacementVertices {V : Type*} [DecidableEq V]
    (U D : Finset V) (r : V) : Finset V := U \ D.erase r

theorem mem_rootReplacementVertices {V : Type*} [DecidableEq V]
    (U D : Finset V) (r x : V) :
    x ∈ rootReplacementVertices U D r ↔ x ∈ rootState (D : Set V) r (U : Set V) := by
  classical
  unfold rootReplacementVertices
  rw [Finset.mem_sdiff]
  change (x ∈ U ∧ x ∉ D.erase r) ↔ (x ∈ U ∧ (x ∉ D ∨ x = r))
  rw [Finset.mem_erase]
  tauto

/-- An odd nonsingleton block replacement removes at least two vertices. -/
theorem rootReplacementVertices_card_add_two_le {V : Type*} [DecidableEq V]
    (U D : Finset V) (r : V) (hsub : D ⊆ U) (hr : r ∈ D)
    (hodd : Odd D.card) (hlarge : D.card ≠ 1) :
    (rootReplacementVertices U D r).card + 2 ≤ U.card := by
  have hsub' : D.erase r ⊆ U := fun x hx => hsub (Finset.mem_erase.mp hx).2
  have hle := Finset.card_le_card hsub'
  have hcard := Finset.card_sdiff_of_subset hsub'
  have herase := Finset.card_erase_of_mem hr
  obtain ⟨j,hj⟩ := hodd
  unfold rootReplacementVertices
  rw [hcard]
  omega

end MMN

namespace MMN
open scoped Classical

/-- If the barrier has more than `(5*k).choose 2` nonsingleton regular
    blocks, one of them admits a state-preserving replacement by its root. -/
theorem exists_safe_regular_block {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {S I : Set V} (C : OddBarrier G S)
    (T : Finset V) (k : ℕ) (hT : ∀ x : V, x ∈ T ↔ x ∉ I) (hTk : T.card ≤ k)
    (hI : I ⊆ S) (f : V → V) (hf : Function.Involutive f)
    (hm : ∀ x ∈ I, G.Adj x (f x) ∧ f x ∈ I)
    (hlarge : (5*k).choose 2 < regularLargeCount C I f) :
    ∃ c : regularOdd C I f, ∃ a : V,
      a ∈ internalBarrier C I ∧ f a ∈ C.D c.val ∧
      (C.D c.val : Set V) ⊆ I ∧ (C.D c.val).card ≠ 1 ∧
      ∀ Y : Set V, I ⊆ Y →
        (MatchingOn G Y ↔ MatchingOn (rootQuotient G (C.D c.val) (f a))
          (rootState (C.D c.val) (f a) Y)) := by
  obtain ⟨L⟩ := exists_regular_layout (I := I) C T k hT hTk hI f hf hm
  obtain ⟨r,hr,hsafe⟩ := L.exists_safe_regular_root hI hf hm hlarge
  exact ⟨r,L.a r,L.aB r,L.rootD r,L.blockInternal r,hr,hsafe⟩

end MMN

namespace MMN
open scoped Classical

/-- The internal labels retained by a single-block replacement. -/
def rootKeep {k n : ℕ} (D : Finset (Vertex k n)) (r : Vertex k n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (Sum.inr i : Vertex k n) ∉ D ∨ Sum.inr i = r)

/-- The compact candidate is indexed by the surviving labels of the ambient quotient. -/
noncomputable def rootCandidate {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (D : Finset (Vertex k n)) (r : Vertex k n) : SimpleGraph (Fin k ⊕ ↥(rootKeep D r)) :=
  (rootQuotient G D r).comap (keptEmbedding (rootKeep D r))

/-- Restrict a terminal state to the compact candidate. -/
theorem rootCandidate_matching_iff {k n : ℕ} (G : SimpleGraph (Vertex k n))
    (D : Finset (Vertex k n)) (r : Vertex k n) (hD : (D : Set (Vertex k n)) ⊆ retained ∅)
    (X : Finset (Fin k)) :
    MatchingOn (rootCandidate G D r) (quotientState X) ↔
      MatchingOn (rootQuotient G D r) (rootState D r (retained X)) := by
  classical
  let e := keptEmbedding (k := k) (rootKeep D r)
  let Y := rootState (D : Set (Vertex k n)) r (retained X)
  have hrange : Y ⊆ Set.range e := by
    intro v hv
    cases v with
    | inl t => exact ⟨.inl t,rfl⟩
    | inr i =>
      have hi : i ∈ rootKeep D r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.2⟩
      exact ⟨.inr ⟨i,hi⟩,rfl⟩
  have hpre : e ⁻¹' Y = quotientState X := by
    ext v
    cases v with
    | inl t =>
      have ht : (Sum.inl t : Vertex k n) ∉ D := by
        intro h
        have hh := hD h
        simp [retained] at hh
      change (t ∈ X ∧ ((Sum.inl t : Vertex k n) ∉ D ∨ Sum.inl t = r)) ↔ t ∈ X
      simp [ht]
    | inr i =>
      change (True ∧ ((Sum.inr i.val : Vertex k n) ∉ D ∨ Sum.inr i.val = r)) ↔ True
      exact ⟨fun _ => trivial,fun _ => ⟨trivial,(Finset.mem_filter.mp i.prop).2⟩⟩
  have h := matchingOn_comap_embedding e (rootQuotient G D r) Y hrange
  rw [hpre] at h
  exact h

end MMN
