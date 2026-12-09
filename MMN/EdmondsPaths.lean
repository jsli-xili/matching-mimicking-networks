/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.EdmondsCore

/-!
# Alternating forests and blossom cycles

Path extraction, augmentation and odd-cycle construction.
-/

namespace MMN
namespace Edmonds

/-! ## 1. Core Definitions -/

/-- Walk up `parent` pointers until reaching a root (`parent x = x`) or exhausting `fuel`. -/
def pathToRoot {m : ℕ} (parent : Fin m → Fin m) : ℕ → Fin m → List (Fin m)
  | 0, x => [x]
  | fuel + 1, x =>
    if parent x = x then [x]
    else x :: pathToRoot parent fuel (parent x)

/-- Extract the odd-indexed consecutive pairs `[(l[1], l[2]), (l[3], l[4]), ...]` from a path. -/
def oddPairs {α : Type*} : List α → List (α × α)
  | _ :: b :: c :: rest => (b, c) :: oddPairs (c :: rest)
  | _ => []

/-- Apply a list of disjoint pair overrides to a matching involution. -/
def applyPairs {m : ℕ} (pairs : List (Fin m × Fin m)) (mate : Fin m → Fin m) (x : Fin m) : Fin m :=
  match pairs.find? (fun p => p.1 == x || p.2 == x) with
  | some p => if p.1 = x then p.2 else p.1
  | none => mate x

/-- Augment `mate` along the tree paths from `u` and `v` to their distinct roots plus edge `(u, v)`. -/
def augmentAlongPaths {m : ℕ} (mate parent : Fin m → Fin m) (u v : Fin m) : Fin m → Fin m :=
  let pu := pathToRoot parent (6 * m) u
  let pv := pathToRoot parent (6 * m) v
  applyPairs ((u, v) :: oddPairs pu ++ oddPairs pv) mate

/-- Find the lowest common ancestor `b` and ordered odd cycle `b :: segU.reverse ++ segV`
for two `S`-vertices `u, v` in the same alternating tree. -/
def findBlossomCycle {m : ℕ} (parent : Fin m → Fin m) (u v : Fin m) : Fin m × List (Fin m) :=
  let pu := pathToRoot parent (6 * m) u
  let pv := pathToRoot parent (6 * m) v
  let b := (pu.find? (fun x => x ∈ pv)).getD u
  let segU := pu.takeWhile (fun x => x != b)
  let segV := pv.takeWhile (fun x => x != b)
  (b, b :: segU.reverse ++ segV)

/-- Record of one contracted blossom for matching lifting. -/
structure BlossomRec (m : ℕ) where
  base : Fin m
  cyc : List (Fin m)
  preAdj : Fin m → Fin m → Bool

/-- Execution status of the flat-loop blossom search. -/
inductive SearchStatus (m : ℕ)
  | running
  | augment (u v : Fin m)
  | stuck

/-- State of Edmonds' flat-loop alternating-forest & blossom-contraction search on `Fin m`. -/
structure BlossomState (m : ℕ) where
  status : SearchStatus m
  act : Fin m → Bool
  cadj : Fin m → Fin m → Bool
  cmate : Fin m → Fin m
  inS : Fin m → Bool
  inT : Fin m → Bool
  parent : Fin m → Fin m
  root : Fin m → Fin m
  depth : Fin m → ℕ
  owner : Fin m → Fin m
  blossoms : List (BlossomRec m)

/-- Lift a matching back through a stack of contracted blossoms. -/
def liftBlossomStack {m : ℕ} : List (BlossomRec m) → (Fin m → Fin m) → (Fin m → Fin m)
  | [], mate => mate
  | r :: rest, mate => liftBlossomStack rest (liftOneBlossom r.preAdj r.cyc r.base mate)

/-- Active-graph symmetry & irreflexivity. -/
def SymmIrrefl {m : ℕ} (adj : Fin m → Fin m → Bool) : Prop :=
  (∀ x y, adj x y = adj y x) ∧ (∀ x, adj x x = false)

/-- Full invariant of `BlossomState m` relative to original `(adj, mate0)` and depth bound `D`. -/
structure BlossomInv {m : ℕ} (adj : Fin m → Fin m → Bool) (mate0 : Fin m → Fin m)
    (D : ℕ) (st : BlossomState m) : Prop where
  cadj_si : SymmIrrefl st.cadj
  cadj_act : ∀ x y, st.cadj x y = true → st.act x = true ∧ st.act y = true
  cmate_valid : ValidMatching st.cadj st.cmate
  cmate_inact : ∀ x, st.act x = false → st.cmate x = x
  S_act : ∀ x, st.inS x = true → st.act x = true
  T_act : ∀ x, st.inT x = true → st.act x = true
  ST_disj : ∀ x, ¬(st.inS x = true ∧ st.inT x = true)
  exp_inS : ∀ x, st.act x = true → st.cmate x = x → st.inS x = true
  T_matched_S : ∀ x, st.inT x = true → st.cmate x ≠ x ∧ st.inS (st.cmate x) = true
  S_matched_T : ∀ x, st.inS x = true → st.cmate x ≠ x → st.inT (st.cmate x) = true
  depth_le : ∀ x, st.depth x ≤ D
  root_spec : ∀ x, st.inS x = true → st.cmate x = x →
    st.depth x = 0 ∧ st.parent x = x ∧ st.root x = x
  T_forest : ∀ x, st.inT x = true →
    st.depth x % 2 = 1 ∧ st.inS (st.parent x) = true ∧ st.depth (st.parent x) < st.depth x ∧
    st.root (st.parent x) = st.root x ∧ st.cadj (st.parent x) x = true
  S_forest : ∀ x, st.inS x = true → st.cmate x ≠ x →
    st.depth x % 2 = 0 ∧ 0 < st.depth x ∧ st.parent x = st.cmate x ∧
    st.depth (st.parent x) < st.depth x ∧ st.root (st.parent x) = st.root x
  owner_act : ∀ v, st.act (st.owner v) = true
  owner_odd : ∀ a, st.act a = true → (Finset.univ.filter fun v => st.owner v = a).card % 2 = 1
  owner_notS_sing : ∀ a, st.inS a = false → ∀ v, st.owner v = a → v = a
  owner_edge : ∀ u v, adj u v = true → st.owner u ≠ st.owner v →
    st.cadj (st.owner u) (st.owner v) = true
  exp_eq : (Finset.univ.filter fun x => st.act x = true ∧ st.cmate x = x).card = exposedCard mate0
  lift_ok : ∀ cm : Fin m → Fin m, ValidMatching st.cadj cm →
    (∀ x, st.act x = false → cm x = x) →
    matchedCard cm = matchedCard st.cmate + 2 →
    ValidMatching adj (liftBlossomStack st.blossoms cm) ∧
    matchedCard (liftBlossomStack st.blossoms cm) = matchedCard mate0 + 2

/-! ## 2. Properties of `pathToRoot` -/

private theorem getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length) :
    l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

theorem pathToRoot_props {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) :
    ∀ (fuel : ℕ) (x : Fin m),
      (st.inS x = true ∨ st.inT x = true) →
      st.depth x ≤ fuel →
      let p := pathToRoot st.parent fuel x
      p ≠ [] ∧
      p.head? = some x ∧
      p.getLast? = some (st.root x) ∧
      (st.inS x = true → p.length % 2 = 1) ∧
      (st.inT x = true → p.length % 2 = 0) ∧
      p.Nodup ∧
      (∀ y ∈ p, (st.inS y = true ∨ st.inT y = true) ∧ st.root y = st.root x ∧ st.depth y ≤ st.depth x) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length),
        p[i + 1] = st.parent p[i] ∧
        st.depth p[i + 1] < st.depth p[i] ∧
        st.cadj p[i] p[i + 1] = true ∧
        (st.inS p[i] = true → st.inT p[i + 1] = true ∧ p[i + 1] = st.cmate p[i]) ∧
        (st.inT p[i] = true → st.inS p[i + 1] = true)) ∧
      (st.inS (st.root x) = true ∧ st.cmate (st.root x) = st.root x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hST hdep
    have hd0 : st.depth x = 0 := by omega
    have hS : st.inS x = true := by
      rcases hST with hS | hT
      · exact hS
      · have := (hinv.T_forest x hT).1; omega
    have hexp : st.cmate x = x := by
      by_contra hne; have := (hinv.S_forest x hS hne).2.1; omega
    have hrt := hinv.root_spec x hS hexp
    refine ⟨by simp [pathToRoot], rfl, by simp [pathToRoot, hrt.2.2],
      fun _ => by simp [pathToRoot], fun hT => absurd ⟨hS, hT⟩ (hinv.ST_disj x),
      by simp [pathToRoot], ?_, ?_, ?_⟩
    · intro y hy; simp [pathToRoot] at hy; subst hy; exact ⟨Or.inl hS, rfl, le_rfl⟩
    · intro i hi; simp [pathToRoot] at hi
    · rw [hrt.2.2]; exact ⟨hS, hexp⟩
  | succ fuel ih =>
    intro x hST hdep
    by_cases hfix : st.parent x = x
    · have hS : st.inS x = true := by
        rcases hST with hS | hT
        · exact hS
        · have htf := hinv.T_forest x hT; rw [hfix] at htf; omega
      have hexp : st.cmate x = x := by
        by_contra hne; have hsf := hinv.S_forest x hS hne; rw [hfix] at hsf; omega
      have hrt := hinv.root_spec x hS hexp
      simp only [pathToRoot, if_pos hfix]
      refine ⟨List.cons_ne_nil _ _, rfl, by simp [hrt.2.2], fun _ => rfl,
        fun hT => absurd ⟨hS, hT⟩ (hinv.ST_disj x), List.nodup_singleton x, ?_, ?_, ?_⟩
      · intro y hy; simp at hy; subst hy; exact ⟨Or.inl hS, rfl, le_rfl⟩
      · intro i hi; simp at hi
      · rw [hrt.2.2]; exact ⟨hS, hexp⟩
    · have hpar : (st.inS (st.parent x) = true ∨ st.inT (st.parent x) = true) ∧
          st.depth (st.parent x) < st.depth x ∧
          st.root (st.parent x) = st.root x ∧
          st.cadj x (st.parent x) = true ∧
          (st.inS x = true → st.inT (st.parent x) = true ∧ st.parent x = st.cmate x) ∧
          (st.inT x = true → st.inS (st.parent x) = true) := by
        rcases hST with hS | hT
        · have hne : st.cmate x ≠ x := fun hexp => hfix (hinv.root_spec x hS hexp).2.1
          have hsf := hinv.S_forest x hS hne
          have hT' := hinv.S_matched_T x hS hne
          refine ⟨Or.inr (by rw [hsf.2.2.1]; exact hT'), hsf.2.2.2.1, hsf.2.2.2.2,
            by rw [hsf.2.2.1]; exact hinv.cmate_valid.edge x hne,
            fun _ => ⟨by rw [hsf.2.2.1]; exact hT', hsf.2.2.1⟩,
            fun hT => absurd ⟨hS, hT⟩ (hinv.ST_disj x)⟩
        · have htf := hinv.T_forest x hT
          refine ⟨Or.inl htf.2.1, htf.2.2.1, htf.2.2.2.1,
            by rw [hinv.cadj_si.1]; exact htf.2.2.2.2,
            fun hS => absurd ⟨hS, hT⟩ (hinv.ST_disj x),
            fun _ => htf.2.1⟩
      obtain ⟨hne_nil, hhead, hlast, hparS, hparT, hnd, hall, hadj, hroot_ok⟩ :=
        ih (st.parent x) hpar.1 (by omega)
      simp only [pathToRoot, if_neg hfix]
      have hx_not : x ∉ pathToRoot st.parent fuel (st.parent x) := by
        intro hmem; have := (hall x hmem).2.2; omega
      refine ⟨List.cons_ne_nil _ _, rfl,
        by rw [List.getLast?_cons_of_ne_nil hne_nil, hlast, hpar.2.2.1],
        fun hS => by
          have h1 := hparT (hpar.2.2.2.2.1 hS).1
          simp only [List.length_cons]; omega,
        fun hT => by
          have h1 := hparS (hpar.2.2.2.2.2 hT)
          simp only [List.length_cons]; omega,
        List.nodup_cons.mpr ⟨hx_not, hnd⟩, ?_, ?_, by rw [← hpar.2.2.1]; exact hroot_ok⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact ⟨hST, rfl, le_rfl⟩
        · obtain ⟨h1, h2, h3⟩ := hall y hy'
          exact ⟨h1, h2.trans hpar.2.2.1, by omega⟩
      · intro i hi
        cases i with
        | zero =>
          have h0 : (pathToRoot st.parent fuel (st.parent x))[0]'(by simp at hi; omega) = st.parent x := by
            obtain ⟨a, tl, hp⟩ := List.exists_cons_of_ne_nil hne_nil
            rw [getElem_of_eq hp 0]
            rw [hp] at hhead; simp at hhead; exact hhead
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, h0]
          exact ⟨trivial, hpar.2.1, hpar.2.2.2.1, hpar.2.2.2.2.1, hpar.2.2.2.2.2⟩
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hadj j (by simp at hi; omega)

/-! ## 3. Properties of `applyPairs` and `augmentAlongPaths` -/

/-- All vertices appearing in a list of pairs. -/
def pairVerts {α : Type*} (ps : List (α × α)) : List α :=
  ps.flatMap fun p => [p.1, p.2]

theorem applyPairs_spec {m : ℕ} {adj : Fin m → Fin m → Bool} {mate : Fin m → Fin m}
    (hm : ValidMatching adj mate) (ps : List (Fin m × Fin m))
    (hnd : (pairVerts ps).Nodup)
    (hedge : ∀ p ∈ ps, adj p.1 p.2 = true ∧ p.1 ≠ p.2)
    (hclosed : ∀ x, x ∈ pairVerts ps → mate x = x ∨ mate x ∈ pairVerts ps)
    (hadj_symm : ∀ x y, adj x y = adj y x) :
    let m' := applyPairs ps mate
    ValidMatching adj m' ∧
    (∀ x ∈ pairVerts ps, m' x ≠ x) ∧
    (∀ x, x ∉ pairVerts ps → m' x = mate x) := by
  intro m'
  have hfind_some : ∀ (p : Fin m × Fin m), p ∈ ps →
      ps.find? (fun q => q.1 == p.1 || q.2 == p.1) = some p ∧
      ps.find? (fun q => q.1 == p.2 || q.2 == p.2) = some p := by
    intro p hp
    have huniq_gen : ∀ (l : List (Fin m × Fin m)), (pairVerts l).Nodup →
        ∀ a ∈ l, ∀ b ∈ l, (a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2) → a = b := by
      intro l
      induction l with
      | nil => intro _ _ ha; simp at ha
      | cons hd tl ih =>
        intro hndl a ha b hb hsh
        simp only [pairVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hndl
        rcases hndl with ⟨h1not, h2not, htl_nd⟩
        have hmem_tl : ∀ q ∈ tl, q.1 ∈ pairVerts tl ∧ q.2 ∈ pairVerts tl := by
          intro q hq; simp only [pairVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨⟨q, hq, Or.inl rfl⟩, ⟨q, hq, Or.inr rfl⟩⟩
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | hatl <;> rcases hb with rfl | hbtl
        · rfl
        · exfalso; rcases hsh with h | h | h | h
          · exact h1not (List.mem_cons_of_mem _ (h ▸ (hmem_tl b hbtl).1))
          · exact h1not (List.mem_cons_of_mem _ (h ▸ (hmem_tl b hbtl).2))
          · exact h2not (h ▸ (hmem_tl b hbtl).1)
          · exact h2not (h ▸ (hmem_tl b hbtl).2)
        · exfalso; rcases hsh with h | h | h | h
          · exact h1not (List.mem_cons_of_mem _ (h.symm ▸ (hmem_tl a hatl).1))
          · exact h2not (h.symm ▸ (hmem_tl a hatl).1)
          · exact h1not (List.mem_cons_of_mem _ (h.symm ▸ (hmem_tl a hatl).2))
          · exact h2not (h.symm ▸ (hmem_tl a hatl).2)
        · exact ih htl_nd a hatl b hbtl hsh
    have huniq : ∀ q ∈ ps, (q.1 = p.1 ∨ q.2 = p.1) → q = p := fun q hq h =>
      huniq_gen ps hnd q hq p hp (by tauto)
    have huniq2 : ∀ q ∈ ps, (q.1 = p.2 ∨ q.2 = p.2) → q = p := fun q hq h =>
      huniq_gen ps hnd q hq p hp (by tauto)
    constructor
    · cases hf : ps.find? (fun q => q.1 == p.1 || q.2 == p.1) with
      | none =>
        have := List.find?_eq_none.mp hf p hp
        simp at this
      | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have hsat := List.find?_some hf
        simp only [Bool.or_eq_true, beq_iff_eq] at hsat
        rw [huniq q hq hsat]
    · cases hf : ps.find? (fun q => q.1 == p.2 || q.2 == p.2) with
      | none =>
        have := List.find?_eq_none.mp hf p hp
        simp at this
      | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have hsat := List.find?_some hf
        simp only [Bool.or_eq_true, beq_iff_eq] at hsat
        rw [huniq2 q hq hsat]
  have hout : ∀ x, x ∉ pairVerts ps → m' x = mate x := by
    intro x hx
    unfold m' applyPairs
    cases hf : ps.find? (fun p => p.1 == x || p.2 == x) with
    | none => rfl
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hsat
      exfalso; apply hx
      simp only [pairVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨p, hp, hsat.imp Eq.symm Eq.symm⟩
  have hmem_pair : ∀ x ∈ pairVerts ps, ∃ p ∈ ps, (p.1 = x ∧ m' x = p.2) ∨ (p.2 = x ∧ m' x = p.1) := by
    intro x hx
    simp only [pairVerts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨p, hp, rfl | rfl⟩
    · refine ⟨p, hp, Or.inl ⟨rfl, ?_⟩⟩
      unfold m' applyPairs; rw [(hfind_some p hp).1]; simp
    · refine ⟨p, hp, Or.inr ⟨rfl, ?_⟩⟩
      unfold m' applyPairs; rw [(hfind_some p hp).2]; simp [(hedge p hp).2]
  refine ⟨⟨?_, ?_⟩, ?_, hout⟩
  · intro x
    by_cases hx : x ∈ pairVerts ps
    · rcases hmem_pair x hx with ⟨p, hp, ⟨rfl, hm1⟩ | ⟨rfl, hm2⟩⟩
      · rw [hm1]; unfold m' applyPairs; rw [(hfind_some p hp).2]; simp [(hedge p hp).2]
      · rw [hm2]; unfold m' applyPairs; rw [(hfind_some p hp).1]; simp
    · rw [hout x hx]
      have hmx_not : mate x ∉ pairVerts ps := by
        intro hmem
        rcases hclosed (mate x) hmem with hfix | hmem2
        · rw [hm.inv] at hfix; exact hx (hfix ▸ hmem)
        · rw [hm.inv] at hmem2; exact hx hmem2
      rw [hout (mate x) hmx_not, hm.inv]
  · intro x hne
    by_cases hx : x ∈ pairVerts ps
    · rcases hmem_pair x hx with ⟨p, hp, ⟨rfl, hm1⟩ | ⟨rfl, hm2⟩⟩
      · rw [hm1]; exact (hedge p hp).1
      · rw [hm2, hadj_symm]; exact (hedge p hp).1
    · rw [hout x hx] at hne ⊢; exact hm.edge x hne
  · intro x hx
    rcases hmem_pair x hx with ⟨p, hp, ⟨rfl, hm1⟩ | ⟨rfl, hm2⟩⟩
    · rw [hm1]; exact (hedge p hp).2.symm
    · rw [hm2]; exact (hedge p hp).2

private theorem pairVerts_oddPairs {α : Type*} (l : List α) (hodd : l.length % 2 = 1) :
    pairVerts (oddPairs l) = l.tail := by
  match l with
  | [] => simp at hodd
  | [_] => simp [oddPairs, pairVerts]
  | [_, _] => simp at hodd
  | _ :: b :: c :: rest =>
    have h1 : (c :: rest).length % 2 = 1 := by simp at hodd ⊢; omega
    have ih := pairVerts_oddPairs (c :: rest) h1
    simp only [oddPairs, pairVerts, List.flatMap_cons, List.cons_append, List.nil_append, List.tail_cons]
    exact congrArg (b :: c :: ·) (by simpa [pairVerts] using ih)

private theorem oddPairs_edges {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st)
    (l : List (Fin m)) (hl_odd : l.length % 2 = 1) (hl_nd : l.Nodup)
    (hS0 : ∀ h0 : 0 < l.length, st.inS l[0] = true)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < l.length),
      st.cadj l[i] l[i + 1] = true ∧
      (st.inS l[i] = true → st.inT l[i + 1] = true) ∧
      (st.inT l[i] = true → st.inS l[i + 1] = true)) :
    ∀ p ∈ oddPairs l, st.cadj p.1 p.2 = true ∧ p.1 ≠ p.2 := by
  match l with
  | [] => simp at hl_odd
  | [_] => simp [oddPairs]
  | [_, _] => simp at hl_odd
  | a :: b :: c :: rest =>
    intro p hp
    simp only [oddPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have h1 := (hstep 1 (by simp)).1
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      have hne : b ≠ c := by
        have hnd2 := (List.nodup_cons.mp hl_nd).2
        intro heq; subst heq; exact (List.nodup_cons.mp hnd2).1 (List.mem_cons_self)
      exact ⟨h1, hne⟩
    · apply oddPairs_edges hinv (c :: rest) (by simp at hl_odd ⊢; omega)
        ((List.nodup_cons.mp (List.nodup_cons.mp hl_nd).2).2)
      · intro _
        have haS : st.inS a = true := hS0 (by simp)
        have hbT : st.inT b = true := (hstep 0 (by simp)).2.1 haS
        exact (hstep 1 (by simp)).2.2 hbT
      · intro i hi
        exact hstep (i + 2) (by simp at hi ⊢; omega)
      · exact hp'

theorem augmentAlongPaths_spec {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) (hD : D ≤ 6 * m)
    (u v : Fin m) (huS : st.inS u = true) (hvS : st.inS v = true)
    (huv : st.cadj u v = true) (hdiff : st.root u ≠ st.root v) :
    let cm := augmentAlongPaths st.cmate st.parent u v
    ValidMatching st.cadj cm ∧
    (∀ x, st.act x = false → cm x = x) ∧
    matchedCard cm = matchedCard st.cmate + 2 := by
  intro cm
  set pu := pathToRoot st.parent (6 * m) u
  set pv := pathToRoot st.parent (6 * m) v
  have hpu := pathToRoot_props hinv (6 * m) u (Or.inl huS) ((hinv.depth_le u).trans hD)
  have hpv := pathToRoot_props hinv (6 * m) v (Or.inl hvS) ((hinv.depth_le v).trans hD)
  dsimp only at hpu hpv
  rcases hpu with ⟨hpu_ne, hpu_head, hpu_last, hpu_odd, _, hpu_nd, hpu_all, hpu_step, hru_ok⟩
  rcases hpv with ⟨hpv_ne, hpv_head, hpv_last, hpv_odd, _, hpv_nd, hpv_all, hpv_step, hrv_ok⟩
  have hpu_odd' := hpu_odd huS
  have hpv_odd' := hpv_odd hvS
  have hpu_cons : pu = u :: pu.tail := by
    obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hpu_ne
    have h' : pu = a :: tl := h
    have hh : pu.head? = some u := hpu_head
    rw [h'] at hh ⊢; simp at hh; subst hh; rfl
  have hpv_cons : pv = v :: pv.tail := by
    obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hpv_ne
    have h' : pv = a :: tl := h
    have hh : pv.head? = some v := hpv_head
    rw [h'] at hh ⊢; simp at hh; subst hh; rfl
  have hdisj_uv : ∀ x, x ∈ pu → x ∉ pv := by
    intro x hxu hxv
    exact hdiff ((hpu_all x hxu).2.1.symm.trans (hpv_all x hxv).2.1)
  let ps := (u, v) :: oddPairs pu ++ oddPairs pv
  have hpv_eq : pairVerts ps = u :: v :: (pu.tail ++ pv.tail) := by
    simp only [ps, pairVerts, List.cons_append, List.flatMap_cons, List.flatMap_append, List.nil_append]
    have h1 := pairVerts_oddPairs pu hpu_odd'
    have h2 := pairVerts_oddPairs pv hpv_odd'
    simp only [pairVerts] at h1 h2
    rw [h1, h2]
  have hmem_ps : ∀ x, x ∈ pairVerts ps ↔ x ∈ pu ∨ x ∈ pv := by
    intro x; rw [hpv_eq, hpu_cons, hpv_cons]
    simp only [List.mem_cons, List.mem_append]; tauto
  have hnd_ps : (pairVerts ps).Nodup := by
    rw [hpv_eq]
    have hnd_pu' : (u :: pu.tail).Nodup := by rwa [← hpu_cons]
    have hnd_pv' : (v :: pv.tail).Nodup := by rwa [← hpv_cons]
    have hnd_pu_tl : pu.tail.Nodup := (List.nodup_cons.mp hnd_pu').2
    have hnd_pv_tl : pv.tail.Nodup := (List.nodup_cons.mp hnd_pv').2
    have hu_not_tl : u ∉ pu.tail := (List.nodup_cons.mp hnd_pu').1
    have hv_not_tl : v ∉ pv.tail := (List.nodup_cons.mp hnd_pv').1
    have hu_mem : u ∈ pu := by rw [hpu_cons]; exact List.mem_cons_self
    have hv_mem : v ∈ pv := by rw [hpv_cons]; exact List.mem_cons_self
    have huv_ne : u ≠ v := fun h => hdisj_uv u hu_mem (h ▸ hv_mem)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_pu_tl, hnd_pv_tl, ?_⟩⟩⟩
    · simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨huv_ne, hu_not_tl, fun hv => hdisj_uv u hu_mem (by rw [hpv_cons]; exact List.mem_cons_of_mem _ hv)⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun hu => hdisj_uv v (by rw [hpu_cons]; exact List.mem_cons_of_mem _ hu) hv_mem, hv_not_tl⟩
    · intro a ha b hb heq; subst heq
      exact hdisj_uv a (by rw [hpu_cons]; exact List.mem_cons_of_mem _ ha)
        (by rw [hpv_cons]; exact List.mem_cons_of_mem _ hb)
  have hedge_ps : ∀ p ∈ ps, st.cadj p.1 p.2 = true ∧ p.1 ≠ p.2 := by
    intro p hp
    simp only [ps, List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with hp0 | h1 | h2
    · rw [hp0]; exact ⟨huv, fun heq => by dsimp only at heq; rw [heq, hinv.cadj_si.2] at huv; cases huv⟩
    · exact oddPairs_edges hinv pu hpu_odd' hpu_nd (fun h0 => by rw [getElem_of_eq hpu_cons 0 h0]; exact huS)
        (fun i hi => let h := hpu_step i hi; ⟨h.2.2.1, fun hS => (h.2.2.2.1 hS).1, h.2.2.2.2⟩) p h1
    · exact oddPairs_edges hinv pv hpv_odd' hpv_nd (fun h0 => by rw [getElem_of_eq hpv_cons 0 h0]; exact hvS)
        (fun i hi => let h := hpv_step i hi; ⟨h.2.2.1, fun hS => (h.2.2.2.1 hS).1, h.2.2.2.2⟩) p h2
  have hclosed_path : ∀ (w : Fin m) (pw : List (Fin m)),
      (∀ h0 : 0 < pw.length, st.inS pw[0] = true) →
      (∀ (i : ℕ) (hi : i + 1 < pw.length),
        st.depth pw[i + 1] < st.depth pw[i] ∧
        (st.inS pw[i] = true → st.inT pw[i + 1] = true ∧ pw[i + 1] = st.cmate pw[i]) ∧
        (st.inT pw[i] = true → st.inS pw[i + 1] = true)) →
      (∀ y ∈ pw, st.inS y = true ∨ st.inT y = true) →
      pw.getLast? = some w → st.cmate w = w →
      (∀ x ∈ pw, st.cmate x = x ∨ st.cmate x ∈ pw) ∧
      (∀ x ∈ pw, st.cmate x = x ↔ x = w) := by
    intro w pw hS0 hst hall hlast hfix
    have hlast_idx : ∀ (i : ℕ) (hi : i < pw.length), i = pw.length - 1 → pw[i] = w := by
      intro i hi heq
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      injection hlast with hgl'; simpa [heq] using hgl'
    have huniq_exp : ∀ x ∈ pw, st.cmate x = x ↔ x = w := by
      intro x hx
      constructor
      · intro hxf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hlt : i + 1 < pw.length
        · exfalso
          have hdep_gt := (hst i hlt).1
          rcases hall pw[i] (List.getElem_mem _) with hS | hT
          · have hd0 := (hinv.root_spec pw[i] hS hxf).1; omega
          · exact (hinv.T_matched_S pw[i] hT).1 hxf
        · exact hlast_idx i hi (by omega)
      · intro heq; subst heq; exact hfix
    refine ⟨?_, huniq_exp⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hne : st.cmate pw[i] = pw[i]
    · exact Or.inl hne
    · right
      rcases hall pw[i] (List.getElem_mem _) with hS | hT
      · have hlt : i + 1 < pw.length := by
          by_contra hge
          exact hne ((hlast_idx i hi (by omega)) ▸ hfix)
        have hm_eq := (hst i hlt).2.1 hS
        rw [← hm_eq.2]; exact List.getElem_mem _
      · have hi_pos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0
          exact hinv.ST_disj pw[0] ⟨hS0 hi, hT⟩
        have hprevS : st.inS pw[i - 1] = true := by
          rcases hall pw[i - 1] (List.getElem_mem (by omega)) with hS' | hT'
          · exact hS'
          · have h1 := (hst (i - 1) (by omega)).2.2 hT'
            have hidx : i - 1 + 1 = i := by omega
            simp only [hidx] at h1
            exact absurd ⟨h1, hT⟩ (hinv.ST_disj pw[i])
        have hm_eq := (hst (i - 1) (by omega)).2.1 hprevS
        have hidx : i - 1 + 1 = i := by omega
        have h2 : pw[i] = st.cmate pw[i - 1] := by simpa [hidx] using hm_eq.2
        rw [h2, hinv.cmate_valid.inv]
        exact List.getElem_mem _
  have hcl_u := hclosed_path (st.root u) pu (fun h0 => by rw [getElem_of_eq hpu_cons 0 h0]; exact huS)
    (fun i hi => let h := hpu_step i hi; ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (fun y hy => (hpu_all y hy).1) hpu_last hru_ok.2
  have hcl_v := hclosed_path (st.root v) pv (fun h0 => by rw [getElem_of_eq hpv_cons 0 h0]; exact hvS)
    (fun i hi => let h := hpv_step i hi; ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (fun y hy => (hpv_all y hy).1) hpv_last hrv_ok.2
  have hclosed_ps : ∀ x, x ∈ pairVerts ps → st.cmate x = x ∨ st.cmate x ∈ pairVerts ps := by
    intro x hx
    rw [hmem_ps] at hx ⊢
    rcases hx with hxu | hxv
    · exact (hcl_u.1 x hxu).imp id Or.inl
    · exact (hcl_v.1 x hxv).imp id Or.inr
  obtain ⟨hcm_valid, hcm_in, hcm_out⟩ :=
    applyPairs_spec hinv.cmate_valid ps hnd_ps hedge_ps hclosed_ps hinv.cadj_si.1
  have hcm_inact : ∀ x, st.act x = false → cm x = x := by
    intro x hfx
    have hnot : x ∉ pairVerts ps := by
      intro hmem
      rw [hmem_ps] at hmem
      have hact : st.act x = true := by
        rcases hmem with hu' | hv'
        · rcases (hpu_all x hu').1 with hS | hT
          · exact hinv.S_act x hS
          · exact hinv.T_act x hT
        · rcases (hpv_all x hv').1 with hS | hT
          · exact hinv.S_act x hS
          · exact hinv.T_act x hT
      rw [hfx] at hact; cases hact
    change applyPairs ps st.cmate x = x; rw [hcm_out x hnot, hinv.cmate_inact x hfx]
  have hcard : matchedCard cm = matchedCard st.cmate + 2 := by
    let pset : Finset (Fin m) := (pairVerts ps).toFinset
    have hru_mem : st.root u ∈ pu := List.mem_of_getLast? hpu_last
    have hrv_mem : st.root v ∈ pv := List.mem_of_getLast? hpv_last
    have hru_p : st.root u ∈ pset := List.mem_toFinset.mpr ((hmem_ps _).mpr (Or.inl hru_mem))
    have hrv_p : st.root v ∈ pset := List.mem_toFinset.mpr ((hmem_ps _).mpr (Or.inr hrv_mem))
    have hsplit : ∀ f : Fin m → Fin m,
        matchedCard f =
          ((Finset.univ.filter fun x => f x ≠ x) ∩ pset).card +
          ((Finset.univ.filter fun x => f x ≠ x) \ pset).card := fun f =>
      (Finset.card_inter_add_card_sdiff _ _).symm
    rw [hsplit cm, hsplit st.cmate]
    have hout_eq : (Finset.univ.filter fun x => cm x ≠ x) \ pset =
        (Finset.univ.filter fun x => st.cmate x ≠ x) \ pset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, pset, List.mem_toFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by change applyPairs ps st.cmate x ≠ x at h1; rwa [hcm_out x h2] at h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨by change applyPairs ps st.cmate x ≠ x; rwa [hcm_out x h2], h2⟩⟩
    rw [hout_eq]
    have hcm_all : (Finset.univ.filter fun x => cm x ≠ x) ∩ pset = pset := by
      ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, pset, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hcm_in x h, h⟩⟩
    have hst_in : (Finset.univ.filter fun x => st.cmate x ≠ x) ∩ pset =
        (pset.erase (st.root u)).erase (st.root v) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, pset, List.mem_toFinset]
      constructor
      · rintro ⟨hne, hmem⟩
        exact ⟨fun heq => hne (heq ▸ hrv_ok.2), fun heq => hne (heq ▸ hru_ok.2), hmem⟩
      · rintro ⟨hnev, hneu, hmem⟩
        refine ⟨?_, hmem⟩
        rw [hmem_ps] at hmem
        rcases hmem with hxu | hxv
        · exact fun hf => hneu ((hcl_u.2 x hxu).mp hf)
        · exact fun hf => hnev ((hcl_v.2 x hxv).mp hf)
    rw [hcm_all, hst_in]
    have hrv_er : st.root v ∈ pset.erase (st.root u) := Finset.mem_erase.mpr ⟨hdiff.symm, hrv_p⟩
    have h1 := Finset.card_erase_add_one hrv_er
    have h2 := Finset.card_erase_add_one hru_p
    omega
  exact ⟨hcm_valid, hcm_inact, hcard⟩

/-! ## 4. Blossom Cycle Extraction (`findBlossomCycle_spec`) -/

private theorem takeWhile_split {α : Type*} [DecidableEq α] (l : List α) (b : α) (hb : b ∈ l) :
    ∃ rest, l = l.takeWhile (fun x => x != b) ++ b :: rest ∧
      b ∉ l.takeWhile (fun x => x != b) := by
  induction l with
  | nil => simp at hb
  | cons a tl ih =>
    by_cases hab : a = b
    · subst hab
      refine ⟨tl, ?_, by simp⟩
      simp [List.takeWhile]
    · have hne : (a != b) = true := bne_iff_ne.mpr hab
      have hbtl : b ∈ tl := by simp [Ne.symm hab] at hb; exact hb
      obtain ⟨rest, htl, hnot⟩ := ih hbtl
      refine ⟨rest, ?_, ?_⟩
      · simp only [List.takeWhile, hne, List.cons_append]; exact congrArg (a :: ·) htl
      · simp only [List.takeWhile, hne, List.mem_cons, not_or]; exact ⟨Ne.symm hab, hnot⟩

private theorem alt_parity_at {m : ℕ} (inS inT : Fin m → Bool)
    (hdisj : ∀ x, ¬(inS x = true ∧ inT x = true))
    (l : List (Fin m)) (hS0 : ∀ h : 0 < l.length, inS l[0] = true)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < l.length),
      (inS l[i] = true → inT l[i + 1] = true) ∧
      (inT l[i] = true → inS l[i + 1] = true)) :
    ∀ (i : ℕ) (hi : i < l.length),
      (i % 2 = 0 → inS l[i] = true) ∧ (i % 2 = 1 → inT l[i] = true) := by
  intro i
  induction i with
  | zero =>
    intro hi; exact ⟨fun _ => hS0 hi, fun h => by omega⟩
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hst := hstep i hi
    constructor
    · intro hev; exact hst.2 (hprev.2 (by omega))
    · intro hodd; exact hst.1 (hprev.1 (by omega))

theorem findBlossomCycle_spec {m D : ℕ} {adj : Fin m → Fin m → Bool} {mate0 : Fin m → Fin m}
    {st : BlossomState m} (hinv : BlossomInv adj mate0 D st) (hD : D ≤ 6 * m)
    (u v : Fin m) (huS : st.inS u = true) (hvS : st.inS v = true)
    (huv : st.cadj u v = true) (hsame : st.root u = st.root v) :
    let bc := findBlossomCycle st.parent u v
    let b := bc.1
    let cyc := bc.2
    st.inS b = true ∧
    (∃ B : OddCycle st.act st.cadj, B.cyc = cyc ∧ b = B.cyc[0]'(by have := B.len_ge; omega)) ∧
    (∀ x ∈ cyc, (st.inS x = true ∨ st.inT x = true) ∧ st.depth b ≤ st.depth x ∧ st.root x = st.root b) ∧
    (∀ x ∈ cyc, x ≠ b → st.cmate x ∈ cyc) ∧
    (st.cmate b ∉ cyc ∨ st.cmate b = b) := by
  set pu := pathToRoot st.parent (6 * m) u
  set pv := pathToRoot st.parent (6 * m) v
  have hpu := pathToRoot_props hinv (6 * m) u (Or.inl huS) ((hinv.depth_le u).trans hD)
  have hpv := pathToRoot_props hinv (6 * m) v (Or.inl hvS) ((hinv.depth_le v).trans hD)
  dsimp only at hpu hpv
  rcases hpu with ⟨hpu_ne, hpu_head, hpu_last, _, _, hpu_nd, hpu_all, hpu_step, _⟩
  rcases hpv with ⟨hpv_ne, hpv_head, hpv_last, _, _, hpv_nd, hpv_all, hpv_step, _⟩
  have hpu_cons : pu = u :: pu.tail := by
    obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hpu_ne
    have h' : pu = a :: tl := h
    have hh : pu.head? = some u := hpu_head
    rw [h'] at hh ⊢; simp at hh; subst hh; rfl
  have hpv_cons : pv = v :: pv.tail := by
    obtain ⟨a, tl, h⟩ := List.exists_cons_of_ne_nil hpv_ne
    have h' : pv = a :: tl := h
    have hh : pv.head? = some v := hpv_head
    rw [h'] at hh ⊢; simp at hh; subst hh; rfl
  have hru_pu : st.root u ∈ pu := List.mem_of_getLast? hpu_last
  have hru_pv : st.root u ∈ pv := by rw [hsame]; exact List.mem_of_getLast? hpv_last
  -- `pu.find? (· ∈ pv)` returns `some b`
  have hfind_some : ∃ b, pu.find? (fun x => x ∈ pv) = some b := by
    cases hf : pu.find? (fun x => x ∈ pv) with
    | some b => exact ⟨b, rfl⟩
    | none =>
      have := List.find?_eq_none.mp hf (st.root u) hru_pu
      simp [hru_pv] at this
  rcases hfind_some with ⟨b, hb_find⟩
  have hb_pu : b ∈ pu := List.mem_of_find?_eq_some hb_find
  have hb_pv : b ∈ pv := by simpa using List.find?_some hb_find
  have hbc_eq : findBlossomCycle st.parent u v = (b, b :: (pu.takeWhile (fun x => x != b)).reverse ++ pv.takeWhile (fun x => x != b)) := by
    simp [findBlossomCycle, pu, pv, hb_find]
  set segU := pu.takeWhile (fun x => x != b)
  set segV := pv.takeWhile (fun x => x != b)
  obtain ⟨restU, hpu_split, hb_not_segU⟩ := takeWhile_split pu b hb_pu
  obtain ⟨restV, hpv_split, hb_not_segV⟩ := takeWhile_split pv b hb_pv
  -- Minimality of `b` makes `segU` disjoint from `pv`.
  have hsegU_disj_pv : ∀ x ∈ segU, x ∉ pv := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hpu_len : pu.length = segU.length + 1 + restU.length := by
      have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; dsimp only [pu] at this ⊢; omega
    have hget_i : pu[i]'(by omega) = segU[i] := by
      rw [getElem_of_eq hpu_split i (by omega), List.getElem_append_left hi]
    have hget_b : pu[segU.length]'(by omega) = b := by
      rw [getElem_of_eq hpu_split segU.length (by omega), List.getElem_append_right le_rfl]; simp
    have hfb := List.find?_eq_some_iff_getElem.mp hb_find
    obtain ⟨hb_sat, idxB, hidxB_lt, hidxB_eq, hfirst⟩ := hfb
    change idxB < pu.length at hidxB_lt
    have hnd_pu : pu.Nodup := hpu_nd
    have hidx_eq : idxB = segU.length := by
      have := (List.nodup_iff_injective_getElem.mp hnd_pu)
        (a₁ := ⟨idxB, hidxB_lt⟩) (a₂ := ⟨segU.length, by omega⟩) (hidxB_eq.trans hget_b.symm)
      simpa using this
    have hni := hfirst i (by omega)
    rw [hget_i] at hni
    simpa using hni
  have hsegU_sub : ∀ x ∈ segU, x ∈ pu := fun x hx => by rw [hpu_split]; exact List.mem_append_left _ hx
  have hsegV_sub : ∀ x ∈ segV, x ∈ pv := fun x hx => by rw [hpv_split]; exact List.mem_append_left _ hx
  -- Parity of vertices along `pu` and `pv`
  have hpu_par := alt_parity_at st.inS st.inT hinv.ST_disj pu
    (fun h0 => by rw [getElem_of_eq hpu_cons 0 h0]; exact huS)
    (fun i hi => let h := hpu_step i hi; ⟨fun hS => (h.2.2.2.1 hS).1, h.2.2.2.2⟩)
  have hpv_par := alt_parity_at st.inS st.inT hinv.ST_disj pv
    (fun h0 => by rw [getElem_of_eq hpv_cons 0 h0]; exact hvS)
    (fun i hi => let h := hpv_step i hi; ⟨fun hS => (h.2.2.2.1 hS).1, h.2.2.2.2⟩)
  have hpu_get_b : pu[segU.length]'(by have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; dsimp only [pu] at this ⊢; omega) = b := by
    rw [getElem_of_eq hpu_split segU.length, List.getElem_append_right le_rfl]; simp
  have hpv_get_b : pv[segV.length]'(by have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; dsimp only [pv] at this ⊢; omega) = b := by
    rw [getElem_of_eq hpv_split segV.length, List.getElem_append_right le_rfl]; simp
  -- The first common vertex `b` lies in `S`: if `b` lay in `T`, its mate
  -- would occur earlier on both paths.
  have hbS : st.inS b = true := by
    rcases (hpu_all b hb_pu).1 with hS | hT
    · exact hS
    · exfalso
      have hsegU_pos : 0 < segU.length := by
        by_contra h0
        have heq0 : segU.length = 0 := by omega
        have hbu : b = u := by
          have := hpu_get_b; simp only [heq0] at this
          rw [getElem_of_eq hpu_cons 0] at this; exact this.symm
        exact hinv.ST_disj u ⟨huS, hbu ▸ hT⟩
      have hsegV_pos : 0 < segV.length := by
        by_contra h0
        have heq0 : segV.length = 0 := by omega
        have hbv : b = v := by
          have := hpv_get_b; simp only [heq0] at this
          rw [getElem_of_eq hpv_cons 0] at this; exact this.symm
        exact hinv.ST_disj v ⟨hvS, hbv ▸ hT⟩
      have hpu_len' : segU.length < pu.length := by
        have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; omega
      have hpv_len' : segV.length < pv.length := by
        have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; omega
      have hidxU : segU.length - 1 + 1 = segU.length := by omega
      have hidxV : segV.length - 1 + 1 = segV.length := by omega
      have hpu_prevS : st.inS (pu[segU.length - 1]'(by omega)) = true := by
        rcases (hpu_all _ (List.getElem_mem _)).1 with hS' | hT'
        · exact hS'
        · have h1 := (hpu_step (segU.length - 1) (by dsimp only [pu] at hpu_len'; omega)).2.2.2.2 hT'
          have h1' : st.inS b = true := by
            have hb_eq : pu[segU.length - 1 + 1]'(by omega) = b := by simp only [hidxU]; exact hpu_get_b
            exact hb_eq ▸ h1
          exact absurd ⟨h1', hT⟩ (hinv.ST_disj b)
      have hpv_prevS : st.inS (pv[segV.length - 1]'(by omega)) = true := by
        rcases (hpv_all _ (List.getElem_mem _)).1 with hS' | hT'
        · exact hS'
        · have h1 := (hpv_step (segV.length - 1) (by dsimp only [pv] at hpv_len'; omega)).2.2.2.2 hT'
          have h1' : st.inS b = true := by
            have hb_eq : pv[segV.length - 1 + 1]'(by omega) = b := by simp only [hidxV]; exact hpv_get_b
            exact hb_eq ▸ h1
          exact absurd ⟨h1', hT⟩ (hinv.ST_disj b)
      have hmu := (hpu_step (segU.length - 1) (by dsimp only [pu] at hpu_len'; omega)).2.2.2.1 hpu_prevS
      have hmv := (hpv_step (segV.length - 1) (by dsimp only [pv] at hpv_len'; omega)).2.2.2.1 hpv_prevS
      have hmu' : b = st.cmate (pu[segU.length - 1]'(by omega)) := by
        have hb_eq : pu[segU.length - 1 + 1]'(by omega) = b := by simp only [hidxU]; exact hpu_get_b
        exact hb_eq.symm.trans hmu.2
      have hmv' : b = st.cmate (pv[segV.length - 1]'(by omega)) := by
        have hb_eq : pv[segV.length - 1 + 1]'(by omega) = b := by simp only [hidxV]; exact hpv_get_b
        exact hb_eq.symm.trans hmv.2
      have heq_prev : pu[segU.length - 1]'(by omega) = pv[segV.length - 1]'(by omega) := by
        have := congrArg st.cmate (hmu'.symm.trans hmv')
        simpa [hinv.cmate_valid.inv] using this
      have hmem_segU : pu[segU.length - 1]'(by omega) ∈ segU := by
        have hltU : segU.length - 1 < (pu.takeWhile (fun x => x != b)).length := by change segU.length - 1 < segU.length; omega
        rw [getElem_of_eq hpu_split (segU.length - 1), List.getElem_append_left hltU]
        exact List.getElem_mem _
      exact hsegU_disj_pv _ hmem_segU (heq_prev ▸ List.getElem_mem _)
  -- Both path segments have even length.
  have hsegU_even : segU.length % 2 = 0 := by
    by_contra hodd
    have hT := (hpu_par segU.length (by have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; omega)).2 (by omega)
    rw [hpu_get_b] at hT
    exact hinv.ST_disj b ⟨hbS, hT⟩
  have hsegV_even : segV.length % 2 = 0 := by
    by_contra hodd
    have hT := (hpv_par segV.length (by have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; omega)).2 (by omega)
    rw [hpv_get_b] at hT
    exact hinv.ST_disj b ⟨hbS, hT⟩
  -- `segU` and `segV` cannot both be empty (else `u = b = v`, contradicting `cadj u v = true`)
  have hlen_ge2 : 2 ≤ segU.length + segV.length := by
    by_contra hlt
    have h0U : segU.length = 0 := by omega
    have h0V : segV.length = 0 := by omega
    have hbu : u = b := by
      have := hpu_get_b; simp only [h0U] at this; rw [getElem_of_eq hpu_cons 0] at this; exact this
    have hbv : v = b := by
      have := hpv_get_b; simp only [h0V] at this; rw [getElem_of_eq hpv_cons 0] at this; exact this
    rw [hbu, hbv, hinv.cadj_si.2] at huv; cases huv
  -- Nodup of `cyc = b :: segU.reverse ++ segV`
  set cyc := b :: segU.reverse ++ segV
  have hsegU_nd : segU.Nodup := (List.nodup_append.mp (by rwa [← hpu_split])).1
  have hsegV_nd : segV.Nodup := (List.nodup_append.mp (by rwa [← hpv_split])).1
  have hcyc_nd : cyc.Nodup := by
    change (b :: (segU.reverse ++ segV)).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨List.nodup_reverse.mpr hsegU_nd, hsegV_nd, ?_⟩⟩
    · simp only [List.mem_append, List.mem_reverse, not_or]; exact ⟨hb_not_segU, hb_not_segV⟩
    · intro a ha c hc heq; subst heq
      rw [List.mem_reverse] at ha
      exact hsegU_disj_pv a ha (hsegV_sub a hc)
  -- Depth monotonicity helper: `depth b ≤ depth x` for all `x ∈ segU ∪ segV ∪ {b}`
  have hdep_le_prefix : ∀ (pw : List (Fin m)) (seg rest : List (Fin m)) (hsp : pw = seg ++ b :: rest),
      (∀ (i : ℕ) (hi : i + 1 < pw.length), st.depth pw[i + 1] < st.depth pw[i]) →
      ∀ (j : ℕ) (hj : j ≤ seg.length), st.depth b ≤ st.depth (pw[j]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)) := by
    intro pw seg rest hsp hdec j hj
    have haux : ∀ (d : ℕ) (hd : d ≤ seg.length),
        st.depth b ≤ st.depth (pw[seg.length - d]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)) := by
      intro d
      induction d with
      | zero =>
        intro _
        have hget : pw[seg.length - 0]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega) = b := by
          simp only [Nat.sub_zero]; rw [getElem_of_eq hsp seg.length, List.getElem_append_right le_rfl]; simp
        rw [hget]
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hdec (seg.length - (d + 1)) (by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)
        have hidx : seg.length - (d + 1) + 1 = seg.length - d := by omega
        simp only [hidx] at h2
        omega
    have := haux (seg.length - j) (by omega)
    have hidx : seg.length - (seg.length - j) = j := by omega
    simpa [hidx] using this
  -- Consecutive cyclic edges of `cyc = b :: segU.reverse ++ segV`
  have hcyc_edges : ∀ (i : Fin cyc.length),
      st.cadj (cyc[i.val]) (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (by simp [cyc]))) = true := by
    intro ⟨i, hi⟩
    have hL : cyc.length = 1 + segU.length + segV.length := by simp [cyc]; omega
    have hget_segU : ∀ (k : ℕ) (hk : k < segU.length), segU[k] = pu[k]'(by have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; dsimp only [pu] at this ⊢; omega) := by
      intro k hk; rw [getElem_of_eq hpu_split k, List.getElem_append_left hk]
    have hget_segV : ∀ (k : ℕ) (hk : k < segV.length), segV[k] = pv[k]'(by have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; dsimp only [pv] at this ⊢; omega) := by
      intro k hk; rw [getElem_of_eq hpv_split k, List.getElem_append_left hk]
    have hcyc_get : ∀ (k : ℕ) (hk : k < cyc.length),
        cyc[k] =
          if hk0 : k = 0 then b
          else if hkU : k ≤ segU.length then segU[segU.length - k]'(by omega)
          else segV[k - 1 - segU.length]'(by omega) := by
      intro k hk
      cases k with
      | zero => simp [cyc]
      | succ k' =>
        simp only [cyc, List.cons_append, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte]
        by_cases hkU : k' < segU.length
        · rw [dif_pos (by omega), List.getElem_append_left (by simp; omega), List.getElem_reverse]
          congr 1; omega
        · rw [dif_neg (by omega), List.getElem_append_right (by simp; omega)]
          congr 1; simp
    have hpu_len' : segU.length < pu.length := by
      have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; omega
    have hpv_len' : segV.length < pv.length := by
      have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; omega
    have hstep_mod : ∀ (j : ℕ) (hj : j < cyc.length), j = (i + 1) % cyc.length →
        st.cadj cyc[i] cyc[j] = true := by
      intro j hj hjeq
      rw [hcyc_get i hi, hcyc_get j hj]
      by_cases hi0 : i = 0
      · subst hi0
        have hj1 : j = 1 := by rw [hjeq, Nat.mod_eq_of_lt (by omega : 1 < cyc.length)]
        subst hj1
        rw [dif_pos rfl, dif_neg (by omega)]
        by_cases hU0 : segU.length = 0
        · rw [dif_neg (by omega)]
          have hbu : b = u := by
            have := hpu_get_b; simp only [hU0] at this; rw [getElem_of_eq hpu_cons 0] at this; exact this.symm
          have hv0 : segV[0]'(by omega) = v := by
            rw [hget_segV 0 (by omega)]; rw [getElem_of_eq hpv_cons 0]; rfl
          have : 1 - 1 - segU.length = 0 := by omega
          simp only [this, hv0, hbu]; exact huv
        · rw [dif_pos (by omega), hget_segU (segU.length - 1) (by omega)]
          have he := (hpu_step (segU.length - 1) (by dsimp only [pu] at hpu_len'; omega)).2.2.1
          have hidx : segU.length - 1 + 1 = segU.length := by omega
          have he' : st.cadj pu[segU.length - 1] pu[segU.length] = true := by simpa [hidx] using he
          rw [hpu_get_b] at he'
          rw [hinv.cadj_si.1]; exact he'
      · rw [dif_neg hi0]
        by_cases hiU : i < segU.length
        · have hji1 : j = i + 1 := by rw [hjeq, Nat.mod_eq_of_lt (by omega : i + 1 < cyc.length)]
          subst hji1
          rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega),
              hget_segU (segU.length - i) (by omega), hget_segU (segU.length - (i + 1)) (by omega)]
          have he := (hpu_step (segU.length - (i + 1)) (by dsimp only [pu] at hpu_len'; omega)).2.2.1
          have hidx : segU.length - (i + 1) + 1 = segU.length - i := by omega
          rw [hinv.cadj_si.1]
          simpa [hidx] using he
        · by_cases hiEqU : i = segU.length
          · subst hiEqU
            rw [dif_pos le_rfl, hget_segU (segU.length - segU.length) (by omega)]
            have hu0 : pu[segU.length - segU.length]'(by omega) = u := by
              have hsub0 : segU.length - segU.length = 0 := Nat.sub_self _; simp only [hsub0]; rw [getElem_of_eq hpu_cons 0]; rfl
            rw [hu0]
            by_cases hV0 : segV.length = 0
            · have hj0 : j = 0 := by
                rw [hjeq]; have : segU.length + 1 = cyc.length := by omega
                rw [this, Nat.mod_self]
              subst hj0
              rw [dif_pos rfl]
              have hbv : b = v := by
                have := hpv_get_b; simp only [hV0] at this; rw [getElem_of_eq hpv_cons 0] at this; exact this.symm
              rw [hbv]; exact huv
            · have hji1 : j = segU.length + 1 := by rw [hjeq, Nat.mod_eq_of_lt (by omega : segU.length + 1 < cyc.length)]
              subst hji1
              rw [dif_neg (by omega), dif_neg (by omega)]
              have hv0 : segV[segU.length + 1 - 1 - segU.length]'(by omega) = v := by
                have h0 : segU.length + 1 - 1 - segU.length = 0 := by omega
                simp only [h0, hget_segV 0 (by omega)]; rw [getElem_of_eq hpv_cons 0]; rfl
              rw [hv0]; exact huv
          · rw [dif_neg (by omega)]
            by_cases hilast : i + 1 < cyc.length
            · have hji1 : j = i + 1 := by rw [hjeq, Nat.mod_eq_of_lt hilast]
              subst hji1
              rw [dif_neg (by omega), dif_neg (by omega),
                  hget_segV (i - 1 - segU.length) (by omega), hget_segV (i + 1 - 1 - segU.length) (by omega)]
              have he := (hpv_step (i - 1 - segU.length) (by dsimp only [pv] at hpv_len'; omega)).2.2.1
              have hidx : i - 1 - segU.length + 1 = i + 1 - 1 - segU.length := by omega
              simpa [hidx] using he
            · have hj0 : j = 0 := by
                rw [hjeq]; have : i + 1 = cyc.length := by omega
                rw [this, Nat.mod_self]
              subst hj0
              rw [dif_pos rfl, hget_segV (i - 1 - segU.length) (by omega)]
              have hidx : i - 1 - segU.length = segV.length - 1 := by omega
              have hidx2 : segV.length - 1 + 1 = segV.length := by omega
              have he := (hpv_step (segV.length - 1) (by dsimp only [pv] at hpv_len'; omega)).2.2.1
              have he' : st.cadj pv[segV.length - 1] pv[segV.length] = true := by simpa [hidx2] using he
              rw [hpv_get_b] at he'
              simpa [hidx] using he'
    exact hstep_mod ((i + 1) % cyc.length) (Nat.mod_lt _ (by omega)) rfl
  -- Build `OddCycle`
  let B : OddCycle st.act st.cadj :=
    { cyc := cyc
      nodup := hcyc_nd
      odd := by simp [cyc]; omega
      len_ge := by simp [cyc]; omega
      mem_act := fun x hx => by
        have hST : st.inS x = true ∨ st.inT x = true := by
          simp only [cyc, List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at hx
          rcases hx with hx0 | hxU | hxV
          · rw [hx0]; exact Or.inl hbS
          · exact (hpu_all x (hsegU_sub x hxU)).1
          · exact (hpv_all x (hsegV_sub x hxV)).1
        rcases hST with hS | hT
        · exact hinv.S_act x hS
        · exact hinv.T_act x hT
      edges := hcyc_edges }
  -- Mate closure on `cyc \ {b}` and `cmate b ∉ cyc ∨ cmate b = b`
  have hmate_seg : ∀ (pw seg rest : List (Fin m)),
      pw = seg ++ b :: rest →
      (∀ h0 : 0 < pw.length, st.inS pw[0] = true) →
      (∀ (i : ℕ) (hi : i + 1 < pw.length),
        (st.inS pw[i] = true → st.inT pw[i + 1] = true ∧ pw[i + 1] = st.cmate pw[i]) ∧
        (st.inT pw[i] = true → st.inS pw[i + 1] = true)) →
      (∀ y ∈ pw, st.inS y = true ∨ st.inT y = true) →
      seg.length % 2 = 0 →
      ∀ x ∈ seg, st.cmate x ∈ seg := by
    intro pw seg rest hsp hS0 hstep hall hev x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hget : seg[k] = pw[k]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega) := by rw [getElem_of_eq hsp k, List.getElem_append_left hk]
    have hpar := alt_parity_at st.inS st.inT hinv.ST_disj pw hS0
      (fun i hi => ⟨fun hS => (hstep i hi).1 hS |>.1, (hstep i hi).2⟩)
    by_cases hk2 : k % 2 = 0
    · have hS := (hpar k (by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)).1 hk2
      have hm := (hstep k (by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)).1 hS
      rw [hget, ← hm.2, getElem_of_eq hsp (k + 1), List.getElem_append_left (by omega)]
      exact List.getElem_mem _
    · have hk1 : k % 2 = 1 := by omega
      have hS := (hpar (k - 1) (by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)).1 (by omega)
      have hm := (hstep (k - 1) (by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)).1 hS
      have hidx : k - 1 + 1 = k := by omega
      have h2 : pw[k]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega) = st.cmate (pw[k - 1]'(by have := congrArg List.length hsp; simp only [List.length_append, List.length_cons] at this; omega)) := by
        simpa [hidx] using hm.2
      rw [hget, h2, hinv.cmate_valid.inv, getElem_of_eq hsp (k - 1), List.getElem_append_left (by omega)]
      exact List.getElem_mem _
  have hmate_u := hmate_seg pu segU restU hpu_split (fun h0 => by rw [getElem_of_eq hpu_cons 0 h0]; exact huS)
    (fun i hi => let h := hpu_step i hi; ⟨h.2.2.2.1, h.2.2.2.2⟩)
    (fun y hy => (hpu_all y hy).1) hsegU_even
  have hmate_v := hmate_seg pv segV restV hpv_split (fun h0 => by rw [getElem_of_eq hpv_cons 0 h0]; exact hvS)
    (fun i hi => let h := hpv_step i hi; ⟨h.2.2.2.1, h.2.2.2.2⟩)
    (fun y hy => (hpv_all y hy).1) hsegV_even
  have hrt_b : st.root b = st.root u := (hpu_all b hb_pu).2.1
  rw [hbc_eq]
  refine ⟨hbS, ⟨B, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [cyc, List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at hx
    rcases hx with hx0 | hxU | hxV
    · rw [hx0]; exact ⟨Or.inl hbS, le_rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxU
      have hget : segU[k] = pu[k]'(by have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; dsimp only [pu] at this ⊢; omega) := by rw [getElem_of_eq hpu_split k, List.getElem_append_left hk]
      have hmem : segU[k] ∈ pu := hsegU_sub _ (List.getElem_mem _)
      refine ⟨(hpu_all _ hmem).1, ?_, (hpu_all _ hmem).2.1.trans hrt_b.symm⟩
      rw [hget]
      exact hdep_le_prefix pu segU restU hpu_split (fun i hi => (hpu_step i hi).2.1) k (by omega)
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxV
      have hget : segV[k] = pv[k]'(by have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; dsimp only [pv] at this ⊢; omega) := by rw [getElem_of_eq hpv_split k, List.getElem_append_left hk]
      have hmem : segV[k] ∈ pv := hsegV_sub _ (List.getElem_mem _)
      refine ⟨(hpv_all _ hmem).1, ?_, (hpv_all _ hmem).2.1.trans (hsame.symm.trans hrt_b.symm)⟩
      rw [hget]
      exact hdep_le_prefix pv segV restV hpv_split (fun i hi => (hpv_step i hi).2.1) k (by omega)
  · intro x hx hne
    simp only [cyc, List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at hx ⊢
    rcases hx with hx0 | hxU | hxV
    · exact absurd hx0 hne
    · exact Or.inr (Or.inl (hmate_u x hxU))
    · exact Or.inr (Or.inr (hmate_v x hxV))
  · by_cases hbfix : st.cmate b = b
    · exact Or.inr hbfix
    · left
      intro hmem
      have hne_b : st.cmate b ≠ b := hbfix
      have hdep_lt := (hinv.S_forest b hbS hne_b).2.2.2.1
      rw [(hinv.S_forest b hbS hne_b).2.2.1] at hdep_lt
      simp only [cyc, List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse] at hmem
      rcases hmem with heq | hxU | hxV
      · exact hne_b heq
      · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hxU
        have hget : segU[k] = pu[k]'(by have := congrArg List.length hpu_split; simp only [List.length_append, List.length_cons] at this; change pu.length = segU.length + (restU.length + 1) at this; dsimp only [pu] at this ⊢; omega) := by rw [getElem_of_eq hpu_split k, List.getElem_append_left hk]
        have hle := hdep_le_prefix pu segU restU hpu_split (fun i hi => (hpu_step i hi).2.1) k (by omega)
        rw [← hget, heq] at hle; omega
      · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hxV
        have hget : segV[k] = pv[k]'(by have := congrArg List.length hpv_split; simp only [List.length_append, List.length_cons] at this; change pv.length = segV.length + (restV.length + 1) at this; dsimp only [pv] at this ⊢; omega) := by rw [getElem_of_eq hpv_split k, List.getElem_append_left hk]
        have hle := hdep_le_prefix pv segV restV hpv_split (fun i hi => (hpv_step i hi).2.1) k (by omega)
        rw [← hget, heq] at hle; omega

end Edmonds
end MMN
