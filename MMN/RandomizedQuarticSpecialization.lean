/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticJacobianCriterion
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic

/-! # Injectivity under specialization

Algebraic independence of a specialized transcendence basis implies
injectivity on the response algebra.
-/

namespace MMN.RandomizedQuartic

/-- An algebraic extension of a domain cannot have a nonzero kernel under a
ring map which is injective on the base ring. -/
theorem injective_of_algebraic_base {R A B : Type*}
    [CommRing R] [CommRing A] [IsDomain A] [CommRing B] [Algebra R A]
    (f : A →+* B) (hbase : Function.Injective (f.comp (algebraMap R A)))
    (halg : ∀ a : A, IsAlgebraic R a) : Function.Injective f := by
  have hzero (a : A) (ha : f a = 0) : a = 0 := by
    by_contra hne
    obtain ⟨r,hr,c,hc⟩ := (halg a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
    have hz : (f.comp (algebraMap R A)) r = (f.comp (algebraMap R A)) 0 := by
      change f (algebraMap R A r) = f (algebraMap R A 0)
      rw [hc,map_mul,ha,zero_mul]
      simp
    exact hr (hbase hz)
  intro a b h
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,h,sub_self]

/-- Independent specialized generators make the map injective on their
adjoined subalgebra; the surrounding domain need not be a field. -/
theorem injective_on_adjoin_of_independent_images {K A B ι : Type*}
    [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (x : ι → A)
    (hi : AlgebraicIndependent K (f ∘ x)) :
    Function.Injective (f.toRingHom.comp (algebraMap (Algebra.adjoin K (Set.range x)) A)) := by
  classical
  have hcomp : MvPolynomial.aeval (f ∘ x) = f.comp (MvPolynomial.aeval x) := by
    ext i
    simp [Function.comp_def]
  have hinj : Function.Injective (MvPolynomial.aeval (f ∘ x)) := algebraicIndependent_iff_injective_aeval.mp hi
  intro a b hab
  have inRange (v : A) (hv : v ∈ Algebra.adjoin K (Set.range x)) :
      ∃ p : MvPolynomial ι K, MvPolynomial.aeval x p = v := by
    rwa [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hv
  obtain ⟨pa,hpa⟩ := inRange a a.property
  obtain ⟨pb,hpb⟩ := inRange b b.property
  have he : MvPolynomial.aeval (f ∘ x) pa = MvPolynomial.aeval (f ∘ x) pb := by
    rw [hcomp]
    change f (MvPolynomial.aeval x pa) = f (MvPolynomial.aeval x pb)
    rw [hpa,hpb]
    exact hab
  have hp := hinj he
  apply Subtype.ext
  calc
    (a : A) = MvPolynomial.aeval x pa := hpa.symm
    _ = MvPolynomial.aeval x pb := congrArg (MvPolynomial.aeval x) hp
    _ = (b : A) := hpb

/-- Specialization: after exhibiting an algebraically
independent image of a transcendence basis, it suffices to show that the
original domain is algebraic over the subalgebra it generates. -/
theorem specialization_injective {K A B ι : Type*}
    [Field K] [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (x : ι → A)
    (hi : AlgebraicIndependent K (f ∘ x))
    (halg : ∀ a : A, IsAlgebraic (Algebra.adjoin K (Set.range x)) a) :
    Function.Injective f := by
  exact injective_of_algebraic_base f.toRingHom
    (injective_on_adjoin_of_independent_images f x hi) halg

/-- Specialization preserves all polynomial identities and nonidentities on
the response algebra if a set of spanning differential rows stays
algebraically independent. The ambient derivations must span on a finite
transcendence basis. -/
theorem specialization_injective_of_derivation_span {K A B F ι E : Type*}
    [Field K] [CharZero K] [CommRing A] [IsDomain A] [CommRing B]
    [Field F] [Algebra K A] [Algebra K B] [Algebra K F] [Fintype E]
    (f : A →ₐ[K] B) (e : A →ₐ[K] F) (he : Function.Injective e)
    (δ : E → Derivation K F F) (z : E → F) (hz : IsTranscendenceBasis K z)
    (hbasis : Submodule.span F (Set.range (fun i j => δ j (z i))) = ⊤)
    (x : ι → A) (hi : AlgebraicIndependent K (f ∘ x))
    (hspan : ∀ a : A, (fun j => δ j (e a)) ∈
      Submodule.span F (Set.range (fun i j => δ j (e (x i))))) : Function.Injective f := by
  refine specialization_injective f x hi (fun a => ?_)
  by_contra ha
  have hx := AlgebraicIndependent.of_comp f hi
  have hxa : AlgebraicIndependent K (fun o : Option ι => o.elim a x) :=
    (hx.option_iff_transcendental a).mpr ha
  have hi' := derivation_rows_of_algebraicIndependent δ z hz hbasis _
    (hxa.map (f := e) he.injOn)
  exact (linearIndependent_option.mp hi').2 (hspan a)

/-- A surviving minor provides the independent images required for
injectivity of specialization. -/
theorem specialization_injective_of_derivation_minor {K A F G ι E : Type*}
    [Field K] [CharZero K] [CommRing A] [IsDomain A] [Field F] [Field G]
    [Algebra K A] [Algebra K F] [Algebra K G] [Fintype E] [Fintype ι] [DecidableEq ι]
    (f : A →ₐ[K] G) (e : A →ₐ[K] F) (he : Function.Injective e)
    (δ : E → Derivation K F F) (z : E → F) (hz : IsTranscendenceBasis K z)
    (hbasis : Submodule.span F (Set.range (fun i j => δ j (z i))) = ⊤)
    (x : ι → A) (ε : ι → Derivation K G G)
    (hminor : (Matrix.of (fun i j => ε j (f (x i)))).det ≠ 0)
    (hspan : ∀ a : A, (fun j => δ j (e a)) ∈
      Submodule.span F (Set.range (fun i j => δ j (e (x i))))) : Function.Injective f :=
  specialization_injective_of_derivation_span f e he δ z hz hbasis x
    (algebraicIndependent_of_derivation_det ε (f ∘ x) hminor) hspan

/-- A maximal minor on a generating family suffices for the old rank bound,
and a nonzero minor on the same specialized rows proves injectivity. -/
theorem specialization_injective_of_rank_minors {K A F G ι E P : Type*}
    [Field K] [CharZero K] [CommRing A] [IsDomain A] [Field F] [Field G]
    [Algebra K A] [Algebra K F] [Algebra K G] [Fintype E] [Finite P]
    [Fintype ι] [DecidableEq ι]
    (f : A →ₐ[K] G) (e : A →ₐ[K] F) (he : Function.Injective e)
    (δ : E → Derivation K F F) (z : E → F) (hz : IsTranscendenceBasis K z)
    (hbasis : Submodule.span F (Set.range (fun i j => δ j (z i))) = ⊤)
    (y : P → A) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (r : ι → P) (c : ι → E) (ε : ι → Derivation K G G)
    (hgeneric : (Matrix.of (fun i j => δ (c j) (e (y (r i))))).det ≠ 0)
    (hrank : (Matrix.of (fun i j => δ j (e (y i)))).rank ≤ Fintype.card ι)
    (hminor : (Matrix.of (fun i j => ε j (f (y (r i))))).det ≠ 0) :
    Function.Injective f := by
  let D := Matrix.of (fun i j => δ j (e (y i)))
  let L := Submodule.span F (Set.range (D.row ∘ r))
  have hL : L = Submodule.span F (Set.range D.row) :=
    row_span_eq_of_rank_minor D r c hgeneric hrank
  refine specialization_injective_of_derivation_minor f e he δ z hz hbasis
    (y ∘ r) ε hminor (fun a => ?_)
  change (fun j => δ j (e a)) ∈ L
  have ha : a ∈ Algebra.adjoin K (Set.range y) :=
    hy ▸ Algebra.mem_top
  refine Algebra.adjoin_induction
    (p := fun a _ => (fun j => δ j (e a)) ∈ L) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    rw [hL]
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro k
    simp only [AlgHom.commutes, Derivation.map_algebraMap]
    exact L.zero_mem
  · intro a b _ _ ha hb
    have h : (fun j => δ j (e (a + b))) =
        (fun j => δ j (e a)) + (fun j => δ j (e b)) := by
      funext j
      simp
    rw [h]
    exact L.add_mem ha hb
  · intro a b _ _ ha hb
    have h : (fun j => δ j (e (a * b))) =
        e a • (fun j => δ j (e b)) + e b • (fun j => δ j (e a)) := by
      funext j
      simp [Derivation.leibniz, smul_eq_mul]
    rw [h]
    exact L.add_mem (L.smul_mem _ hb) (L.smul_mem _ ha)

end MMN.RandomizedQuartic
