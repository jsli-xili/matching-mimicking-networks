/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.PaddedRootWitness
import MMN.CompressionRelabel

/-!
# Transfer through padded graphs

Transfers matching information between the padded graph and its quotient, preserving the
relevant state correspondence.
-/

namespace MMN
open Matrix

/-- The same generic minor can be tested over any extension field, including
 the algebraic closure used for square roots. -/
theorem extended_generic_range_iff {V Z F : Type*} [LinearOrder V]
    [Fintype Z] [DecidableEq Z] [Field F] [Algebra (TutteField V) F]
    (G : SimpleGraph V) (e : Z ↪ V) :
    (((genericTutteMatrix G).map (algebraMap (TutteField V) F)).submatrix e e).det ≠ 0 ↔
      MatchingOn G (Set.range e) := by
  let f := algebraMap (TutteField V) F
  have hm : (((genericTutteMatrix G).map f).submatrix e e).det =
      f ((genericTutteMatrix G).submatrix e e).det :=
    (f.map_det ((genericTutteMatrix G).submatrix e e)).symm
  rw [hm]
  exact (not_congr (map_eq_zero_iff f f.injective)).trans (genericTutte_range_iff G e)

/-- The simple support graph of a skew-symmetric matrix. -/
def skewSupportGraph {V F : Type*} [Field F] (A : Matrix V V F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) : SimpleGraph V where
  Adj x y := A x y ≠ 0
  symm := by
    constructor
    intro x y h
    have he : A y x = -A x y := congrFun (congrFun hA x) y
    simpa [he] using h
  loopless.irrefl := by
    intro x h
    have he : A x x = -A x x := congrFun (congrFun hA x) x
    have hz : 2 * A x x = 0 := by linear_combination he
    exact h ((mul_eq_zero.mp hz).resolve_left h2)

/-- A nonsingular supported principal minor gives a perfect matching on its index set. -/
theorem matchingOn_support_range {V Z F : Type*} [Field F] [Fintype Z] [DecidableEq Z]
    (A : Matrix V V F) (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0)
    (e : Z ↪ V) (hd : (A.submatrix e e).det ≠ 0) :
    MatchingOn (skewSupportGraph A hA h2) (Set.range e) := by
  classical
  let P := skewSupportGraph A hA h2
  have hs : (A.submatrix e e).transpose = -(A.submatrix e e) := by
    ext i j
    exact congrFun (congrFun hA (e i)) (e j)
  have hM : HasPerfectMatching (P.comap e) :=
    exists_perfectMatching_of_supported_det_ne_zero _ _ h2 hs
      (fun i j h => by
        change ¬ A (e i) (e j) ≠ 0 at h
        exact not_not.mp h) hd
  have hall : MatchingOn (P.comap e) Set.univ := by
    rw [hasPerfectMatching_iff_involution] at hM
    obtain ⟨f,hf,hm⟩ := hM
    exact ⟨f,hf,fun x _ => ⟨hm x,Set.mem_univ _⟩⟩
  have he : e ⁻¹' Set.range e = Set.univ := by ext x; simp
  exact (matchingOn_comap_embedding e P (Set.range e) (fun _ hx => hx)).mp (he.symm ▸ hall)

/-- Restrict the matching to the closed image of the quotient embedding
    and transport its edges to the fiber quotient. -/
theorem matchingOn_quotient_of_padded {V U : Type*} (P G : SimpleGraph V)
    (q : V → Option U) (e : U ↪ V) (S : Set V) (T : Set U)
    (hstate : e ⁻¹' S = T)
    (hclosed : ∀ x ∈ Set.range e, ∀ y, P.Adj x y → y ∈ Set.range e)
    (hedge : ∀ u v, P.Adj (e u) (e v) → (fiberQuotient G q).Adj u v)
    (hm : MatchingOn P S) : MatchingOn (fiberQuotient G q) T := by
  have hr : MatchingOn P (S ∩ Set.range e) := by
    obtain ⟨f,hf,ha⟩ := hm
    exact ⟨f,hf,fun x hx => ⟨(ha x hx.1).1,(ha x hx.1).2,
      hclosed x hx.2 (f x) (ha x hx.1).1⟩⟩
  have hpre : e ⁻¹' (S ∩ Set.range e) = T := by
    ext u
    change (e u ∈ S ∧ e u ∈ Set.range e) ↔ u ∈ T
    rw [← hstate]
    exact ⟨And.left,fun h => ⟨h,⟨u,rfl⟩⟩⟩
  have hcomap := (matchingOn_comap_embedding e P (S ∩ Set.range e) (fun _ hx => hx.2)).mpr hr
  rw [hpre] at hcomap
  obtain ⟨f,hf,ha⟩ := hcomap
  exact ⟨f,hf,fun u hu => ⟨hedge u (f u) (ha u hu).1,(ha u hu).2⟩⟩

end MMN
