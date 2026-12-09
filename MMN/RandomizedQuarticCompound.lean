/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedQuarticExterior
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # The second compound matrix

The determinant of the second compound of a square matrix is the
$(k-1)$st power of its determinant.
-/

namespace MMN.RandomizedQuartic
open Matrix
open scoped BigOperators Matrix

variable {F W : Type*} [Field F] [Fintype W] [LinearOrder W]

/-- Skew reconstruction is always skew, even before using characteristic. -/
theorem reconstructed_skew (z : UpperPair W → F) :
    (skewFromUpper z).transpose = -skewFromUpper z := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skewFromUpper, h, not_lt_of_gt h]
  · simp [skewFromUpper]
  · simp [skewFromUpper, h, not_lt_of_gt h]

theorem upper_reconstructed (z : UpperPair W → F) :
    upperCoordinates (skewFromUpper z) = z := by
  funext p
  simp [upperCoordinates, skewFromUpper, p.property]

/-- Coordinate representation of congruence M S Mᵀ on skew matrices. -/
noncomputable def compoundAction (M : Matrix W W F) :
    (UpperPair W → F) →ₗ[F] (UpperPair W → F) where
  toFun z := upperCoordinates (M * (skewFromUpperLinear z) * M.transpose)
  map_add' x y := by
    rw [map_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c x := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

noncomputable def compound (M : Matrix W W F) :
    Matrix (UpperPair W) (UpperPair W) F := LinearMap.toMatrix' (compoundAction M)

theorem congruence_skew (M S : Matrix W W F) (h : S.transpose = -S) :
    (M * S * M.transpose).transpose = -(M * S * M.transpose) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem compound_mul (M N : Matrix W W F) (h2 : (2 : F) ≠ 0) :
    compound (M*N) = compound M * compound N := by
  unfold compound
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro z
  change upperCoordinates ((M*N) * skewFromUpper z * (M*N).transpose) =
    upperCoordinates (M * skewFromUpper (upperCoordinates
      (N * skewFromUpper z * N.transpose)) * M.transpose)
  rw [skewFromUpper_upperCoordinates _ h2 (congruence_skew N _ (reconstructed_skew z)),
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem compound_one : compound (1 : Matrix W W F) = 1 := by
  unfold compound
  have h : compoundAction (1 : Matrix W W F) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change upperCoordinates (1 * skewFromUpper z * (1 : Matrix W W F).transpose) = z
    simpa using upper_reconstructed z
  rw [h, LinearMap.toMatrix'_id]

/-- A coordinate unit reconstructs to the wedge of two coordinate units. -/
theorem reconstruct_single (q : UpperPair W) :
    skewFromUpper (Pi.single q (1 : F)) =
      wedgeRow (Pi.single q.val.1 1) (Pi.single q.val.2 1) := by
  classical
  have hq := q.property
  have hne : q.val.1 ≠ q.val.2 := ne_of_lt hq
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases h₁ : i = q.val.1 <;> by_cases h₂ : j = q.val.2 <;>
      by_cases h₃ : i = q.val.2 <;> by_cases h₄ : j = q.val.1 <;>
      simp [skewFromUpper, hij, Pi.single_apply, wedgeRow, Subtype.ext_iff,
        Prod.ext_iff, h₁, h₂, h₃, h₄, eq_comm] <;> grind
  · simp [skewFromUpper, wedgeRow, mul_comm]
  · by_cases h₁ : i = q.val.1 <;> by_cases h₂ : j = q.val.2 <;>
      by_cases h₃ : i = q.val.2 <;> by_cases h₄ : j = q.val.1 <;>
      simp [skewFromUpper, hji, not_lt_of_gt hji, Pi.single_apply, wedgeRow,
        Subtype.ext_iff, Prod.ext_iff, h₁, h₂, h₃, h₄, eq_comm] <;> grind

/-- The representation is exactly the matrix of all ordered two-row minors. -/
theorem compound_apply (M : Matrix W W F) (p q : UpperPair W) :
    compound M p q = M p.val.1 q.val.1 * M p.val.2 q.val.2 -
      M p.val.1 q.val.2 * M p.val.2 q.val.1 := by
  rw [compound, LinearMap.toMatrix'_apply]
  change (M * skewFromUpper (Pi.single q (1 : F)) * M.transpose : Matrix W W F)
    p.val.1 p.val.2 = _
  rw [reconstruct_single, wedge_as_outer, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, Matrix.vecMul_transpose,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp [Matrix.vecMulVec_apply, Matrix.col]

/-- Coordinate action on an actual skew matrix. -/
theorem compound_mulVec_skew (M S : Matrix W W F) (h2 : (2 : F) ≠ 0)
    (hS : S.transpose = -S) :
    compound M *ᵥ upperCoordinates S = upperCoordinates (M*S*M.transpose) := by
  rw [compound, LinearMap.toMatrix'_mulVec]
  change upperCoordinates (M * skewFromUpper (upperCoordinates S) * M.transpose) = _
  rw [skewFromUpper_upperCoordinates S h2 hS]

/-- A pair containing i is determined by its unique other endpoint. -/
theorem pair_incidence_card (i : W) :
    (Finset.univ.filter (fun p : UpperPair W => p.val.1 = i ∨ p.val.2 = i)).card =
      Fintype.card W - 1 := by
  classical
  let e : {p : UpperPair W // p.val.1 = i ∨ p.val.2 = i} ≃ {j : W // j ≠ i} :=
    { toFun := fun p => if h : p.val.val.1 = i then
        ⟨p.val.val.2, by intro he; exact (ne_of_lt p.val.property) (h.trans he.symm)⟩
      else ⟨p.val.val.1,h⟩
      invFun := fun j => if h : j.val < i then ⟨⟨(j.val,i),h⟩,Or.inr rfl⟩
        else ⟨⟨(i,j.val),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm j.property)⟩,Or.inl rfl⟩
      left_inv := by
        intro p
        rcases p with ⟨⟨⟨a,b⟩,hab⟩,hp⟩
        rcases hp with ha | hb
        · change a = i at ha
          subst a
          simp [not_lt_of_gt hab]
        · change b = i at hb
          subst b
          simp [hab, ne_of_lt hab]
      right_inv := by
        intro j
        by_cases hj : j.val < i <;> simp [hj, j.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype_compl (fun j : W => j = i),
    Fintype.card_subtype_eq]

/-- Every diagonal scalar occurs once for each of the other endpoints. -/
theorem pair_product (d : W → F) :
    (∏ p : UpperPair W, d p.val.1 * d p.val.2) =
      (∏ i : W, d i) ^ (Fintype.card W-1) := by
  classical
  let f (p : UpperPair W) (i : W) := if i = p.val.1 ∨ i = p.val.2 then d i else 1
  have hp (p : UpperPair W) : (∏ i : W, f p i) = d p.val.1*d p.val.2 := by
    unfold f
    rw [← Finset.prod_filter]
    have he : (Finset.univ.filter (fun i : W => i = p.val.1 ∨ i = p.val.2)) =
        {p.val.1,p.val.2} := by ext i; simp
    rw [he, Finset.prod_insert (by simpa using ne_of_lt p.property), Finset.prod_singleton]
  have hi (i : W) : (∏ p : UpperPair W, f p i) = d i ^ (Fintype.card W-1) := by
    unfold f
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    simpa only [eq_comm] using pair_incidence_card i
  calc
    _ = ∏ p : UpperPair W, ∏ i : W, f p i := by simp only [hp]
    _ = ∏ i : W, ∏ p : UpperPair W, f p i := Finset.prod_comm
    _ = ∏ i : W, d i ^ (Fintype.card W-1) := by simp only [hi]
    _ = _ := by rw [Finset.prod_pow]

theorem compound_diagonal (d : W → F) :
    compound (Matrix.diagonal d) = Matrix.diagonal (fun p : UpperPair W => d p.val.1*d p.val.2) := by
  classical
  ext p q
  have hp := p.property
  have hq := q.property
  by_cases h : p = q
  · subst q
    simp [compound_apply, ne_of_lt hp, (ne_of_lt hp).symm]
  · rw [Matrix.diagonal_apply_ne _ h, compound_apply]
    by_cases h₁ : p.val.1 = q.val.1 <;> by_cases h₂ : p.val.2 = q.val.2 <;>
      by_cases h₃ : p.val.1 = q.val.2 <;> by_cases h₄ : p.val.2 = q.val.1 <;>
      simp [Matrix.diagonal_apply, h₁,h₂,h₃,h₄] <;> grind [Subtype.ext_iff, Prod.ext_iff]

theorem det_compound_diagonal (d : W → F) :
    (compound (Matrix.diagonal d)).det = (Matrix.diagonal d).det ^ (Fintype.card W-1) := by
  rw [compound_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, pair_product]

/-- Scaling the i-th row and inversely scaling the i-th column conjugates
 a transvection with parameter c to the transvection with parameter 2c. -/
theorem transvection_double_conjugacy (i j : W) (hij : i ≠ j) (c : F)
    (h2 : (2 : F) ≠ 0) :
    ∃ D E : Matrix W W F, D*E = 1 ∧
      D * Matrix.transvection i j c * E = Matrix.transvection i j (c+c) := by
  let d : W → F := fun a => if a = i then 2 else 1
  let e : W → F := fun a => if a = i then 2⁻¹ else 1
  refine ⟨Matrix.diagonal d, Matrix.diagonal e, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    by_cases ha : a = i <;> simp [d,e,ha,h2]
  · ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hj : b = j <;>
      by_cases hab : a = b <;>
      simp [d,e,Matrix.transvection,Matrix.one_apply,Matrix.single_apply,
        ha,hb,hj,hab,hij,h2] <;> grind

/-- The determinant of the compound of a transvection is one. This uses
 conjugacy to its square and multiplicativity, so no order on pairs is needed. -/
theorem det_compound_transvection (i j : W) (hij : i ≠ j) (c : F)
    (h2 : (2 : F) ≠ 0) : (compound (Matrix.transvection i j c)).det = 1 := by
  let T := Matrix.transvection i j c
  let x := (compound T).det
  obtain ⟨D,E,hDE,hconj⟩ := transvection_double_conjugacy i j hij c h2
  have hd : (compound D).det * (compound E).det = 1 := by
    rw [← Matrix.det_mul, ← compound_mul D E h2, hDE, compound_one, Matrix.det_one]
  have hsq : T*T = Matrix.transvection i j (c+c) := Matrix.transvection_mul_transvection_same i j hij c c
  have hc : D*T*E = T*T := hconj.trans hsq.symm
  have hh := congrArg (fun A => (compound A).det) hc
  simp only [compound_mul _ _ h2, Matrix.det_mul] at hh
  change (compound D).det*x*(compound E).det = x*x at hh
  have hx : x ≠ 0 := by
    have ht : T * Matrix.transvection i j (-c) = 1 := by
      simp [T,Matrix.transvection_mul_transvection_same i j hij]
    have hz := congrArg (fun A => (compound A).det) ht
    simp only [compound_mul _ _ h2, Matrix.det_mul, compound_one, Matrix.det_one] at hz
    change x * (compound (Matrix.transvection i j (-c))).det = 1 at hz
    intro hx
    simp [hx] at hz
  have he : x*x=x := by
    calc
      x*x = (compound D).det*x*(compound E).det := hh.symm
      _ = ((compound D).det*(compound E).det)*x := by ring
      _ = x := by rw [hd,one_mul]
  exact (mul_left_cancel₀ hx) (he.trans (mul_one x).symm)

/-- The full exterior-square determinant identity, including singular matrices
 and the empty exterior-coordinate cases. -/
theorem det_compound (M : Matrix W W F) (h2 : (2 : F) ≠ 0) :
    (compound M).det = M.det ^ (Fintype.card W-1) := by
  apply Matrix.diagonal_transvection_induction
    (P := fun A => (compound A).det = A.det ^ (Fintype.card W-1)) M
  · intro d _
    exact det_compound_diagonal d
  · intro t
    rw [t.det, one_pow]
    exact det_compound_transvection t.i t.j t.hij t.c h2
  · intro A B hA hB
    rw [compound_mul A B h2, Matrix.det_mul, Matrix.det_mul, hA, hB, mul_pow]

end MMN.RandomizedQuartic
