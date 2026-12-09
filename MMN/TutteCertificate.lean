/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.JacobianDegrees
import MMN.RandomizedQuarticTutteCertificate

/-!
# The polynomial certificate for a Tutte response

The logarithmic minor is represented both as a cleared polynomial and as a
quotient of integer determinants. Its incidence degrees follow by counting
each vertex in the row and column sets of those determinants.
-/

namespace MMN.RandomizedQuartic

open Matrix MvPolynomial
open scoped BigOperators

section Entries

variable {V : Type*} [LinearOrder V]

private theorem integer_tutte_incidence (G : SimpleGraph V) (x y v : V) :
    (integerTutteMatrix G x y).IsWeightedHomogeneous (incidenceWeight v)
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
  classical
  by_cases hadj : G.Adj x y
  · have h := isWeightedHomogeneous_X (R := ℤ) (incidenceWeight v) s(x,y)
    change (X s(x,y) : MvPolynomial (Sym2 V) ℤ).IsWeightedHomogeneous (incidenceWeight v)
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) at h
    by_cases hlt : x < y
    · simpa [integerTutteMatrix, hadj, hlt] using h
    · simpa [integerTutteMatrix, hadj, hlt] using h.neg
  · simpa [integerTutteMatrix, hadj] using
      isWeightedHomogeneous_zero ℤ (incidenceWeight v)
        ((if x = v then 1 else 0) + (if y = v then 1 else 0))

private theorem integer_tutte_missing_edge (G : SimpleGraph V) (x y a b : V) (hab : ¬ G.Adj a b) :
    (integerTutteMatrix G x y).IsWeightedHomogeneous (Pi.single s(a,b) 1) 0 := by
  classical
  by_cases hadj : G.Adj x y
  · have he : s(x,y) ≠ s(a,b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab hadj
      · exact hab hadj.symm
    have hh := isWeightedHomogeneous_X (R := ℤ) (Pi.single s(a,b) 1 : Sym2 V → ℕ) s(x,y)
    by_cases hlt : x < y
    · simpa [integerTutteMatrix, hadj, hlt, Pi.single_apply, he] using hh
    · simpa [integerTutteMatrix, hadj, hlt, Pi.single_apply, he] using hh.neg
  · simpa [integerTutteMatrix, hadj] using
      isWeightedHomogeneous_zero ℤ (Pi.single s(a,b) 1 : Sym2 V → ℕ) 0

end Entries

section Certificate
variable {V I W P Q : Type*} [LinearOrder V] [Fintype (Sym2 V)]
  [Fintype I] [DecidableEq I] [Fintype W] [LinearOrder W]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Every selected minor of the generic logarithmic Jacobian has an integer
certificate with fixed vertex incidence degrees and only actual edge variables. -/
theorem tutte_certificate_incidence (G : SimpleGraph V) (f : I → V) (g : W → V)
    (hf : Function.Injective (Sum.elim f g))
    (rows : P ⊕ Q ≃ UpperPair W) (x y : P → I ⊕ W)
    (hadj : ∀ q, G.Adj (Sum.elim f g (x q)) (Sum.elim f g (y q)))
    (horder : ∀ q, Sum.elim f g (x q) < Sum.elim f g (y q))
    (hn : ((genericTutteMatrix G).submatrix f f).det ≠ 0) :
    let A := integerTutteMatrix G
    let J := A.submatrix f f
    let C := A.submatrix f g
    let D := A.submatrix g g
    let e := fun q => s(Sum.elim f g (x q), Sum.elim f g (y q))
    let u := fun q => (rows (.inl q)).val.1
    let v := fun q => (rows (.inl q)).val.2
    let s := Fintype.card W - 1
    ∃ p : MvPolynomial (Sym2 V) ℤ,
      tutteIntegerPolynomialMap V p =
        ((genericTutteMatrix G).submatrix f f).det ^ s *
        ((derivativeColumns (K := ℚ) (fun q => tutteLogDerivation (e q))
          (principalSchur (genericTutteMatrix G) f g)).submatrix (rows ∘ Sum.inl) id).det ∧
      J.det ^ (2*Fintype.card P) * p = J.det ^ s * integerJacobianNumerator J C D u v e ∧
      (∀ a : V, p.IsWeightedHomogeneous (incidenceWeight a)
        (s*((∑ i, if f i = a then 1 else 0) + ∑ i, if f i = a then 1 else 0) +
          ∑ i, ((if g (u i) = a then 1 else 0) + (if g (v i) = a then 1 else 0)))) ∧
      (∀ a b : V, ¬ G.Adj a b → ∀ β ∈ p.support, β s(a,b) = 0) := by
  classical
  dsimp only
  let A := integerTutteMatrix G
  let B := genericTutteMatrix G
  let J := A.submatrix f f
  let C := A.submatrix f g
  let D := A.submatrix g g
  let e := fun q => s(Sum.elim f g (x q), Sum.elim f g (y q))
  let u := fun q => (rows (.inl q)).val.1
  let v := fun q => (rows (.inl q)).val.2
  let s := Fintype.card W - 1
  let F := tutteIntegerPolynomialMap V
  have hmJ : J.map F = B.submatrix f f := by
    ext1 i j
    exact congrFun (congrFun (integerTutteMatrix_map G) (f i)) (f j)
  have hmC : C.map F = B.submatrix f g := by
    ext1 i j
    exact congrFun (congrFun (integerTutteMatrix_map G) (f i)) (g j)
  have hmD : D.map F = B.submatrix g g := by
    ext1 i j
    exact congrFun (congrFun (integerTutteMatrix_map G) (g i)) (g j)
  have hdetMap : F J.det = (B.submatrix f f).det := by
    rw [F.map_det]
    change (J.map F).det = _
    rw [hmJ]
  have hD : J.det ≠ 0 := by
    intro hz
    exact hn (hdetMap.symm.trans ((by rw [hz, map_zero])))
  obtain ⟨p,hp⟩ := cleared_generic_tutte_jacobian rows G f g hf x y hadj horder hn
  let Δ := ((derivativeColumns (K := ℚ) (fun q => tutteLogDerivation (e q))
    (principalSchur B f g)).submatrix (rows ∘ Sum.inl) id).det
  have hp' : F p = (B.submatrix f f).det^s * Δ := hp
  have hnum := integerJacobianNumerator_eq (K := ℚ) F tutteLogDerivation
    (fun q p => (tutteLogDerivation_apply_integerPolynomial q p).symm)
    J C D u v e (by rwa [hmJ])
  rw [hmJ, hmC, hmD] at hnum
  change F (integerJacobianNumerator J C D u v e) = (B.submatrix f f).det^(2*Fintype.card P) * Δ at hnum
  have hpoly : J.det^(2*Fintype.card P)*p = J.det^s*integerJacobianNumerator J C D u v e := by
    apply tutteIntegerPolynomialMap_injective V
    change F _ = F _
    simp only [map_mul, map_pow, hdetMap, hp', hnum]
    ring
  refine ⟨p,hp,hpoly,?_,?_⟩
  · intro a
    let w := incidenceWeight a
    let ia := fun i => if f i = a then 1 else 0
    let ib := fun i => if g i = a then 1 else 0
    exact certificate_isWeightedHomogeneous w hD
      (det_isWeightedHomogeneous w ia ia J (fun i j => integer_tutte_incidence G (f i) (f j) a))
      (numerator_isWeightedHomogeneous w ia ib J C D u v e
        (fun i j => integer_tutte_incidence G (f i) (f j) a)
        (fun i j => integer_tutte_incidence G (f i) (g j) a)
        (fun i j => integer_tutte_incidence G (g i) (g j) a)) hpoly
  · intro a b hab β hβ
    let w : Sym2 V → ℕ := Pi.single s(a,b) 1
    have hz (x y : V) : (A x y).IsWeightedHomogeneous w 0 := integer_tutte_missing_edge G x y a b hab
    have hj : J.det.IsWeightedHomogeneous w 0 := by
      simpa using det_isWeightedHomogeneous w (fun _ : I => 0) (fun _ => 0) J
        (fun i j => by
          change (A (f i) (f j)).IsWeightedHomogeneous w 0
          exact hz (f i) (f j))
    have hn' : (integerJacobianNumerator J C D u v e).IsWeightedHomogeneous w 0 := by
      simpa using numerator_isWeightedHomogeneous w (fun _ : I => 0) (fun _ : W => 0)
        J C D u v e
        (fun i j => by
          change (A (f i) (f j)).IsWeightedHomogeneous w 0
          exact hz (f i) (f j))
        (fun i j => by
          change (A (f i) (g j)).IsWeightedHomogeneous w 0
          exact hz (f i) (g j))
        (fun i j => by
          change (A (g i) (g j)).IsWeightedHomogeneous w 0
          exact hz (g i) (g j))
    have hcert := certificate_isWeightedHomogeneous w hD hj (a := 0) (b := 0) (by simpa using hn') hpoly
    have hdegree := hcert (MvPolynomial.mem_support_iff.mp hβ)
    simpa [w, Finsupp.weight_single_one_apply] using hdegree

end Certificate
end MMN.RandomizedQuartic
