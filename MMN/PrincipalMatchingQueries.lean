/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.DeterminantWeightQuery
import MMN.CompressionBridge
import MMN.MatchingExtraction
import MMN.RandomizedQuarticPolynomial
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # Principal matching queries

A single assignment to the ambient edge variables is reused for all queried
induced graphs. The simultaneous family is proof-only.
-/
namespace MMN.RandomizedQuartic
open scoped BigOperators Matrix
open Matrix
variable {V : Type*} [LinearOrder V] [Fintype V] [Fintype (Sym2 V)]

/-- Enumerate an active set in its existing order. -/
def activeEmbedding (S : Finset V) : Fin S.card ↪ V :=
  (S.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))

theorem activeEmbedding_range (S : Finset V) :
    Set.range (activeEmbedding S) = (S : Set V) := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ((S.orderIsoOfFin rfl) i).prop
  · intro hv
    obtain ⟨i,hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨v,hv⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- Store the usual Tutte sign with the ambient edge label. -/
def principalSignedLabels (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Matrix (Fin S.card) (Fin S.card) (VariableEntry (Sym2 V)) := fun i j =>
  let u := activeEmbedding S i
  let v := activeEmbedding S j
  if G.Adj u v then some (decide (u < v),s(u,v)) else none

noncomputable def principalIntegerDet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    MvPolynomial (Sym2 V) ℤ := (signedVariableMatrix (principalSignedLabels G S)).det

theorem principalSigned_map (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (signedVariableMatrix (principalSignedLabels G S)).map (MvPolynomial.map (Int.castRingHom ℚ)) =
      (tutteMatrix G).submatrix (activeEmbedding S) (activeEmbedding S) := by
  ext1 i j
  let u := activeEmbedding S i
  let v := activeEmbedding S j
  change MvPolynomial.map (Int.castRingHom ℚ)
    (signedVariableMatrix (principalSignedLabels G S) i j) = tutteMatrix G u v
  by_cases ha : G.Adj u v <;> by_cases hlt : u < v <;>
    simp [principalSignedLabels,signedVariableMatrix,tutteMatrix,u,v,ha,hlt]

theorem principalIntegerDet_nonzero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    principalIntegerDet G S ≠ 0 ↔ MatchingOn G (S : Set V) := by
  let f := MvPolynomial.map (σ := Sym2 V) (Int.castRingHom ℚ)
  let g := algebraMap (MvPolynomial (Sym2 V) ℚ) (TutteField V)
  have hf : Function.Injective f := MvPolynomial.map_injective _ Int.cast_injective
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have h : g (f (principalIntegerDet G S)) =
      ((genericTutteMatrix G).submatrix (activeEmbedding S) (activeEmbedding S)).det := by
    unfold principalIntegerDet
    rw [f.map_det]
    change g ((signedVariableMatrix (principalSignedLabels G S)).map f).det = _
    rw [principalSigned_map G S,g.map_det]
    rfl
  rw [← activeEmbedding_range S,← genericTutte_range_iff G (activeEmbedding S),← h]
  constructor
  · intro hn hz
    exact hn (hf (hg (by simpa using hz)))
  · intro hn hz
    exact hn (by rw [hz,map_zero,map_zero])

theorem principalIntegerDet_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (principalIntegerDet G S).totalDegree ≤ Fintype.card V :=
  (signedDet_bounds (principalSignedLabels G S)).1.trans (Finset.card_le_univ S)

/-- Actual determinant decision; no access to an expanded polynomial. -/
def principalDecision (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (S : Finset V) : Bool := decide (evaluateSignedDet (principalSignedLabels G S) x ≠ 0)

theorem principalDecision_sound (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (S : Finset V) (h : principalDecision G x S = true) : MatchingOn G (S : Set V) := by
  have hn : MvPolynomial.eval x (principalIntegerDet G S) ≠ 0 := by
    simpa [principalDecision,evaluateSignedDet_eq,principalIntegerDet] using h
  apply (principalIntegerDet_nonzero_iff G S).mp
  intro hz
  exact hn (by rw [hz,map_zero])

def principalGood (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ) : Prop :=
  ∀ S : Finset V, principalIntegerDet G S ≠ 0 → MvPolynomial.eval x (principalIntegerDet G S) ≠ 0

theorem principalDecision_complete (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (hx : principalGood G x) (S : Finset V) :
    principalDecision G x S = true ↔ MatchingOn G (S : Set V) := by
  constructor
  · exact principalDecision_sound G x S
  · intro h
    have he := hx S ((principalIntegerDet_nonzero_iff G S).mpr h)
    simpa [principalDecision,evaluateSignedDet_eq,principalIntegerDet] using he

/-- The product of all nonzero principal determinants has degree at most
`N * 2^N`. The executable routine tests only the requested minors. -/
noncomputable def principalProduct (G : SimpleGraph V) [DecidableRel G.Adj] :
    MvPolynomial (Sym2 V) ℤ := by
  classical
  exact ∏ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => principalIntegerDet G S ≠ 0),
    principalIntegerDet G S

theorem principalProduct_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj] : principalProduct G ≠ 0 := by
  classical
  unfold principalProduct
  exact Finset.prod_ne_zero_iff.mpr (fun S h => (Finset.mem_filter.mp h).2)

theorem principalProduct_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (principalProduct G).totalDegree ≤ Fintype.card V * 2^Fintype.card V := by
  classical
  unfold principalProduct
  let T := (Finset.univ : Finset (Finset V)).filter (fun S => principalIntegerDet G S ≠ 0)
  change (∏ S ∈ T, principalIntegerDet G S).totalDegree ≤ _
  calc
    _ ≤ ∑ S ∈ T, (principalIntegerDet G S).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _S ∈ T, Fintype.card V := Finset.sum_le_sum (fun S _ => principalIntegerDet_degree G S)
    _ = T.card * Fintype.card V := by simp
    _ ≤ 2^Fintype.card V * Fintype.card V := Nat.mul_le_mul_right _ (by
      simpa using Finset.card_le_univ T)
    _ = _ := Nat.mul_comm _ _

theorem principalProduct_good (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℤ)
    (h : MvPolynomial.eval x (principalProduct G) ≠ 0) : principalGood G x := by
  classical
  intro S hS hz
  apply h
  unfold principalProduct
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩) hz

end MMN.RandomizedQuartic
