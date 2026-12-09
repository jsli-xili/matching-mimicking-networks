/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.ReductionLoop
import Mathlib.Tactic

/-!
# Progress under edge addition and contraction
-/

namespace MMN.RandomizedQuartic

/-- A potential decreasing under vertex removal or safe edge addition.
`cap` bounds the number of oriented edges throughout the reduction. -/
def reductionPotential (cap vertices edges : ℕ) : ℕ :=
  vertices*(cap+1)+(cap-edges)

theorem reductionPotential_decreases_with_edge_addition (cap vertices edges edges' : ℕ)
    (h : edges < edges') (hc : edges' ≤ cap) :
    reductionPotential cap vertices edges' < reductionPotential cap vertices edges := by
  unfold reductionPotential
  omega

theorem reductionPotential_decreases_with_vertex_removal (cap vertices vertices' edges edges' : ℕ)
    (h : vertices' < vertices) :
    reductionPotential cap vertices' edges' < reductionPotential cap vertices edges := by
  have hmul := Nat.mul_le_mul_right (cap+1) (show vertices'+1 ≤ vertices by omega)
  rw [Nat.add_mul,one_mul] at hmul
  unfold reductionPotential
  omega

theorem reductionPotential_initial_bound (N vertices edges : ℕ) (hv : vertices ≤ N) :
    reductionPotential (N*N) vertices edges < (N+1)*(N*N+1) := by
  have hm := Nat.mul_le_mul_right (N*N+1) hv
  have he : (N+1)*(N*N+1) = N*(N*N+1)+(N*N+1) := by ring
  unfold reductionPotential
  rw [he]
  omega

end MMN.RandomizedQuartic
