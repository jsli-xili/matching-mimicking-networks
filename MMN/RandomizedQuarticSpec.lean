/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.Definitions
import MMN.Basic

/-! # Randomized matching-mimicking networks

The error probability is measured by counting unsuccessful uniform bit tapes.
-/

namespace MMN
namespace RandomizedQuartic

/-- Same labeled terminals, arbitrary finite internal order, or explicit failure. -/
abbrev Output (k : ℕ) := Option (Σ m : ℕ, SimpleGraph (Vertex k m))

/-- Improved explicit bound, using terminal twisting; zero terminals handled separately. -/
def outputBound (k : ℕ) : ℕ :=
  if k = 0 then 1 else 2*k + 2*k.choose 2*(2*k*(k-2)+k.choose 2)

def Good {k n : ℕ} (G : SimpleGraph (Vertex k n)) : Output k → Prop
  | none => False
  | some H => Equivalent G H.2 ∧ k+H.1 ≤ outputBound k

/-- Every run uses a finite tape of independent uniform bits. A single tape
determines one output graph whose correctness covers all terminal states. -/
abbrev Seed (bits : ℕ) := Fin bits → Bool

noncomputable def badSeeds {k n bits : ℕ} (G : SimpleGraph (Vertex k n))
    (run : Seed bits → Output k) : Finset (Seed bits) := by
  classical
  exact Finset.univ.filter (fun s => ¬ Good G (run s))

/-- Exact counting form of Pr[failure or wrong result] ≤ 2^(-b). -/
def CorrectWithError {k n bits : ℕ} (G : SimpleGraph (Vertex k n))
    (b : ℕ) (run : Seed bits → Output k) : Prop :=
  (badSeeds G run).card * 2^b ≤ Fintype.card (Seed bits)

/-- A budget function is polynomial in the total input order and error bits. -/
def PolynomialBudget (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ C D : ℕ, ∀ N b, cost N b ≤ C*(N+b+1)^D

end RandomizedQuartic
end MMN
