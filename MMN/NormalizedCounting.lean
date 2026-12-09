/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.CloneAll

/-!
# Counting internal matched pairs

Combine the common clone residual with the bound on the repairers of a single state.
-/

set_option maxHeartbeats 4000000

namespace MMN
open Matrix
open scoped Classical BigOperators

/-- Determinant nonvanishing is independent of the choice of decidable equality. -/
private theorem det_nonzero_transport {I F : Type*} [Fintype I] [CommRing F]
    {d d' : DecidableEq I} {M : Matrix I I F}
    (h : @Matrix.det I d _ F _ M ≠ 0) :
    @Matrix.det I d' _ F _ M ≠ 0 := by
  have hd : d = d' := by
    funext i j
    exact Subsingleton.elim _ _
  cases hd
  exact h

/-- Compare two filter cardinalities using implication between their
    predicates, independently of the chosen decidability instances. -/
private theorem filter_card_le_of_imp {P : Type*} [Fintype P]
    {q r : P → Prop} {dq : DecidablePred q} {dr : DecidablePred r}
    (h : ∀ x, q x → r x) :
    (@Finset.filter P q dq Finset.univ).card ≤
      (@Finset.filter P r dr Finset.univ).card := by
  letI := dq
  letI := dr
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩

/-- Indices of internal matched pairs whose bypass repairs the terminal state. -/
noncomputable def bypassRepairSet {k n p : ℕ} (G : SimpleGraph (Vertex k n))
    (e : Fin p × Bool ≃ Fin n) (X : Finset (Fin k)) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun f =>
    MatchingOn (bypass G (.inr (e (f,false))) (.inr (e (f,true))))
      (retained X ∩ away (.inr (e (f,false))) (.inr (e (f,true))))

/-- Upper bound on the number of internal matched pairs that repair an infeasible state. -/
def BypassRepairBound : Prop :=
  ∀ (k n p : ℕ) (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n),
    0 < k → IsExtremal G →
    (∀ f, G.Adj (.inr (e (f,false))) (.inr (e (f,true)))) →
    ∀ X : Finset (Fin k), ¬ Feasible G X → Even X.card →
      (bypassRepairSet G e X).card ≤ repairBound k

/-- Every nonzero bordered principal minor of a skew matrix has even order,
    hence its original terminal set has even size. -/
theorem even_state_of_border {F W P : Type*} [Field F] [Fintype W] [LinearOrder W]
    (A : Matrix (W ⊕ (P × Bool)) (W ⊕ (P × Bool)) F)
    (hA : A.transpose = -A) (h2 : (2 : F) ≠ 0) (X : Finset W) (p : P)
    (h : (A.submatrix (borderIndex X p) (borderIndex X p)).det ≠ 0) : Even X.card := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hc : Odd (Fintype.card (X ⊕ Bool)) := by
    simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool]
    obtain ⟨r,hr⟩ := ho
    exact ⟨r+1,by omega⟩
  apply h
  apply det_eq_zero_of_odd_skew _ h2 hc
  ext i j
  exact congrFun (congrFun hA (borderIndex X p i)) (borderIndex X p j)

/-- If a finite state has even size, removing any one of its members leaves
    an odd-dimensional principal submatrix. -/
theorem odd_state_delete {W : Type*} [Fintype W] [DecidableEq W]
    (X : Finset W) (hX : Even X.card) (i : X) : Odd (Fintype.card {j : X // j ≠ i}) := by
  classical
  have hc : Fintype.card {j : X // j ≠ i} = X.card - 1 := by
    rw [Fintype.card_subtype_compl (fun j : X => j = i), Fintype.card_subtype_eq,
      Fintype.card_coe]
  have hp : 0 < X.card := Finset.card_pos.mpr ⟨i.val,i.property⟩
  rw [hc]
  obtain ⟨r,hr⟩ := hX
  exact ⟨r-1,by omega⟩

/-- A stored family of clone witnesses suffices for the repair rank bound. -/
theorem pairing_le_of_witnesses {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hnorm : Feasible G ∅)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (states : Finset (Finset (Fin k)))
    (hwitness : ∀ f : Fin p, ∃ X ∈ states, ¬ Feasible G X ∧
      MatchingOn (clonePair G (.inr (e (f,false))) (.inr (e (f,true))))
        (cloneState (retained (n := n) X)))
    (hrows : ∀ X ∈ states, ¬ Feasible G X → Even X.card → (bypassRepairSet G e X).card ≤ repairBound k) :
    p ≤ k.choose 2 * repairBound k := by
  classical
  let u (f : Fin p) : Vertex k n := .inr (e (f,false))
  let v (f : Fin p) : Vertex k n := .inr (e (f,true))
  let A := cloneResidual G u v
  obtain ⟨hA,hstate,hcopy⟩ := cloneResidual_state_iff G u v hnorm
  let bad (X : Finset (Fin k)) := X ∈ states ∧ ¬ Feasible G X ∧ Even X.card
  have h2 : (2 : TutteField (CloneAmbient k n (Fin p))) ≠ 0 := by norm_num
  have hb (X : Finset (Fin k)) (hx : bad X) :
      (A.submatrix (terminalIndex X) (terminalIndex X)).det = 0 := by
    by_contra h
    exact hx.2.1 ((hstate X).mp h)
  have ho (X : Finset (Fin k)) (hx : bad X) (i : X) := odd_state_delete X hx.2.2 i
  have hsparse (X : Finset (Fin k)) :
      (Finset.univ.filter (fun f : Fin p => bad X ∧
        (A.submatrix (borderIndex X f) (borderIndex X f)).det ≠ 0)).card ≤ repairBound k := by
    by_cases hx : bad X
    · have hsub : (Finset.univ.filter (fun f : Fin p => bad X ∧
            (A.submatrix (borderIndex X f) (borderIndex X f)).det ≠ 0)) ⊆ bypassRepairSet G e X := by
        intro f hf
        have hh := (Finset.mem_filter.mp hf).2.2
        have hmatch := (hcopy X f).mp hh
        have hproj := matchingOn_clone_to_bypass (hedge f).ne
          (show u f ∈ retained X from trivial) (show v f ∈ retained X from trivial) hmatch
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hproj⟩
      exact (Finset.card_le_card hsub).trans (hrows X hx.1 hx.2.1 hx.2.2)
    · simp [hx]
  have hcols (f : Fin p) : ∃ X, bad X ∧
      (A.submatrix (borderIndex X f) (borderIndex X f)).det ≠ 0 := by
    obtain ⟨X,hmem,hbad,hgood⟩ := hwitness f
    have hd := (hcopy X f).mpr hgood
    exact ⟨X,⟨hmem,hbad,even_state_of_border A hA h2 X f hd⟩,hd⟩
  have hp : p ≤ k.choose 2 * repairBound k := by
    have hc := uniform_repair_count A hA h2 bad hb ho (repairBound k)
      (fun X => by
        refine Nat.le_trans ?_ (hsparse X)
        apply filter_card_le_of_imp
        intro f hf
        exact ⟨hf.1, det_nonzero_transport hf.2⟩)
      (fun f => by
        obtain ⟨X, hx, hd⟩ := hcols f
        exact ⟨X, hx, det_nonzero_transport hd⟩)
    simpa only [Fintype.card_fin] using hc
  exact hp

/-- Specialization in which the repair bound holds for every stored infeasible state. -/
theorem pairing_le_of_stored_witnesses {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hnorm : Feasible G ∅)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (states : Finset (Finset (Fin k)))
    (hwitness : ∀ f : Fin p, ∃ X ∈ states, ¬ Feasible G X ∧
      MatchingOn (clonePair G (.inr (e (f,false))) (.inr (e (f,true))))
        (cloneState (retained (n := n) X)))
    (hrows : ∀ X ∈ states, ¬ Feasible G X → (bypassRepairSet G e X).card ≤ repairBound k) :
    p ≤ k.choose 2 * repairBound k :=
  pairing_le_of_witnesses G e hnorm hedge states hwitness (fun X hX hbad _ => hrows X hX hbad)

/-- If the pairing exceeds the counting bound, some stored witness state has more than
    `repairBound k` bypass repairers. -/
theorem exists_many_repairs_of_stored_witnesses {k n p : ℕ}
    (G : SimpleGraph (Vertex k n)) (e : Fin p × Bool ≃ Fin n)
    (hnorm : Feasible G ∅)
    (hedge : ∀ j, G.Adj (.inr (e (j,false))) (.inr (e (j,true))))
    (states : Finset (Finset (Fin k)))
    (hwitness : ∀ f : Fin p, ∃ X ∈ states, ¬ Feasible G X ∧
      MatchingOn (clonePair G (.inr (e (f,false))) (.inr (e (f,true))))
        (cloneState (retained (n := n) X)))
    (hlarge : k.choose 2 * repairBound k < p) :
    ∃ X ∈ states, ¬ Feasible G X ∧ repairBound k < (bypassRepairSet G e X).card := by
  classical
  by_contra hn
  push Not at hn
  exact (not_lt_of_ge (pairing_le_of_stored_witnesses G e hnorm hedge states hwitness
    (fun X hX hbad => hn X hX hbad))) hlarge

/-- Derive the normalized vertex bound from the bypass repair bound and the algebraic rank estimate. -/
theorem normalized_count_of_bypass_bound (hB : BypassRepairBound)
    {k n : ℕ} (G : SimpleGraph (Vertex k n)) (hk : 0 < k)
    (hnorm : Feasible G ∅) (hext : IsExtremal G) :
    n ≤ 2 * k.choose 2 * repairBound k := by
  classical
  obtain ⟨p,e,hn,hedge⟩ := exists_internal_pairing G hnorm
  have hp : p ≤ k.choose 2 * repairBound k := by
    apply pairing_le_of_witnesses G e hnorm hedge Finset.univ
    · intro f
      obtain ⟨X,hbad,hgood⟩ := extremal_clone_witness hext (e (f,false)) (e (f,true)) (hedge f)
      exact ⟨X,Finset.mem_univ _,hbad,hgood⟩
    · intro X _ hbad heven
      exact hB k n p G e hk hext hedge X hbad heven
  rw [hn,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 hp

/-- Derive the main theorem from the bypass repair bound. -/
theorem mmn_of_bypass_bound (hB : BypassRepairBound) : MMNStatement := by
  apply mmnStatement_of_normalized
  intro k n G hk hG
  obtain ⟨m,H,hH,hE⟩ := exists_extremal G
  exact ⟨m,H,hH,Nat.add_le_add_left
    (normalized_count_of_bypass_bound hB H hk ((hH ∅).mp hG) hE) k⟩

end MMN
