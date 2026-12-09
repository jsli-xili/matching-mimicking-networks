/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.IsolationSampling
import MMN.ProfileCutCertificate
import Mathlib.Data.Fintype.BigOperators

/-! # Independent isolation trials

A successful perturbation check is used as soon as it occurs. To bound
failure, protect the multiplier queries of every trial and require at
least one isolated weight assignment. No test of a symbolic support is
performed by the executable procedure.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

section Counting
variable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]

/-- The suffix bad set may depend on the independently sampled prefix. -/
noncomputable def dependentBad (bad : A → Finset B) : Finset (A × B) := by
  classical
  exact Finset.univ.filter fun u => u.2 ∈ bad u.1

theorem dependentBad_scaled (bad : A → Finset B) (d c : ℕ) (hd : 0 < d)
    (h : ∀ a, (bad a).card*d ≤ c*Fintype.card B) :
    (dependentBad bad).card*d ≤ c*Fintype.card (A × B) := by
  classical
  let p := c*Fintype.card B/d
  have hlocal (a : A) (_ : a ∈ (Finset.univ : Finset A)) : (bad a).card ≤ p :=
    (Nat.le_div_iff_mul_le hd).mpr (h a)
  have hs : dependentBad bad ⊆
      (Finset.univ : Finset A).biUnion (fun a => ({a} : Finset A) ×ˢ bad a) := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨u.1,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _,(Finset.mem_filter.mp hu).2⟩⟩
  have hc := (Finset.card_le_card hs).trans
    (adaptive_suffix_count (Finset.univ : Finset A) bad p hlocal)
  calc
    _ ≤ (Fintype.card A*p)*d := Nat.mul_le_mul_right _ (by simpa using hc)
    _ = Fintype.card A*(p*d) := by ring
    _ ≤ Fintype.card A*(c*Fintype.card B) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by rw [Fintype.card_prod]; ring

/-- A bad prefix is charged in full; otherwise only the conditional bad
suffixes are charged. The numerator bounds share the same denominator. -/
theorem dependentBad_of_good_prefix (prior : Finset A) (bad : A → Finset B)
    (d c₁ c₂ : ℕ) (hd : 0 < d)
    (hprior : prior.card*d ≤ c₁*Fintype.card A)
    (h : ∀ a, a ∉ prior → (bad a).card*d ≤ c₂*Fintype.card B) :
    (dependentBad bad).card*d ≤ (c₁+c₂)*Fintype.card (A × B) := by
  classical
  let p := c₂*Fintype.card B/d
  let U : Finset A := Finset.univ
  let V : Finset B := Finset.univ
  let cover := (prior ×ˢ V) ∪ ((U \ prior).biUnion fun a => ({a} : Finset A) ×ˢ bad a)
  have hs : dependentBad bad ⊆ cover := by
    intro u hu
    by_cases ha : u.1 ∈ prior
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨u.1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,(Finset.mem_filter.mp hu).2⟩⟩
  have hlocal (a : A) (ha : a ∈ U \ prior) : (bad a).card ≤ p :=
    (Nat.le_div_iff_mul_le hd).mpr (h a (Finset.mem_sdiff.mp ha).2)
  have hc : (dependentBad bad).card ≤ prior.card*Fintype.card B+Fintype.card A*p := by
    exact (Finset.card_le_card hs).trans (by
      simpa [U,V,cover] using adaptive_extend_count U prior V bad p hlocal)
  calc
    _ ≤ (prior.card*Fintype.card B+Fintype.card A*p)*d := Nat.mul_le_mul_right _ hc
    _ = (prior.card*d)*Fintype.card B+Fintype.card A*(p*d) := by ring
    _ ≤ (c₁*Fintype.card A)*Fintype.card B+Fintype.card A*(c₂*Fintype.card B) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hprior)
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ = _ := by rw [Fintype.card_prod]; ring

/-- Rescale a zero-count estimate to a requested error denominator. -/
theorem count_of_box {bad total degree width d : ℕ}
    (h : bad*2^width ≤ degree*total) (hd : degree*d ≤ 2^width) : bad*d ≤ total := by
  apply (Nat.mul_le_mul_right_iff (show 0 < 2^width by positivity)).mp
  calc
    _ = (bad*2^width)*d := by ring
    _ ≤ (degree*total)*d := Nat.mul_le_mul_right _ h
    _ = total*(degree*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd

noncomputable def anyTrialBad (L : ℕ) (bad : Finset Ω) : Finset (Fin L → Ω) := by
  classical
  exact Finset.univ.filter fun u => ∃ i, u i ∈ bad

noncomputable def allTrialsBad (L : ℕ) (bad : Finset Ω) : Finset (Fin L → Ω) := by
  classical
  exact Fintype.piFinset fun _ => bad

@[simp] theorem allTrialsBad_card (L : ℕ) (bad : Finset Ω) :
    (allTrialsBad L bad).card = bad.card^L := by
  classical
  exact Fintype.card_piFinset_const bad L

/-- Counting one bad coordinate by splitting it off from the remaining
independent coordinates, followed by a union bound. -/
theorem anyTrialBad_scaled [Nonempty Ω] (L : ℕ) (bad : Finset Ω) (d : ℕ)
    (h : L*bad.card*d ≤ Fintype.card Ω) :
    (anyTrialBad L bad).card*d ≤ Fintype.card (Fin L → Ω) := by
  classical
  let T (i : Fin L) := (Finset.univ : Finset (Fin L → Ω)).filter fun u => u i ∈ bad
  let C := Fintype.card (Fin L → Ω)
  let M := Fintype.card Ω
  have hcoord (i : Fin L) : (T i).card*M ≤ bad.card*C := by
    let e := Equiv.funSplitAt i Ω
    have hs : T i ⊆ (bad ×ˢ (Finset.univ : Finset ({j : Fin L // j ≠ i} → Ω))).map
        e.symm.toEmbedding := by
      intro u hu
      apply Finset.mem_map.mpr
      refine ⟨e u,?_,e.symm_apply_apply u⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).2,Finset.mem_univ _⟩
    have he : C = M*Fintype.card ({j : Fin L // j ≠ i} → Ω) := by
      exact (Fintype.card_congr e).trans (Fintype.card_prod Ω ({j : Fin L // j ≠ i} → Ω))
    calc
      _ ≤ (bad.card*Fintype.card ({j : Fin L // j ≠ i} → Ω))*M :=
        Nat.mul_le_mul_right _ (by simpa using Finset.card_le_card hs)
      _ = _ := by rw [he]; ring
  have hs : anyTrialBad L bad ⊆ Finset.univ.biUnion T := by
    intro u hu
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hu : (anyTrialBad L bad).card*M ≤ L*bad.card*C := by
    calc
      _ ≤ (∑ i : Fin L, (T i).card)*M :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
      _ = ∑ i : Fin L, (T i).card*M := by rw [Finset.sum_mul]
      _ ≤ ∑ _i : Fin L, bad.card*C := Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp <;> ring
  apply (Nat.mul_le_mul_right_iff (show 0 < M from Fintype.card_pos)).mp
  calc
    _ = ((anyTrialBad L bad).card*M)*d := by ring
    _ ≤ (L*bad.card*C)*d := Nat.mul_le_mul_right _ hu
    _ = C*(L*bad.card*d) := by ring
    _ ≤ C*M := Nat.mul_le_mul_left _ h

/-- If each trial has failure probability at most one half, the event that
all trials fail has probability at most `2^(-L)`. -/
theorem allTrialsBad_scaled (L b : ℕ) (bad : Finset Ω)
    (h : bad.card*2 ≤ Fintype.card Ω) (hb : b ≤ L) :
    (allTrialsBad L bad).card*2^b ≤ Fintype.card (Fin L → Ω) := by
  classical
  rw [allTrialsBad_card,Fintype.card_pi_const]
  calc
    _ ≤ bad.card^L*2^L := Nat.mul_le_mul_left _ (by gcongr)
    _ = (bad.card*2)^L := by rw [mul_pow]
    _ ≤ Fintype.card Ω^L := by gcongr

end Counting

variable {k n : ℕ}

abbrev IsolationTrial (k n weightWidth multiplierWidth : ℕ) :=
  Seed ((k+n)*(k+n)*weightWidth) × Seed ((k+n)*(k+n)*multiplierWidth)

/-- A trial is evaluated using the integer routines; the selected tape is
returned so the same certificate can be passed to the reduction. -/
def trialRecovery (G : EdgeListGraph k n) (P : CertificateProfile G) (a c : ℕ)
    (u : IsolationTrial k n a c) : Option (EdgeLabel k n → ℕ) :=
  recoverProfile G P (drawIsolationWeights k n a u.1) (drawEdges k n c u.2) (2^c)

def firstRecovered {Ω A : Type*} (recover : Ω → Option A) :
    (L : ℕ) → (Fin L → Ω) → Option Ω
  | 0, _ => none
  | L+1, draws =>
    match firstRecovered recover L (Fin.init draws) with
    | some u => some u
    | none =>
      match recover (draws (Fin.last L)) with
      | some _ => some (draws (Fin.last L))
      | none => none

theorem firstRecovered_some {Ω A : Type*} (recover : Ω → Option A) (L : ℕ)
    (draws : Fin L → Ω) (u : Ω) (h : firstRecovered recover L draws = some u) :
    ∃ i : Fin L, draws i = u ∧ ∃ f, recover u = some f := by
  induction L with
  | zero => simp [firstRecovered] at h
  | succ L ih =>
    cases hp : firstRecovered recover L (Fin.init draws) with
    | some v =>
      have he : v = u := by simpa [firstRecovered,hp] using h
      subst v
      obtain ⟨i,hi,hf⟩ := ih (Fin.init draws) hp
      exact ⟨i.castSucc,hi,hf⟩
    | none =>
      cases hf : recover (draws (Fin.last L)) with
      | none => simp [firstRecovered,hp,hf] at h
      | some f =>
        have he : draws (Fin.last L) = u := by simpa [firstRecovered,hp,hf] using h
        exact ⟨Fin.last L,he,f,by simpa only [he] using hf⟩

theorem firstRecovered_exists {Ω A : Type*} (recover : Ω → Option A) (L : ℕ)
    (draws : Fin L → Ω) (h : ∃ i f, recover (draws i) = some f) :
    ∃ u, firstRecovered recover L draws = some u := by
  induction L with
  | zero => obtain ⟨i,_,_⟩ := h; exact Fin.elim0 i
  | succ L ih =>
    cases hp : firstRecovered recover L (Fin.init draws) with
    | some u => exact ⟨u,by simp [firstRecovered,hp]⟩
    | none =>
      obtain ⟨i,f,hf⟩ := h
      refine Fin.lastCases (motive := fun j => recover (draws j) = some f →
        ∃ u, firstRecovered recover (L+1) draws = some u) ?_ (fun j => ?_) i hf
      · intro hlast
        exact ⟨draws (Fin.last L),by simp [firstRecovered,hp,hlast]⟩
      · intro hj
        obtain ⟨u,hu⟩ := ih (Fin.init draws) ⟨j,f,hj⟩
        rw [hp] at hu
        cases hu

noncomputable def trialMultiplierBad (G : EdgeListGraph k n) (P : CertificateProfile G)
    (a c : ℕ) : Finset (IsolationTrial k n a c) :=
  dependentBad fun w => queryFailureDraws G P (drawIsolationWeights k n a w) c

noncomputable def trialIsolationBad (Q : MvPolynomial (EdgeLabel k n) ℤ) (a c : ℕ) :
    Finset (IsolationTrial k n a c) := by
  classical
  exact isolationFailureDraws Q a ×ˢ Finset.univ

/-- A finite cover of all recovery failures, including false-positive
perturbation checks caused by incorrect multiplier queries. -/
noncomputable def retryBad (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (a c L : ℕ) :
    Finset (Fin L → IsolationTrial k n a c) := by
  classical
  exact anyTrialBad L (trialMultiplierBad G P a c) ∪ allTrialsBad L (trialIsolationBad Q a c)

noncomputable def queryDegreeBound (k n r : ℕ) : ℕ :=
  (1+2*Fintype.card (EdgeLabel k n))*(n+r*(2*n+1))

/-- The two sources of error have different size requirements: the weight
box depends only on the exponent cap, whereas the multiplier box also
absorbs the retry count and the desired error. -/
theorem retryBad_bound (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (a c L b s : ℕ)
    (hQ : Q ≠ 0) (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0)
    (hs : ∀ x ∈ Q.support, ∀ e, x e ≤ s)
    (ha : ((k+n)*(k+n))*s*2 ≤ 2^a) (hL : b+1 ≤ L)
    (hc : L*queryDegreeBound k n P.size*2^(b+1) ≤ 2^c) :
    (retryBad G P Q a c L).card*2^b ≤ Fintype.card (Fin L → IsolationTrial k n a c) := by
  classical
  let Ω := IsolationTrial k n a c
  let M := Fintype.card Ω
  let d := queryDegreeBound k n P.size
  let I := trialIsolationBad Q a c
  let J := trialMultiplierBad G P a c
  have hI : I.card*2 ≤ M := by
    have hi := isolationFailureDraws_bound Q a s hQ hs
    have hsmall : (isolationFailureDraws Q a).card*2 ≤ Fintype.card (Seed ((k+n)*(k+n)*a)) := by
      apply (Nat.mul_le_mul_right_iff (show 0 < 2^a by positivity)).mp
      calc
        _ = ((isolationFailureDraws Q a).card*2^a)*2 := by ring
        _ ≤ (Fintype.card (Seed ((k+n)*(k+n)*a))*(((k+n)*(k+n))*s))*2 :=
          Nat.mul_le_mul_right _ hi
        _ = Fintype.card (Seed ((k+n)*(k+n)*a))*(((k+n)*(k+n))*s*2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ha
    unfold I trialIsolationBad M Ω IsolationTrial
    rw [Finset.card_product,Fintype.card_prod,Finset.card_univ]
    calc
      _ = ((isolationFailureDraws Q a).card*2)*Fintype.card (Seed ((k+n)*(k+n)*c)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hsmall
  have hJ : J.card*2^c ≤ d*M := by
    apply dependentBad_scaled _ _ _ (by positivity)
    intro w
    exact queryFailureDraws_bound G P _ c hD hP
  have hbudget : L*J.card*2^(b+1) ≤ M := by
    apply (Nat.mul_le_mul_right_iff (show 0 < 2^c by positivity)).mp
    calc
      _ = (J.card*2^c)*(L*2^(b+1)) := by ring
      _ ≤ (d*M)*(L*2^(b+1)) := Nat.mul_le_mul_right _ hJ
      _ = M*(L*d*2^(b+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hAny := anyTrialBad_scaled L J (2^(b+1)) hbudget
  have hAll := allTrialsBad_scaled L (b+1) I hI hL
  have hsum : (retryBad G P Q a c L).card*2^(b+1) ≤
      2*Fintype.card (Fin L → Ω) := by
    calc
      _ ≤ ((anyTrialBad L J).card+(allTrialsBad L I).card)*2^(b+1) :=
        Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ ≤ Fintype.card (Fin L → Ω)+Fintype.card (Fin L → Ω) := by
        rw [add_mul]
        exact Nat.add_le_add hAny hAll
      _ = _ := by ring
  apply (Nat.mul_le_mul_right_iff (show 0 < 2 by decide)).mp
  simpa only [pow_succ,← Nat.mul_assoc,Nat.mul_comm 2 (Fintype.card (Fin L → Ω))] using hsum

/-- On the complement of the cover, an actual trial is selected and its
queries are correct, regardless of which trial was the first to succeed. -/
theorem firstRecovered_profile_good (G : EdgeListGraph k n) (P : CertificateProfile G)
    (Q : MvPolynomial (EdgeLabel k n) ℤ) (a c L : ℕ)
    (draws : Fin L → IsolationTrial k n a c)
    (hQ : Q ≠ 0) (hD : profileDenominator G ≠ 0) (hP : profilePolynomial G P ≠ 0)
    (hid : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P)
    (hs : ∀ x ∈ Q.support, ∀ e, x e ≤ profileExponentBound k P.size)
    (hgood : draws ∉ retryBad G P Q a c L) :
    ∃ u f, firstRecovered (trialRecovery G P a c) L draws = some u ∧
      recoverProfile G P (drawIsolationWeights k n a u.1) (drawEdges k n c u.2) (2^c) = some f ∧
      ProfileQueriesGood G P (drawIsolationWeights k n a u.1) (drawEdges k n c u.2) := by
  classical
  have hqueries (i : Fin L) : ProfileQueriesGood G P (drawIsolationWeights k n a (draws i).1)
      (drawEdges k n c (draws i).2) := by
    by_contra hn
    apply hgood
    apply Finset.mem_union_left
    simp only [anyTrialBad, trialMultiplierBad, dependentBad, queryFailureDraws, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hn⟩
  have hisol : ∃ i : Fin L, IsolatedSupport Q (drawIsolationWeights k n a (draws i).1) := by
    by_contra! h
    apply hgood
    apply Finset.mem_union_right
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i⟩,Finset.mem_univ _⟩
  obtain ⟨i,x,hx,hu⟩ := hisol
  have hr : trialRecovery G P a c (draws i) = some (fun e => x e) :=
    recoverProfile_of_isolated G P Q _ (drawIsolationWeights_pos _ _ _ _) _ _ (Nat.pow_pos (by decide))
      (drawEdges_abs_le _ _ _ _) hQ hD hP hid (hqueries i) x hx hu hs
  obtain ⟨u,hrun⟩ := firstRecovered_exists (trialRecovery G P a c) L draws ⟨i,_,hr⟩
  obtain ⟨j,hj,f,hf⟩ := firstRecovered_some (trialRecovery G P a c) L draws u hrun
  refine ⟨u,f,hrun,hf,?_⟩
  simpa only [hj] using hqueries j

end MMN.RandomizedQuartic
