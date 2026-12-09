/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.NumericCertificate
import MMN.RandomizedQuarticIsolation

/-! # Recovering an isolated certificate

A positive weight assignment and its two perturbations at each coordinate
suffice to recover an exponent vector. The support of the certificate is
used only in the proof, not in the recovery procedure.
-/

namespace MMN.RandomizedQuartic
open scoped BigOperators

section Recovery
variable {E : Type*} [Fintype E] [DecidableEq E]

def plusWeight (s : ℕ) (w : E → ℕ) (i : E) (j : E) : ℕ :=
  (s+1)*w j + if j = i then 1 else 0

def minusWeight (s : ℕ) (w : E → ℕ) (i : E) (j : E) : ℕ :=
  (s+1)*w j - if j = i then 1 else 0

private theorem plus_score (s : ℕ) (w : E → ℕ) (i : E) (a : E →₀ ℕ) :
    monomialWeight (plusWeight s w i) a = (s+1)*monomialWeight w a+a i := by
  unfold monomialWeight plusWeight
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem minus_score (s : ℕ) (w : E → ℕ) (hw : ∀ i, 0 < w i)
    (i : E) (a : E →₀ ℕ) :
    (monomialWeight (minusWeight s w i) a : ℤ) =
      (s+1 : ℤ)*(monomialWeight w a : ℤ)-a i := by
  unfold monomialWeight minusWeight
  have hsub (j : E) : (if j = i then 1 else 0) ≤ (s+1)*w j := by
    have hj := hw j
    have h : w j ≤ (s+1)*w j := by
      simpa using Nat.mul_le_mul_right (w j) (Nat.succ_le_succ (Nat.zero_le s))
    split <;> omega
  rw [Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_mul, Finset.mul_sum]
  have he (j : E) : (((s+1)*w j - if j = i then 1 else 0 : ℕ) : ℤ) =
      (s+1 : ℤ)*(w j : ℤ) - if j = i then 1 else 0 := by
    rw [Nat.cast_sub (hsub j)]
    by_cases hj : j = i <;> simp [hj]
  simp_rw [he, sub_mul, mul_assoc, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The arithmetic check rejects inconsistent perturbation answers. -/
def recoverCoordinate (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ)
    (m : ℕ) (i : E) : Option ℕ :=
  match query (plusWeight s w i) with
  | none => none
  | some u =>
    match query (minusWeight s w i) with
    | none => none
    | some v =>
      let base := (s+1)*m
      if base ≤ u ∧ v ≤ base ∧ u-base = base-v ∧ u-base ≤ s then
        some (u-base)
      else none

/-- Traverse a finite list of coordinates, storing the recovered values. -/
def recoverCoordinates (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ)
    (m : ℕ) : List E → Option (E → ℕ)
  | [] => some (fun _ => 0)
  | i::is =>
    match recoverCoordinate query s w m i with
    | none => none
    | some a =>
      match recoverCoordinates query s w m is with
      | none => none
      | some f => some (Function.update f i a)

def recoverExponent (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ)
    (labels : List E) : Option (E → ℕ) :=
  match query w with
  | none => none
  | some m => recoverCoordinates query s w m labels


/-- The arithmetic cap holds for all answers, including incorrect queries. -/
theorem recoverCoordinate_bound (query : (E → ℕ) → Option ℕ)
    (s : ℕ) (w : E → ℕ) (m : ℕ) (i : E) (z : ℕ)
    (h : recoverCoordinate query s w m i = some z) : z ≤ s := by
  cases hu : query (plusWeight s w i) with
  | none => simp [recoverCoordinate,hu] at h
  | some u =>
    cases hv : query (minusWeight s w i) with
    | none => simp [recoverCoordinate,hu,hv] at h
    | some v =>
      simp only [recoverCoordinate,hu,hv] at h
      split at h
      next hc =>
        exact (Option.some.inj h) ▸ hc.2.2.2
      next _ => contradiction

theorem recoverCoordinates_bound (query : (E → ℕ) → Option ℕ)
    (s : ℕ) (w : E → ℕ) (m : ℕ) (labels : List E) (f : E → ℕ)
    (hf : recoverCoordinates query s w m labels = some f) : ∀ i, f i ≤ s := by
  induction labels generalizing f with
  | nil =>
    have he : (fun _ : E => (0 : ℕ)) = f := by simpa [recoverCoordinates] using hf
    subst f
    simp
  | cons j js ih =>
    cases hj : recoverCoordinate query s w m j with
    | none => simp [recoverCoordinates,hj] at hf
    | some z =>
      cases hs : recoverCoordinates query s w m js with
      | none => simp [recoverCoordinates,hj,hs] at hf
      | some g =>
        have he : Function.update g j z = f := by simpa [recoverCoordinates,hj,hs] using hf
        subst f
        intro i
        by_cases hij : i = j
        · subst i; simpa using recoverCoordinate_bound query s w m j z hj
        · rw [Function.update_of_ne hij]
          exact ih g hs i

theorem recoverExponent_bound (query : (E → ℕ) → Option ℕ)
    (s : ℕ) (w : E → ℕ) (labels : List E) (f : E → ℕ)
    (hf : recoverExponent query s w labels = some f) : ∀ i, f i ≤ s := by
  cases hm : query w with
  | none => simp [recoverExponent,hm] at hf
  | some m =>
    exact recoverCoordinates_bound query s w m labels f (by simpa [recoverExponent,hm] using hf)

private theorem order_attained (Q : MvPolynomial E ℤ) (hQ : Q ≠ 0) (w : E → ℕ) :
    (∃ a ∈ Q.support, monomialWeight w a = polynomialWeightOrder w Q) ∧
      (∀ a ∈ Q.support, polynomialWeightOrder w Q ≤ monomialWeight w a) := by
  obtain ⟨⟨a,ha,hm⟩,hl⟩ := polynomialWeightOrder_spec w Q hQ
  rw [exponentWeight_eq_monomialWeight] at hm
  exact ⟨⟨a,MvPolynomial.mem_support_iff.mpr ha,hm⟩,
    fun b hb => (hl b (MvPolynomial.mem_support_iff.mp hb)).trans_eq
      (exponentWeight_eq_monomialWeight w b)⟩

private theorem recoveredCoordinate_eq (Q : MvPolynomial E ℤ) (hQ : Q ≠ 0)
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (hw : ∀ i, 0 < w i)
    (i : E) (a : E →₀ ℕ) (ha : a ∈ Q.support)
    (hm : monomialWeight w a = polynomialWeightOrder w Q)
    (hp : query (plusWeight s w i) = some (polynomialWeightOrder (plusWeight s w i) Q))
    (hn : query (minusWeight s w i) = some (polynomialWeightOrder (minusWeight s w i) Q))
    (v : ℕ) (hv : recoverCoordinate query s w (polynomialWeightOrder w Q) i = some v) :
    a i = v := by
  have hplus := (order_attained Q hQ (plusWeight s w i)).2 a ha
  have hminus := (order_attained Q hQ (minusWeight s w i)).2 a ha
  rw [plus_score,hm] at hplus
  have hminus' : (polynomialWeightOrder (minusWeight s w i) Q : ℤ) ≤
      (s+1 : ℤ)*(polynomialWeightOrder w Q : ℤ)-a i := by
    rw [← hm,← minus_score s w hw i a]
    exact_mod_cast hminus
  unfold recoverCoordinate at hv
  simp only [hp,hn] at hv
  split at hv
  next h =>
    have he := Option.some.inj hv
    obtain ⟨h₁,h₂,h₃,_⟩ := h
    have hh : (v : ℤ) = (polynomialWeightOrder (plusWeight s w i) Q : ℤ) -
        ((s+1)*polynomialWeightOrder w Q : ℕ) := by
      rw [← he]
      exact Int.ofNat_sub h₁
    have hh' : (v : ℤ) = ((s+1)*polynomialWeightOrder w Q : ℕ) -
        (polynomialWeightOrder (minusWeight s w i) Q : ℤ) := by
      rw [← he,h₃]
      exact Int.ofNat_sub h₂
    have hplus' : (polynomialWeightOrder (plusWeight s w i) Q : ℤ) ≤
        (s+1 : ℤ)*(polynomialWeightOrder w Q : ℤ)+a i := by exact_mod_cast hplus
    push_cast at hh hh'
    omega
  next _ => contradiction

private theorem recoverCoordinate_of_unique (Q : MvPolynomial E ℤ) (hQ : Q ≠ 0)
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (hw : ∀ i, 0 < w i)
    (a : E →₀ ℕ) (ha : a ∈ Q.support)
    (hu : ∀ b ∈ Q.support, b ≠ a → monomialWeight w a < monomialWeight w b)
    (hbound : ∀ b ∈ Q.support, ∀ i, b i ≤ s) (i : E)
    (hp : query (plusWeight s w i) = some (polynomialWeightOrder (plusWeight s w i) Q))
    (hn : query (minusWeight s w i) = some (polynomialWeightOrder (minusWeight s w i) Q)) :
    recoverCoordinate query s w (monomialWeight w a) i = some (a i) := by
  have hle (b : E →₀ ℕ) (hb : b ∈ Q.support) :
      monomialWeight (plusWeight s w i) a ≤ monomialWeight (plusWeight s w i) b ∧
      monomialWeight (minusWeight s w i) a ≤ monomialWeight (minusWeight s w i) b := by
    by_cases h : b = a
    · subst b; exact ⟨le_rfl,le_rfl⟩
    have hgap : (monomialWeight w a : ℤ) < monomialWeight w b := by exact_mod_cast hu b hb h
    have h₁ : (a i : ℤ) ≤ s := by exact_mod_cast hbound a ha i
    have h₂ : (b i : ℤ) ≤ s := by exact_mod_cast hbound b hb i
    obtain ⟨hpos,hneg⟩ := perturbation_separates (s : ℤ) (monomialWeight w a)
      (monomialWeight w b) (a i) (b i) (by positivity) hgap ⟨by positivity,h₁⟩ ⟨by positivity,h₂⟩
    constructor
    · rw [plus_score,plus_score]
      exact_mod_cast hpos.le
    · have h' : (monomialWeight (minusWeight s w i) a : ℤ) ≤
          monomialWeight (minusWeight s w i) b := by
        rw [minus_score s w hw i a,minus_score s w hw i b]
        exact hneg.le
      exact_mod_cast h'
  obtain ⟨⟨b,hb,hbmin⟩,hl⟩ := order_attained Q hQ (plusWeight s w i)
  have he₁ : polynomialWeightOrder (plusWeight s w i) Q = (s+1)*monomialWeight w a+a i := by
    rw [← plus_score s w i a]
    exact le_antisymm (hl a ha) (by simpa only [hbmin] using (hle b hb).1)
  obtain ⟨⟨c,hc,hcmin⟩,hl'⟩ := order_attained Q hQ (minusWeight s w i)
  have he₂ : polynomialWeightOrder (minusWeight s w i) Q = monomialWeight (minusWeight s w i) a :=
    le_antisymm (hl' a ha) (by simpa only [hcmin] using (hle c hc).2)
  have hm := minus_score s w hw i a
  have hs : a i ≤ s := hbound a ha i
  unfold recoverCoordinate
  simp only [hp,hn,he₁,he₂]
  have hbase : monomialWeight (minusWeight s w i) a ≤ (s+1)*monomialWeight w a := by
    exact_mod_cast (show (monomialWeight (minusWeight s w i) a : ℤ) ≤
      ((s+1)*monomialWeight w a : ℕ) by push_cast; omega)
  have hdiff : (s+1)*monomialWeight w a - monomialWeight (minusWeight s w i) a = a i := by
    apply Int.ofNat_inj.mp
    rw [Int.ofNat_sub hbase]
    push_cast
    omega
  simp [hbase,hdiff,hs] <;> omega

private theorem recoverCoordinates_complete (query : (E → ℕ) → Option ℕ)
    (s : ℕ) (w : E → ℕ) (m : ℕ) (labels : List E) (a : E → ℕ)
    (h : ∀ i ∈ labels, recoverCoordinate query s w m i = some (a i)) :
    ∃ f, recoverCoordinates query s w m labels = some f ∧ ∀ i ∈ labels, f i = a i := by
  induction labels with
  | nil => exact ⟨_,rfl,by simp⟩
  | cons i is ih =>
    have hi := h i (by simp)
    obtain ⟨f,hf,ha⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨Function.update f i (a i),by simp [recoverCoordinates,hi,hf],?_⟩
    intro j hj
    by_cases he : j = i
    · subst j; simp
    · rw [Function.update_of_ne he]
      exact ha j (by simpa [he] using hj)

private theorem recoverCoordinates_sound (query : (E → ℕ) → Option ℕ)
    (s : ℕ) (w : E → ℕ) (m : ℕ) (labels : List E) (a : E → ℕ)
    (h : ∀ i ∈ labels, ∀ z, recoverCoordinate query s w m i = some z → z = a i)
    (f : E → ℕ) (hf : recoverCoordinates query s w m labels = some f) :
    ∀ i ∈ labels, f i = a i := by
  induction labels generalizing f with
  | nil => simp
  | cons j js ih =>
    cases hj : recoverCoordinate query s w m j with
    | none => simp [recoverCoordinates,hj] at hf
    | some z =>
      cases hs : recoverCoordinates query s w m js with
      | none => simp [recoverCoordinates,hj,hs] at hf
      | some g =>
        have he : Function.update g j z = f := by simpa [recoverCoordinates,hj,hs] using hf
        subst f
        intro i hi
        by_cases hij : i = j
        · subst i; simpa using h j (by simp) z hj
        · rw [Function.update_of_ne hij]
          exact ih (fun i hi => h i (by simp [hi])) g hs i (by simpa [hij] using hi)

/-- Exact queries and a returned exponent imply membership in the support.
No uniqueness assumption is needed for this implication. -/
theorem recoverExponent_sound (Q : MvPolynomial E ℤ) (hQ : Q ≠ 0)
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (hw : ∀ i, 0 < w i)
    (labels : List E) (hall : ∀ i, i ∈ labels)
    (hbase : query w = some (polynomialWeightOrder w Q))
    (hp : ∀ i, query (plusWeight s w i) = some (polynomialWeightOrder (plusWeight s w i) Q))
    (hn : ∀ i, query (minusWeight s w i) = some (polynomialWeightOrder (minusWeight s w i) Q))
    (f : E → ℕ) (hf : recoverExponent query s w labels = some f) :
    ∃ a ∈ Q.support, ∀ i, f i = a i := by
  obtain ⟨⟨a,ha,hm⟩,_⟩ := order_attained Q hQ w
  refine ⟨a,ha,fun i => ?_⟩
  have hh : recoverCoordinates query s w (polynomialWeightOrder w Q) labels = some f := by
    simpa [recoverExponent,hbase] using hf
  exact recoverCoordinates_sound query s w _ labels a
    (fun j _ z hz => (recoveredCoordinate_eq Q hQ query s w hw j a ha hm (hp j) (hn j) z hz).symm)
    f hh i (hall i)

/-- An isolated monomial is recovered whenever all perturbation queries
return their exact orders. -/
theorem recoverExponent_complete (Q : MvPolynomial E ℤ) (hQ : Q ≠ 0)
    (query : (E → ℕ) → Option ℕ) (s : ℕ) (w : E → ℕ) (hw : ∀ i, 0 < w i)
    (labels : List E) (hall : ∀ i, i ∈ labels)
    (a : E →₀ ℕ) (ha : a ∈ Q.support)
    (hu : ∀ b ∈ Q.support, b ≠ a → monomialWeight w a < monomialWeight w b)
    (hbound : ∀ b ∈ Q.support, ∀ i, b i ≤ s)
    (hbase : query w = some (polynomialWeightOrder w Q))
    (hp : ∀ i, query (plusWeight s w i) = some (polynomialWeightOrder (plusWeight s w i) Q))
    (hn : ∀ i, query (minusWeight s w i) = some (polynomialWeightOrder (minusWeight s w i) Q)) :
    recoverExponent query s w labels = some (fun i => a i) := by
  obtain ⟨⟨b,hb,hbm⟩,hl⟩ := order_attained Q hQ w
  have hm : polynomialWeightOrder w Q = monomialWeight w a := by
    apply le_antisymm (hl a ha)
    by_cases h : b = a
    · simpa [h] using hbm.le
    · rw [← hbm]; exact (hu b hb h).le
  obtain ⟨f,hf,he⟩ := recoverCoordinates_complete query s w (monomialWeight w a) labels a
    (fun i _ => recoverCoordinate_of_unique Q hQ query s w hw a ha hu hbound i (hp i) (hn i))
  have hfun : f = (fun i => a i) := funext (fun i => he i (hall i))
  simp [recoverExponent,hbase,hm,hf,hfun]

end Recovery

variable {k n : ℕ}

/-- Enumerating ordered vertex pairs covers every unordered label. Repeated
labels are harmless and keep the enumeration independent of quotient choice. -/
def certificateLabels (k n : ℕ) : List (Sym2 (Vertex k n)) :=
  (EdgeListGraph.edgeCandidates k n).map fun e => s(e.1,e.2)

theorem mem_certificateLabels (e : Sym2 (Vertex k n)) : e ∈ certificateLabels k n := by
  induction e using Sym2.ind with
  | h a b =>
    exact List.mem_map.mpr ⟨(a,b),EdgeListGraph.mem_edgeCandidates (a,b),rfl⟩

/-- A common bound for internal and terminal incidences. The terminal term
uses the total incidence of the selected rows, rather than a separate bound
at each terminal. -/
def profileExponentBound (k r : ℕ) : ℕ := 2*(k-1)+2*r

/-- Recover the profile from integer evaluations of the certificate at
the prescribed weights. -/
def recoverProfile (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : Sym2 (Vertex k n) → ℕ) (y : Sym2 (Vertex k n) → ℤ) (S : ℕ) :
    Option (Sym2 (Vertex k n) → ℕ) :=
  recoverExponent (fun z => profileWeightQuery G P z y S) (profileExponentBound k P.size) w (certificateLabels k n)


/-- An accepted numerical recovery never produces an unbounded capacity. -/
theorem recoverProfile_bound (G : EdgeListGraph k n) (P : CertificateProfile G)
    (w : Sym2 (Vertex k n) → ℕ) (y : Sym2 (Vertex k n) → ℤ) (S : ℕ)
    (f : Sym2 (Vertex k n) → ℕ) (hf : recoverProfile G P w y S = some f) :
    ∀ e, f e ≤ profileExponentBound k P.size :=
  recoverExponent_bound _ _ _ _ _ hf

end MMN.RandomizedQuartic
