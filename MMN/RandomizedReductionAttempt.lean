/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.IsolationRetry

/-! # A reduction attempt

The matching, rank profile, isolated exponent and clone response are all
obtained from the current graph and the independent draws. The zero-rank
branch bypasses the isolation trials.
-/

namespace MMN.RandomizedQuartic
variable {k n p : ℕ}

def reduceWithRetries (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (a c L : ℕ)
    (draws : Fin L → IsolationTrial k n a c) (z : Sym2 (CloneVertex k n p) → ℤ) :
    Option (GraphWithSize k) :=
  if P.size = 0 then some ⟨0,zeroResponseGraph k⟩ else do
    let u ← firstRecovered (trialRecovery G P a c) L draws
    reduceFromProfile G pair P x (drawIsolationWeights k n a u.1) (drawEdges k n c u.2) (2^c) z

theorem reduceWithRetries_zero (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hr : P.size = (genericCertificateMatrix G).rank) (hz : P.size = 0)
    (N : ℕ) (hN : k+n ≤ N) (hn : 2 ≤ n) (a c L : ℕ)
    (draws : Fin L → IsolationTrial k n a c) (z : Sym2 (CloneVertex k n p) → ℤ) :
    RoundSuccess N ⟨n,G⟩ (reduceWithRetries G pair P x a c L draws z) := by
  rw [reduceWithRetries,if_pos hz]
  exact zeroResponse_round G hG P hr hz N hN hn

/-- The good events certify the first accepted trial returned by the
concrete randomized algorithm. -/
theorem reduceWithRetries_positive (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hP : selectCertificateProfile G x = some P)
    (hr : P.size = (genericCertificateMatrix G).rank) (hz : P.size ≠ 0)
    (N : ℕ) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hx : edgeListPrincipalGood G x) (Q : MvPolynomial (EdgeLabel k n) ℤ)
    (hQ : Q ≠ 0)
    (hid : profileDenominator G^(2*P.size)*Q = profileDenominator G^(k-1)*profilePolynomial G P)
    (hs : ∀ u ∈ Q.support, ∀ e, u e ≤ profileExponentBound k P.size)
    (a c L : ℕ) (draws : Fin L → IsolationTrial k n a c)
    (hgood : draws ∉ retryBad G P Q a c L)
    (z : Sym2 (CloneVertex k n p) → ℤ) (hz' : pairedCloneGood G pair z) :
    RoundSuccess N ⟨n,G⟩ (reduceWithRetries G pair P x a c L draws z) := by
  have hpol : profilePolynomial G P ≠ 0 := by
    intro h
    exact selectCertificateProfile_nonzero G x P hP (by rw [h,map_zero])
  obtain ⟨u,f,hu,hf,hqueries⟩ := firstRecovered_profile_good G P Q a c L draws
    hQ (profileDenominator_ne_zero G hG) hpol hid hs hgood
  simp only [reduceWithRetries,if_neg hz,hu,Option.bind_some]
  exact reduceFromProfile_positive_complete G pair hedge P x hG hP hr hz N hN hlarge hx
    _ (drawIsolationWeights_pos _ _ _ _) _ _ (Nat.pow_pos (by decide)) (drawEdges_abs_le _ _ _ _)
    hqueries f hf z hz'

noncomputable def failedRetryReductions (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (N a c L : ℕ)
    (z : Sym2 (CloneVertex k n p) → ℤ) : Finset (Fin L → IsolationTrial k n a c) := by
  classical
  exact Finset.univ.filter fun draws => ¬ RoundSuccess N ⟨n,G⟩ (reduceWithRetries G pair P x a c L draws z)

/-- Given the initial principal and rank events, and the clone event,
independent isolation retries have the stated error bound. -/
theorem reduceWithRetries_error (G : EdgeListGraph k n) (pair : Fin p × Bool ≃ Fin n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (pair (j,false))) (.inr (pair (j,true))))
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hP : selectCertificateProfile G x = some P)
    (hr : P.size = (genericCertificateMatrix G).rank)
    (N : ℕ) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n) (hn : 2 ≤ n)
    (hx : edgeListPrincipalGood G x) (a c L b : ℕ)
    (ha : ((k+n)*(k+n))*profileExponentBound k P.size*2 ≤ 2^a)
    (hL : b+1 ≤ L) (hc : L*queryDegreeBound k n P.size*2^(b+1) ≤ 2^c)
    (z : Sym2 (CloneVertex k n p) → ℤ) (hz' : pairedCloneGood G pair z) :
    (failedRetryReductions G pair P x N a c L z).card*2^b ≤
      Fintype.card (Fin L → IsolationTrial k n a c) := by
  classical
  unfold failedRetryReductions
  by_cases hz : P.size = 0
  · have hempty : (Finset.univ.filter (fun draws : Fin L → IsolationTrial k n a c =>
        ¬ RoundSuccess N ⟨n,G⟩ (reduceWithRetries G pair P x a c L draws z))) = ∅ := by
      ext draws
      simp [reduceWithRetries_zero G pair P x hG hr hz N hN hn a c L draws z]
    rw [hempty]
    simp
  · obtain ⟨Q,hQ,hid,hs,_⟩ := selectedCertificate_isolation G x hG P hP (2^a)
    have hp : profilePolynomial G P ≠ 0 := by
      intro h
      exact selectCertificateProfile_nonzero G x P hP (by rw [h,map_zero])
    have hsub : (Finset.univ.filter (fun draws : Fin L → IsolationTrial k n a c =>
        ¬ RoundSuccess N ⟨n,G⟩ (reduceWithRetries G pair P x a c L draws z))) ⊆
        retryBad G P Q a c L := by
      intro draws hd
      by_contra hb
      exact (Finset.mem_filter.mp hd).2 (reduceWithRetries_positive G pair hedge P x hG hP hr hz
        N hN hlarge hx Q hQ hid hs a c L draws hb z hz')
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (retryBad_bound G P Q a c L b (profileExponentBound k P.size) hQ
        (profileDenominator_ne_zero G hG) hp hs ha hL hc)

/-- Every extracted pairing gives a clone graph with `k+2*n` vertices.
The tape length is fixed independently of the extracted pairing. -/
def cloneTapeForPair (M : InternalPairing n) (k width : ℕ) :
    Seed (((k+2*n)*(k+2*n))*width) ≃ Seed ((((k+n)+M.1*2)*((k+n)+M.1*2))*width) :=
  Equiv.cast (congrArg Seed (by
    have he := internalPairing_order M
    have h : k+2*n = (k+n)+M.1*2 := by omega
    rw [h]))

abbrev AttemptDraw (k n principalWidth weightWidth multiplierWidth cloneWidth L : ℕ) :=
  Seed ((k+n)*(k+n)*principalWidth) ×
    ((Fin L → IsolationTrial k n weightWidth multiplierWidth) × Seed (((k+2*n)*(k+2*n))*cloneWidth))

/-- All input data of a reduction round are sampled from explicit bit
blocks. No symbolic certificate, rank or matching is supplied. -/
def attemptFromDraw (G : EdgeListGraph k n) (t a c d L : ℕ)
    (u : AttemptDraw k n t a c d L) : Option (GraphWithSize k) := do
  let x := drawEdges k n t u.1
  let M ← extractInternalPairing G x
  let P ← selectCertificateProfile G x
  let z := drawCloneEdges k n M.1 d (cloneTapeForPair M k d u.2.2)
  reduceWithRetries G M.2 P x a c L u.2.1 z

noncomputable def attemptFailureDraws (G : EdgeListGraph k n) (N t a c d L : ℕ) :
    Finset (AttemptDraw k n t a c d L) := by
  classical
  exact Finset.univ.filter fun u => ¬ RoundSuccess N ⟨n,G⟩ (attemptFromDraw G t a c d L u)

noncomputable def failedRetryCloneDraws (G : EdgeListGraph k n) (M : InternalPairing n)
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (N a c d L : ℕ) :
    Finset ((Fin L → IsolationTrial k n a c) × Seed (((k+2*n)*(k+2*n))*d)) := by
  classical
  exact dependentBad (fun u : Fin L → IsolationTrial k n a c =>
    Finset.univ.filter (fun v : Seed (((k+2*n)*(k+2*n))*d) =>
      ¬ RoundSuccess N ⟨n,G⟩ (reduceWithRetries G M.2 P x a c L u
        (drawCloneEdges k n M.1 d (cloneTapeForPair M k d v)))))

/-- Bound the error of the two remaining draws for a fixed principal
sample and a successfully extracted pairing and profile. -/
theorem retryClone_error (G : EdgeListGraph k n) (M : InternalPairing n)
    (hedge : ∀ j, G.toGraph.Adj (.inr (M.2 (j,false))) (.inr (M.2 (j,true))))
    (P : CertificateProfile G) (x : EdgeLabel k n → ℤ) (hG : Feasible G.toGraph ∅)
    (hP : selectCertificateProfile G x = some P)
    (hr : P.size = (genericCertificateMatrix G).rank)
    (N : ℕ) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (hx : edgeListPrincipalGood G x) (a c d L b : ℕ)
    (ha : ((k+n)*(k+n))*profileExponentBound k P.size*2 ≤ 2^a)
    (hL : b+1 ≤ L) (hc : L*queryDegreeBound k n P.size*2^(b+1) ≤ 2^c)
    (hd : (k+2*n)*2^(k+2*n)*2^b ≤ 2^d) :
    (failedRetryCloneDraws G M P x N a c d L).card*2^b ≤
      2*Fintype.card ((Fin L → IsolationTrial k n a c) × Seed (((k+2*n)*(k+2*n))*d)) := by
  classical
  let U := Fin L → IsolationTrial k n a c
  let V := Seed (((k+2*n)*(k+2*n))*d)
  let e := cloneTapeForPair M k d
  let z (v : V) := drawCloneEdges k n M.1 d (e v)
  let prior := (cloneFailureDraws G M.2 d).map e.symm.toEmbedding
  let bad (v : V) := failedRetryReductions G M.2 P x N a c L (z v)
  have hn : 2 ≤ n := by
    have he := internalPairing_order M
    have hp : 0 < n := (Nat.zero_le _).trans_lt hlarge
    omega
  have he : (k+n)+M.1*2 = k+2*n := by
    have hh := internalPairing_order M
    omega
  have hcard := Fintype.card_congr e
  have hprior : prior.card*2^b ≤ Fintype.card V := by
    have hh := cloneFailureDraws_bound G M.2 d
    have hdeg : ((k+n)+M.1*2)*2^((k+n)+M.1*2)*2^b ≤ 2^d := by
      simpa only [he] using hd
    have hb := count_of_box hh hdeg
    simpa only [prior, Finset.card_map, ← hcard] using hb
  have hbad (v : V) (hv : v ∉ prior) : (bad v).card*2^b ≤ Fintype.card U := by
    have hz : pairedCloneGood G M.2 (z v) := by
      by_contra hn
      apply hv
      exact Finset.mem_map.mpr ⟨e v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,
        e.symm_apply_apply v⟩
    exact reduceWithRetries_error G M.2 hedge P x hG hP hr N hN hlarge hn hx a c L b ha hL hc _ hz
  have hcount := dependentBad_of_good_prefix prior bad (2^b) 1 1 (by positivity)
    (by simpa only [one_mul] using hprior) (fun v hv => by simpa only [one_mul] using hbad v hv)
  let C := dependentBad (fun u : U => Finset.univ.filter (fun v : V =>
    ¬ RoundSuccess N ⟨n,G⟩ (reduceWithRetries G M.2 P x a c L u (z v))))
  have hsub : C ⊆ (dependentBad bad).map (Equiv.prodComm V U).toEmbedding := by
    intro uv huv
    apply Finset.mem_map.mpr
    refine ⟨(uv.2,uv.1),?_,rfl⟩
    simp only [C, dependentBad, bad, failedRetryReductions, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    exact huv
  change C.card*2^b ≤ 2*Fintype.card (U × V)
  have hc' : C.card ≤ (dependentBad bad).card := by simpa only [Finset.card_map] using Finset.card_le_card hsub
  exact (Nat.mul_le_mul_right _ hc').trans (hcount.trans_eq (by
    simp only [Fintype.card_prod]; ring))

/-- The four one-round events are charged in a common finite sample space.
The widths are fixed from the ambient dimension bound. -/
theorem attemptFromDraw_error (G : EdgeListGraph k n) (N t a c d L b : ℕ)
    (hG : Feasible G.toGraph ∅) (hN : k+n ≤ N) (hlarge : normalizedInternalBound k < n)
    (ht₁ : (k+n)*2^(k+n)*2^(b+2) ≤ 2^t)
    (ht₂ : (k.choose 2*(2*n+1))*2^(b+2) ≤ 2^t)
    (ha : ((k+n)*(k+n))*profileExponentBound k (k.choose 2)*2 ≤ 2^a)
    (hL : b+3 ≤ L)
    (hc : L*queryDegreeBound k n (k.choose 2)*2^(b+3) ≤ 2^c)
    (hd : (k+2*n)*2^(k+2*n)*2^(b+2) ≤ 2^d) :
    (attemptFailureDraws G N t a c d L).card*2^b ≤ Fintype.card (AttemptDraw k n t a c d L) := by
  classical
  let A := Seed ((k+n)*(k+n)*t)
  let B := (Fin L → IsolationTrial k n a c) × Seed (((k+2*n)*(k+2*n))*d)
  let prior := principalFailureDraws G t ∪ rankFailureDraws G t
  let bad (u : A) : Finset B := Finset.univ.filter fun v =>
    ¬ RoundSuccess N ⟨n,G⟩ (attemptFromDraw G t a c d L (u,v))
  have h₁ := count_of_box (principalFailureDraws_bound G t) ht₁
  have h₂ := count_of_box (rankFailureDraws_bound G t) ht₂
  have hprior : prior.card*2^(b+2) ≤ 2*Fintype.card A := by
    calc
      _ ≤ ((principalFailureDraws G t).card+(rankFailureDraws G t).card)*2^(b+2) :=
        Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
      _ ≤ Fintype.card A+Fintype.card A := by rw [add_mul]; exact Nat.add_le_add h₁ h₂
      _ = _ := by ring
  have hlocal (u : A) (hu : u ∉ prior) : (bad u).card*2^(b+2) ≤ 2*Fintype.card B := by
    let x := drawEdges k n t u
    have hx : edgeListPrincipalGood G x := by
      by_contra hn
      exact hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    obtain ⟨P,hP,hr'⟩ : ∃ P : CertificateProfile G,
        selectCertificateProfile G x = some P ∧ (genericCertificateMatrix G).rank = P.size := by
      by_contra hn
      exact hu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hr : P.size = (genericCertificateMatrix G).rank := hr'.symm
    obtain ⟨M,hM,hedge⟩ := extractInternalPairing_spec G x hx hG
    have hrank : P.size ≤ k.choose 2 := by
      rw [hr]
      exact (Matrix.rank_le_card_height _).trans (by simpa using card_upperPair_le (Fin k))
    have ha' : ((k+n)*(k+n))*profileExponentBound k P.size*2 ≤ 2^a := by
      apply le_trans _ ha
      unfold profileExponentBound
      gcongr
    have hc' : L*queryDegreeBound k n P.size*2^(b+2+1) ≤ 2^c := by
      apply le_trans _ hc
      unfold queryDegreeBound
      gcongr
    have hbound := retryClone_error G M hedge P x hG hP hr N hN hlarge hx a c d L (b+2)
      ha' hL hc' hd
    have hb : bad u = failedRetryCloneDraws G M P x N a c d L := by
      ext v
      simp [bad,failedRetryCloneDraws,dependentBad,attemptFromDraw,x,hM,hP]
    rw [hb]
    exact hbound
  have h := dependentBad_of_good_prefix prior bad (2^(b+2)) 2 2 (by positivity) hprior hlocal
  have hb : attemptFailureDraws G N t a c d L = dependentBad bad := by
    ext uv
    simp [attemptFailureDraws,dependentBad,bad]
  rw [hb]
  apply (Nat.mul_le_mul_right_iff (show 0 < 4 by decide)).mp
  change (dependentBad bad).card*2^(b+2) ≤ (2+2)*Fintype.card (A × B) at h
  change (dependentBad bad).card*2^b*4 ≤ Fintype.card (A × B)*4
  simpa only [show 2+2 = 4 by decide,pow_add,show 2^2 = 4 by decide,
    ← Nat.mul_assoc,Nat.mul_comm 4 (Fintype.card (A × B))] using h

end MMN.RandomizedQuartic
