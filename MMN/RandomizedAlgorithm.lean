/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN.RandomizedReductionAttempt
import MMN.RandomizedRun
import MMN.GraphEncoding

/-! # The randomized construction

A round uses a prefix of a fixed-length independent bit block. The unused
suffix is irrelevant to its outcome and multiplies both counts by the same
factor. The isolation box is polynomial in the maximum graph order, while
the other boxes also depend on the requested error precision.
-/

namespace MMN.RandomizedQuartic

variable {k n : ℕ}

private def boxWidth (C : ℕ) : ℕ := Nat.log2 (C+1)+1

private theorem boxWidth_large (C : ℕ) : C ≤ 2^boxWidth C := by
  have h : C+1 < 2^boxWidth C := by
    unfold boxWidth
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  omega

private def rankCap (N : ℕ) : ℕ := N*N*(2*N+1)
private def isolationCap (N : ℕ) : ℕ := N*N*(2*N+2*N*N)*2
private def queryCap (N : ℕ) : ℕ := (1+2*N*N)*(N+rankCap N)

/-- The extra error bits account for all possible reduction rounds. -/
def roundPrecision (N b : ℕ) : ℕ := b+1+boxWidth (reductionRounds N)

def principalWidth (N e : ℕ) : ℕ := 2*N+boxWidth (2*N+rankCap N)+(e+2)
def isolationWidth (N : ℕ) : ℕ := boxWidth (isolationCap N)
def retryCount (e : ℕ) : ℕ := e+3
def multiplierWidth (N e : ℕ) : ℕ := boxWidth (retryCount e*queryCap N)+(e+3)

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h

private theorem principalBox_bound (N e j : ℕ) (hj : j ≤ 2*N) :
    j*2^j*2^(e+2) ≤ 2^principalWidth N e := by
  have hcap : j ≤ 2*N+rankCap N := by omega
  calc
    _ ≤ (2*N+rankCap N)*2^(2*N)*2^(e+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hcap (two_pow_mono hj))
    _ ≤ 2^boxWidth (2*N+rankCap N)*2^(2*N)*2^(e+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (boxWidth_large _))
    _ = _ := by simp only [principalWidth,pow_add]; ring

private theorem rankBox_bound (N e k n : ℕ) (h : k+n ≤ N) :
    (k.choose 2*(2*n+1))*2^(e+2) ≤ 2^principalWidth N e := by
  have hk : k ≤ N := by omega
  have hn : n ≤ N := by omega
  have hchoose : k.choose 2 ≤ N*N := by
    calc
      _ ≤ k^2 := Nat.choose_le_pow _ _
      _ = k*k := by ring
      _ ≤ _ := Nat.mul_le_mul hk hk
  have hr : k.choose 2*(2*n+1) ≤ rankCap N := by unfold rankCap; gcongr
  have hcap : rankCap N ≤ 2^boxWidth (2*N+rankCap N) :=
    (by omega : rankCap N ≤ 2*N+rankCap N).trans (boxWidth_large _)
  calc
    _ ≤ rankCap N*2^(e+2) := Nat.mul_le_mul_right _ hr
    _ ≤ 2^boxWidth (2*N+rankCap N)*2^(e+2) := Nat.mul_le_mul_right _ hcap
    _ ≤ 2^(2*N)*2^boxWidth (2*N+rankCap N)*2^(e+2) := by
      have hp : 1 ≤ (2:ℕ)^(2*N) := Nat.succ_le_of_lt (Nat.two_pow_pos _)
      calc
        _ = 1*2^boxWidth (2*N+rankCap N)*2^(e+2) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = _ := by simp only [principalWidth,pow_add]

private theorem isolationBox_large (N k n : ℕ) (h : k+n ≤ N) :
    ((k+n)*(k+n))*profileExponentBound k (k.choose 2)*2 ≤ 2^isolationWidth N := by
  have hk : k ≤ N := by omega
  have hr : k.choose 2 ≤ N*N := by
    calc
      _ ≤ k^2 := Nat.choose_le_pow _ _
      _ = k*k := by ring
      _ ≤ _ := Nat.mul_le_mul hk hk
  have he : profileExponentBound k (k.choose 2) ≤ 2*N+2*N*N := by
    unfold profileExponentBound
    have hs : k-1 ≤ N := by omega
    calc
      _ ≤ 2*N+2*(N*N) := by gcongr
      _ = _ := by ring
  exact (show ((k+n)*(k+n))*profileExponentBound k (k.choose 2)*2 ≤ isolationCap N by
    unfold isolationCap; gcongr).trans (boxWidth_large _)

private theorem multiplierBox_bound (N e k n : ℕ) (h : k+n ≤ N) :
    retryCount e*queryDegreeBound k n (k.choose 2)*2^(e+3) ≤ 2^multiplierWidth N e := by
  have hk : k ≤ N := by omega
  have hn : n ≤ N := by omega
  have hc : Fintype.card (EdgeLabel k n) ≤ N*N := by
    calc
      _ ≤ Fintype.card (Fin ((k+n)*(k+n))) :=
        Fintype.card_le_of_injective _ (edgeLabelIndex k n).injective
      _ = (k+n)*(k+n) := Fintype.card_fin _
      _ ≤ _ := Nat.mul_le_mul h h
  have hr : k.choose 2 ≤ N*N := by
    calc
      _ ≤ k^2 := Nat.choose_le_pow _ _
      _ = k*k := by ring
      _ ≤ _ := Nat.mul_le_mul hk hk
  have hq : queryDegreeBound k n (k.choose 2) ≤ queryCap N := by
    unfold queryDegreeBound queryCap rankCap
    rw [show 2 * N * N = 2 * (N * N) by ring]
    gcongr
  have hbox := boxWidth_large (retryCount e*queryCap N)
  calc
    _ ≤ (retryCount e*queryCap N)*2^(e+3) := by gcongr
    _ ≤ 2^boxWidth (retryCount e*queryCap N)*2^(e+3) := Nat.mul_le_mul_right _ hbox
    _ = _ := by simp only [multiplierWidth,pow_add]

/-- The three groups of bits in a local attempt, with consecutive blocks
for the isolation trials. -/
def attemptBits (k n t a c d L : ℕ) : ℕ :=
  (k+n)*(k+n)*t + (L*((k+n)*(k+n)*a+(k+n)*(k+n)*c)+((k+2*n)*(k+2*n))*d)

def flatAttempt (k n t a c d L : ℕ) :
    Seed (attemptBits k n t a c d L) ≃ AttemptDraw k n t a c d L :=
  let A := (k+n)*(k+n)*t
  let B := (k+n)*(k+n)*a
  let C := (k+n)*(k+n)*c
  let D := ((k+2*n)*(k+2*n))*d
  let E := (roundSeeds L (B+C)).trans
    (Equiv.arrowCongr (Equiv.refl (Fin L)) (splitSeed B C))
  (splitSeed A (L*(B+C)+D)).trans
    (Equiv.prodCongr (Equiv.refl _) ((splitSeed (L*(B+C)) D).trans
      (Equiv.prodCongr E (Equiv.refl _))))

def roundBits (N b : ℕ) : ℕ :=
  let e := roundPrecision N b
  attemptBits 0 N (principalWidth N e) (isolationWidth N) (multiplierWidth N e)
    (principalWidth N e) (retryCount e)

private theorem attemptBits_le (N k n t a c d L : ℕ) (h : k+n ≤ N) :
    attemptBits k n t a c d L ≤ attemptBits 0 N t a c d L := by
  have h' : k+2*n ≤ 2*N := by omega
  unfold attemptBits
  simp only [zero_add]
  gcongr

/-- Project the local draw from a larger, uniformly sampled tape. -/
def paddedAttempt (k n t a c d L bits : ℕ) (h : attemptBits k n t a c d L ≤ bits) :
    Seed bits ≃ AttemptDraw k n t a c d L × Seed (bits-attemptBits k n t a c d L) :=
  let m := attemptBits k n t a c d L
  let e : Seed bits ≃ Seed (m+(bits-m)) :=
    Equiv.cast (congrArg Seed (by omega))
  (e.trans (splitSeed m (bits-m))).trans (Equiv.prodCongr (flatAttempt k n t a c d L) (Equiv.refl _))

/-- Enforce the size cap also on unsuccessful numerical certificates. -/
def capResult (N : ℕ) (H : Option (GraphWithSize k)) : Option (GraphWithSize k) :=
  H.bind fun J => if k+J.1 ≤ N then some (canonicalSized J) else none

@[simp] theorem capResult_success (N : ℕ) (G : GraphWithSize k) (H : Option (GraphWithSize k)) :
    RoundSuccess N G (capResult N H) ↔ RoundSuccess N G H := by
  cases H with
  | none => simp [capResult,RoundSuccess]
  | some H =>
    by_cases h : k+H.1 ≤ N <;> simp [capResult,RoundSuccess,h,canonicalSized,canonicalInput_toGraph,graphProgress]

theorem capResult_size (N : ℕ) (H : Option (GraphWithSize k)) (J : GraphWithSize k)
    (h : capResult N H = some J) : k+J.1 ≤ N := by
  cases H with
  | none => simp [capResult] at h
  | some H =>
    by_cases hs : k+H.1 ≤ N
    · have he : canonicalSized H = J := by simpa [capResult,hs] using h
      simpa [← he] using hs
    · simp [capResult,hs] at h

/-- Every round uses a tape of fixed length determined by the global size
bound and the requested error budget. -/
def globalAttempt (N b : ℕ) (_r : ℕ) (H : GraphWithSize k)
    (tape : Seed (roundBits N b)) : Option (GraphWithSize k) :=
  let e := roundPrecision N b
  let t := principalWidth N e
  let a := isolationWidth N
  let c := multiplierWidth N e
  let L := retryCount e
  if k+H.1 ≤ N then
    if h : attemptBits k H.1 t a c t L ≤ roundBits N b then
      capResult N (attemptFromDraw H.2 t a c t L ((paddedAttempt k H.1 t a c t L (roundBits N b) h) tape).1)
    else none
  else none

private theorem padded_count {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]
    (e : A ≃ B × C) (bad : Finset B) (d : ℕ)
    (h : bad.card*d ≤ Fintype.card B) :
    (Finset.univ.filter (fun a : A => (e a).1 ∈ bad)).card*d ≤ Fintype.card A := by
  classical
  let V := bad ×ˢ (Finset.univ : Finset C)
  have hs : (Finset.univ.filter (fun a : A => (e a).1 ∈ bad)) ⊆ V.map e.symm.toEmbedding := by
    intro a ha
    exact Finset.mem_map.mpr ⟨e a,Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).2,
      Finset.mem_univ _⟩,e.symm_apply_apply a⟩
  calc
    _ ≤ (bad.card*Fintype.card C)*d := Nat.mul_le_mul_right _ (by
      simpa [V] using Finset.card_le_card hs)
    _ = (bad.card*d)*Fintype.card C := by ring
    _ ≤ Fintype.card B*Fintype.card C := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Fintype.card_congr e,Fintype.card_prod]

/-- Uniform error bound, including histories that select different graph
orders and therefore different local tape lengths. -/
theorem globalAttempt_error (N b r : ℕ) (H : GraphWithSize k)
    (hG : Feasible H.2.toGraph ∅) (hN : k+H.1 ≤ N) (hlarge : normalizedInternalBound k < H.1) :
    (failedReductionDraws (globalAttempt N b) N r H).card*2^roundPrecision N b ≤
      Fintype.card (Seed (roundBits N b)) := by
  classical
  let e := roundPrecision N b
  let t := principalWidth N e
  let a := isolationWidth N
  let c := multiplierWidth N e
  let L := retryCount e
  have hm : attemptBits k H.1 t a c t L ≤ roundBits N b := attemptBits_le _ _ _ _ _ _ _ _ hN
  let E := paddedAttempt k H.1 t a c t L (roundBits N b) hm
  have hlocal := attemptFromDraw_error H.2 N t a c t L e hG hN hlarge
    (principalBox_bound N e _ (by omega)) (rankBox_bound N e k H.1 hN)
    (isolationBox_large N k H.1 hN) (show e+3 ≤ L from le_rfl)
    (multiplierBox_bound N e k H.1 hN) (principalBox_bound N e _ (by omega))
  have heq : failedReductionDraws (globalAttempt N b) N r H =
      Finset.univ.filter (fun tape => (E tape).1 ∈ attemptFailureDraws H.2 N t a c t L) := by
    ext tape
    simp [failedReductionDraws,globalAttempt,hN,hm,E,e,t,a,c,L,attemptFailureDraws]
  rw [heq]
  exact padded_count E _ _ hlocal

/-- The maximum order includes the extra vertices of the terminal flip. -/
def constructionBits (N b : ℕ) : ℕ :=
  let M := 2*N
  ((0+2*N)*(0+2*N))*principalWidth M (roundPrecision M b) + reductionRounds M*roundBits M b

def constructRandomized (G : EdgeListGraph k n) (b : ℕ)
    (tape : Seed (constructionBits (k+n) b)) : Output k :=
  let N := 2*(k+n)
  runWithInitialization (canonicalInput G) (principalWidth N (roundPrecision N b)) N (globalAttempt N b) tape

private theorem round_budget (N b C : ℕ) :
    (reductionRounds N*(C/2^roundPrecision N b))*2^(b+1) ≤ C := by
  have hR : reductionRounds N ≤ 2^boxWidth (reductionRounds N) := boxWidth_large _
  calc
    _ = (C/2^roundPrecision N b)*(2^(b+1)*reductionRounds N) := by ring
    _ ≤ (C/2^roundPrecision N b)*(2^(b+1)*2^boxWidth (reductionRounds N)) := by gcongr
    _ = (C/2^roundPrecision N b)*2^roundPrecision N b := by
      simp only [roundPrecision,pow_add]
    _ ≤ C := Nat.div_mul_le_self _ _

/-- One complete execution preserves the entire feasible-state family and
has the quartic order bound, except on at most a `2^(-b)` fraction of tapes. -/
theorem constructRandomized_correct (G : EdgeListGraph k n) (b : ℕ) :
    CorrectWithError G.toGraph b (constructRandomized G b) := by
  let N := 2*(k+n)
  let e := roundPrecision N b
  let t := principalWidth N e
  let C := Fintype.card (Seed (roundBits N b))
  let p := C/2^e
  have hinit : ((0+2*(k+n))*2^(0+2*(k+n)))*2^(b+1) ≤ 2^t := by
    have h := principalBox_bound N e (0+2*(k+n)) (by unfold N; omega)
    exact (Nat.mul_le_mul_left _ (two_pow_mono (show b+1 ≤ e+2 by unfold e roundPrecision; omega))).trans h
  change CorrectWithError G.toGraph b (runWithInitialization (canonicalInput G) t N (globalAttempt N b))
  rw [← canonicalInput_toGraph G]
  apply correct_of_initialized_reductions (canonicalInput G) t N p b (by unfold N; omega) hinit
  · intro r hr H hG hN hlarge
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (globalAttempt_error N b r H hG hN hlarge)
  · exact round_budget N b C

section TapeBudget

private theorem budget_const (c : ℕ) : PolynomialBudget (fun _ _ => c) := by
  refine ⟨c,0,?_⟩
  simp

private theorem budget_order : PolynomialBudget (fun N _ => N) := by
  refine ⟨1,1,?_⟩
  intro N b
  simp only [one_mul,pow_one]
  omega

private theorem budget_precision : PolynomialBudget (fun _ b => b) := by
  refine ⟨1,1,?_⟩
  intro N b
  simp only [one_mul,pow_one]
  omega

private theorem budget_add {f g : ℕ → ℕ → ℕ}
    (hf : PolynomialBudget f) (hg : PolynomialBudget g) :
    PolynomialBudget (fun N b => f N b+g N b) := by
  obtain ⟨C,D,hC⟩ := hf
  obtain ⟨E,F,hE⟩ := hg
  refine ⟨C+E,max D F,?_⟩
  intro N b
  have hD : (N+b+1)^D ≤ (N+b+1)^(max D F) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hF : (N+b+1)^F ≤ (N+b+1)^(max D F) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc
    _ ≤ C*(N+b+1)^D+E*(N+b+1)^F := Nat.add_le_add (hC N b) (hE N b)
    _ ≤ C*(N+b+1)^(max D F)+E*(N+b+1)^(max D F) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hD) (Nat.mul_le_mul_left _ hF)
    _ = _ := by ring

private theorem budget_mul {f g : ℕ → ℕ → ℕ}
    (hf : PolynomialBudget f) (hg : PolynomialBudget g) :
    PolynomialBudget (fun N b => f N b*g N b) := by
  obtain ⟨C,D,hC⟩ := hf
  obtain ⟨E,F,hE⟩ := hg
  refine ⟨C*E,D+F,?_⟩
  intro N b
  calc
    _ ≤ (C*(N+b+1)^D)*(E*(N+b+1)^F) := Nat.mul_le_mul (hC N b) (hE N b)
    _ = _ := by rw [pow_add]; ring

private theorem budget_log {f : ℕ → ℕ → ℕ} (hf : PolynomialBudget f) :
    PolynomialBudget (fun N b => Nat.log2 (f N b)) := by
  obtain ⟨C,D,h⟩ := hf
  exact ⟨C,D,fun N b => (Nat.log2_le_self _).trans (h N b)⟩

private theorem budget_rounds {f : ℕ → ℕ → ℕ} (hf : PolynomialBudget f) :
    PolynomialBudget (fun N b => reductionRounds (f N b)) := by
  unfold reductionRounds
  exact budget_mul (budget_add hf (budget_const 1))
    (budget_add (budget_mul hf hf) (budget_const 1))

/-- The uniform tape has polynomial length in the input order and error
bits. This is a random-bit bound, independent of the cost of processing it. -/
theorem constructionBits_polynomial : PolynomialBudget constructionBits := by
  have hM : PolynomialBudget (fun N _ => 2*N) := budget_mul (budget_const 2) budget_order
  have hR : PolynomialBudget (fun N _ => reductionRounds (2*N)) := budget_rounds hM
  have he : PolynomialBudget (fun N b => roundPrecision (2*N) b) :=
    budget_add (budget_add budget_precision (budget_const 1))
      (budget_add (budget_log (budget_add hR (budget_const 1))) (budget_const 1))
  have hRank : PolynomialBudget (fun N _ => rankCap (2*N)) :=
    budget_mul (budget_mul hM hM) (budget_add (budget_mul (budget_const 2) hM) (budget_const 1))
  have ht : PolynomialBudget (fun N b => principalWidth (2*N) (roundPrecision (2*N) b)) := by
    unfold principalWidth boxWidth
    exact budget_add (budget_add (budget_mul (budget_const 2) hM)
      (budget_add (budget_log (budget_add (budget_add (budget_mul (budget_const 2) hM) hRank)
        (budget_const 1))) (budget_const 1))) (budget_add he (budget_const 2))
  have ha : PolynomialBudget (fun N _ => isolationWidth (2*N)) := by
    unfold isolationWidth boxWidth isolationCap
    have hIso := budget_mul (budget_mul (budget_mul hM hM)
      (budget_add (budget_mul (budget_const 2) hM)
        (budget_mul (budget_mul (budget_const 2) hM) hM))) (budget_const 2)
    exact budget_add (budget_log (budget_add hIso (budget_const 1))) (budget_const 1)
  have hL : PolynomialBudget (fun N b => retryCount (roundPrecision (2*N) b)) :=
    budget_add he (budget_const 3)
  have hQuery : PolynomialBudget (fun N _ => queryCap (2*N)) :=
    budget_mul (budget_add (budget_const 1) (budget_mul (budget_mul (budget_const 2) hM) hM))
      (budget_add hM hRank)
  have hc : PolynomialBudget (fun N b => multiplierWidth (2*N) (roundPrecision (2*N) b)) := by
    unfold multiplierWidth boxWidth
    exact budget_add (budget_add (budget_log (budget_add (budget_mul hL hQuery) (budget_const 1)))
      (budget_const 1)) (budget_add he (budget_const 3))
  have hMM := budget_mul hM hM
  have hDouble := budget_mul (budget_const 2) hM
  have hBlock := budget_add (budget_mul hMM ht) (budget_add
    (budget_mul hL (budget_add (budget_mul hMM ha) (budget_mul hMM hc)))
    (budget_mul (budget_mul hDouble hDouble) ht))
  have hBlock' : PolynomialBudget (fun N b => roundBits (2*N) b) := by
    simpa only [roundBits,attemptBits,zero_add] using hBlock
  unfold constructionBits
  simp only [zero_add]
  exact budget_add (budget_mul hMM ht) (budget_mul hR hBlock')

end TapeBudget

end MMN.RandomizedQuartic
