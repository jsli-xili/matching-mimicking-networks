/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.CutMatchingExtraction
import MMN.RandomizedQuarticTutteCertificate
import MMN.SingleCrossing

/-! Interpret weight one for the indicator of an actual cut as a
single-crossing matching on the original vertex set. -/

namespace MMN.RandomizedQuartic
open scoped BigOperators

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The weight of an unordered edge is one if it crosses the cut. -/
noncomputable def cutIndicator {U : Type*} (B : Set U) : Sym2 U → ℕ := by
  classical
  exact Sym2.lift ⟨fun u v => if u ∈ B ↔ v ∈ B then 0 else 1, fun u v => by
    by_cases hu : u ∈ B <;> by_cases hv : v ∈ B <;> simp [hu, hv]⟩

@[simp]
theorem cutIndicator_map_subtype (D Y : Set V) (e : Sym2 Y) :
    cutIndicator D (Sym2.map Subtype.val e) = cutIndicator (Subtype.val ⁻¹' D : Set Y) e := by
  induction e using Sym2.ind with
  | h u v => rfl

private theorem perfectMatching_partner {U : Type*} {G : SimpleGraph U}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ f : U → U, Function.Involutive f ∧ ∀ u, M.Adj u (f u) := by
  classical
  choose f h huniq using SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  exact ⟨f, fun u => (huniq (f u) u (h u).symm).symm, h⟩

private theorem matching_crosses_odd
    {G : SimpleGraph V} {D Y : Set V} (hD : D ⊆ Y) (hodd : Odd D.ncard)
    {f : Y → Y} (hff : Function.Involutive f)
    (hf : ∀ u : Y, (G.induce Y).Adj u (f u)) :
    ∃ a : Y, (a : V) ∈ D ∧ (f a : V) ∉ D := by
  classical
  by_contra! h
  let g (v : D) : D := ⟨f ⟨v, hD v.property⟩, h ⟨v, hD v.property⟩ v.property⟩
  have hgg : Function.Involutive g := by
    intro v
    apply Subtype.ext
    exact congrArg (fun u : Y => (u : V)) (hff ⟨v, hD v.property⟩)
  have hg (v : D) : (G.induce D).Adj v (g v) := hf ⟨v, hD v.property⟩
  obtain ⟨M, hM⟩ := (hasPerfectMatching_iff_involution (G.induce D)).mpr ⟨g, hgg, hg⟩
  let : Fintype D := Fintype.ofFinite D
  have heven := hM.even_card
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private theorem crossing_term
    {G : SimpleGraph V} {D Y : Set V} (M : (G.induce Y).Subgraph)
    {u v : Y} (h : M.Adj u v) (hu : (u : V) ∈ D) (hv : (v : V) ∉ D) :
    cutIndicator (Subtype.val ⁻¹' D : Set Y) s(u,v) * matchingMultiplicity M s(u,v) = 1 := by
  classical
  simp [cutIndicator, matchingMultiplicity, SimpleGraph.Subgraph.mem_edgeSet, h, hu, hv]

/-- Any matching of a state containing the odd set has cut weight at least one. -/
theorem oddCut_weight_pos {G : SimpleGraph V} {D Y : Set V}
    [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hodd : Odd D.ncard)
    (M : (G.induce Y).Subgraph) (hM : M.IsPerfectMatching) :
    1 ≤ edgeMultiplicityWeight (cutIndicator (Subtype.val ⁻¹' D : Set Y))
      (matchingMultiplicity M) := by
  classical
  obtain ⟨f, hff, hf⟩ := perfectMatching_partner hM
  obtain ⟨u, hu, hfu⟩ := matching_crosses_odd hD hodd hff (fun u => (hf u).adj_sub)
  unfold edgeMultiplicityWeight
  rw [← crossing_term M (hf u) hu hfu]
  exact Finset.single_le_sum
    (f := fun e => cutIndicator (Subtype.val ⁻¹' D : Set Y) e * matchingMultiplicity M e)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s(u, f u))

/-- A perfect matching of cut weight one gives the ambient single-crossing
matching used by the root quotient. -/
theorem singleCrossingMatching_of_cutWeight_one {G : SimpleGraph V} {D Y : Set V}
    [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hodd : Odd D.ncard)
    (M : (G.induce Y).Subgraph) (hM : M.IsPerfectMatching)
    (hweight : edgeMultiplicityWeight (cutIndicator (Subtype.val ⁻¹' D : Set Y))
      (matchingMultiplicity M) = 1) :
    SingleCrossingMatching G D Y := by
  classical
  obtain ⟨f, hff, hf⟩ := perfectMatching_partner hM
  obtain ⟨a, ha, hfa⟩ := matching_crosses_odd hD hodd hff (fun u => (hf u).adj_sub)
  let g (u : V) : V := if hu : u ∈ Y then f ⟨u, hu⟩ else u
  have hg (u : V) (hu : u ∈ Y) : g u = (f ⟨u, hu⟩ : V) := dif_pos hu
  have hgg : Function.Involutive g := by
    intro u
    by_cases hu : u ∈ Y
    · rw [hg u hu, hg _ (f ⟨u, hu⟩).property]
      exact congrArg Subtype.val (hff ⟨u, hu⟩)
    · have he : g u = u := dif_neg hu
      rw [he, he]
  refine ⟨g, hgg, fun u hu => ?_, a, ha, ?_, ?_⟩
  · rw [hg u hu]
    exact ⟨(hf ⟨u, hu⟩).adj_sub, (f ⟨u, hu⟩).property⟩
  · rwa [hg _ a.property]
  · intro u hu hgu
    let b : Y := ⟨u, hD hu⟩
    have hfb : (f b : V) ∉ D := by
      rwa [hg u (hD hu)] at hgu
    let term (e : Sym2 Y) :=
      cutIndicator (Subtype.val ⁻¹' D : Set Y) e * matchingMultiplicity M e
    have hta : term s(a, f a) = 1 := crossing_term M (hf a) ha hfa
    have htb : term s(b, f b) = 1 := crossing_term M (hf b) hu hfb
    have eqEdge : s(b, f b) = s(a, f a) := by
      by_contra hne
      have hsum : ∑ e, term e = 1 := hweight
      have herb := Finset.sum_erase_add (s := Finset.univ) (f := term)
        (Finset.mem_univ s(a, f a))
      have hle : term s(b, f b) ≤ ∑ e ∈ Finset.univ.erase s(a, f a), term e :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hne])
      omega
    rcases (Sym2.eq_iff.mp eqEdge) with h | h
    · exact congrArg Subtype.val h.1
    · exact (hfa (h.1 ▸ hu)).elim

/-- A given single-crossing partner function supplies a perfect matching of
weight one on the induced state. -/
theorem cutWeight_one_of_singleCrossingMatching {G : SimpleGraph V} {D Y : Set V}
    [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hcross : SingleCrossingMatching G D Y) :
    ∃ M : (G.induce Y).Subgraph, M.IsPerfectMatching ∧
      edgeMultiplicityWeight (cutIndicator (Subtype.val ⁻¹' D : Set Y))
        (matchingMultiplicity M) = 1 := by
  classical
  obtain ⟨f, hff, hf, a, ha, hfa, huniq⟩ := hcross
  let g (u : Y) : Y := ⟨f u, (hf u u.property).2⟩
  have hg : Function.Involutive g := fun u => Subtype.ext (hff u)
  let M : (G.induce Y).Subgraph :=
    { verts := Set.univ
      Adj := fun u v => g u = v
      adj_sub := by
        intro u v huv
        change g u = v at huv
        rw [← huv]
        exact (hf u u.property).1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v huv => by
        change g u = v at huv
        change g v = u
        rw [← huv, hg]⟩ }
  have hM : M.IsPerfectMatching :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun u =>
      ⟨g u, rfl, fun _ (h : g u = _) => h.symm⟩)
  let b : Y := ⟨a, hD ha⟩
  refine ⟨M, hM, ?_⟩
  unfold edgeMultiplicityWeight
  rw [Finset.sum_eq_single s(b, g b)]
  · exact crossing_term M (rfl : M.Adj b (g b)) ha hfa
  · intro e _ hne
    induction e using Sym2.ind with
    | h u v =>
      by_cases he : s(u,v) ∈ M.edgeSet
      · have hv' : g u = v := he
        have hu' : g v = u := by rw [← hv', hg]
        by_cases hu : (u : V) ∈ D <;> by_cases hv : (v : V) ∈ D
        · simp [cutIndicator, hu, hv]
        · have hb : u = b := Subtype.ext (huniq u hu (by
            change (g u : V) ∉ D
            rwa [hv']))
          exact (hne (by rw [← hv', hb])).elim
        · have hb : v = b := Subtype.ext (huniq v hv (by
            change (g v : V) ∉ D
            rwa [hu']))
          exact (hne (by rw [Sym2.eq_swap, ← hu', hb])).elim
        · simp [cutIndicator, hu, hv]
      · simp [matchingMultiplicity, he]
  · simp

private theorem integerTutteMatrix_cast_rat {U : Type*} [LinearOrder U] (G : SimpleGraph U) :
    (integerTutteMatrix G).map (MvPolynomial.map (Int.castRingHom ℚ)) = tutteMatrix G := by
  classical
  ext1 u v
  by_cases ha : G.Adj u v <;> by_cases hu : u < v <;>
    simp [integerTutteMatrix, tutteMatrix, ha, hu]

private theorem integerTutteMatrix_submatrix_subtype (G : SimpleGraph V) (Y : Set V) :
    (integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val =
      (integerTutteMatrix (G.induce Y)).map (MvPolynomial.rename (R := ℤ) (Sym2.map Subtype.val)) := by
  classical
  ext1 u v
  change integerTutteMatrix G u v =
    MvPolynomial.rename (Sym2.map Subtype.val) (integerTutteMatrix (G.induce Y) u v)
  by_cases ha : G.Adj (u : V) v
  · by_cases hu : u < v
    · have hu' : (u : V) < v := hu
      simp [integerTutteMatrix, SimpleGraph.induce, ha, hu, hu', Sym2.map_mk]
    · have hu' : ¬ (u : V) < v := hu
      simp [integerTutteMatrix, SimpleGraph.induce, ha, hu, hu', Sym2.map_mk]
  · simp [integerTutteMatrix, SimpleGraph.induce, ha]

private theorem ambientPrincipalDet_rename (G : SimpleGraph V) (Y : Set V) [Fintype Y] :
    ((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det =
      MvPolynomial.rename (Sym2.map Subtype.val) (integerTutteMatrix (G.induce Y)).det := by
  classical
  rw [integerTutteMatrix_submatrix_subtype]
  exact ((MvPolynomial.rename (R := ℤ) (Sym2.map Subtype.val)).map_det
    (integerTutteMatrix (G.induce Y))).symm

private theorem integerTutteDet_cast_rat {U : Type*} [LinearOrder U] [Fintype U]
    (G : SimpleGraph U) :
    MvPolynomial.map (Int.castRingHom ℚ) (integerTutteMatrix G).det = (tutteMatrix G).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (integerTutteMatrix_cast_rat G)

private theorem exponentWeight_map_cutIndicator {D Y : Set V} (a : Sym2 Y →₀ ℕ) :
    exponentWeight (cutIndicator D) (a.mapDomain (Sym2.map Subtype.val)) =
      exponentWeight (cutIndicator (Subtype.val ⁻¹' D : Set Y)) a := by
  unfold exponentWeight
  rw [Finsupp.sum_mapDomain_index (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]
  simp_rw [cutIndicator_map_subtype]

/-- Every principal integer Tutte determinant containing an odd set has
order at least two under the actual cut scaling. -/
theorem cutDet_dvd_induced {G : SimpleGraph V} {D Y : Set V}
    [Fintype Y] [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hodd : Odd D.ncard) :
    Polynomial.X ^ 2 ∣ weightLift (cutIndicator D)
      ((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det := by
  classical
  let Z := integerTutteMatrix (G.induce Y)
  let e : Sym2 Y → Sym2 V := Sym2.map Subtype.val
  have hm := integerTutteDet_cast_rat (G.induce Y)
  apply weightLift_dvd_of_support_lower
  intro a ha
  rw [ambientPrincipalDet_rename] at ha
  obtain ⟨b, hb, hcoef⟩ := MvPolynomial.coeff_rename_ne_zero e Z.det a ha
  rw [← hb, exponentWeight_map_cutIndicator, exponentWeight_eq_multiplicity]
  have h := (integer_tutte_coeff_ne_zero (G.induce Y) Z.det hm b).mp hcoef
  simpa using coefficient_weight_lower (G.induce Y) _ 1 (oddCut_weight_pos hD hodd) b h

/-- The principal integer Tutte determinant has order exactly two if the
odd cut has a single-crossing matching on that state. -/
theorem cutDet_order_two_induced {G : SimpleGraph V} {D Y : Set V}
    [Fintype Y] [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hodd : Odd D.ncard)
    (hcross : SingleCrossingMatching G D Y) :
    let d := ((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det
    d ≠ 0 ∧ polynomialWeightOrder (cutIndicator D) d = 2 := by
  classical
  let Z := integerTutteMatrix (G.induce Y)
  let e : Sym2 Y → Sym2 V := Sym2.map Subtype.val
  let w := cutIndicator (Subtype.val ⁻¹' D : Set Y)
  obtain ⟨M, hM, hw⟩ := cutWeight_one_of_singleCrossingMatching hD hcross
  obtain ⟨b, hb, hwb⟩ := matching_weight_attained (G.induce Y) w M hM
  have hZb := (integer_tutte_coeff_ne_zero (G.induce Y) Z.det
    (integerTutteDet_cast_rat (G.induce Y)) b).mpr hb
  let d := ((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det
  change d ≠ 0 ∧ polynomialWeightOrder (cutIndicator D) d = 2
  have hdb : d.coeff (b.mapDomain e) ≠ 0 := by
    change (((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det).coeff
      (b.mapDomain e) ≠ 0
    rw [ambientPrincipalDet_rename, MvPolynomial.coeff_rename_mapDomain _
      (Sym2.map.injective Subtype.val_injective)]
    exact hZb
  have hd0 : d ≠ 0 := fun h => hdb (by simp [h])
  have hlo := ((pow_X_dvd_iff_order (weightLift (cutIndicator D) d) 2).mp
    (cutDet_dvd_induced (G := G) hD hodd)).resolve_left (weightLift_ne_zero _ d hd0)
  have hhi := (polynomialWeightOrder_spec (cutIndicator D) d hd0).2 _ hdb
  change polynomialWeightOrder (cutIndicator D) d ≤
    exponentWeight (cutIndicator D) (b.mapDomain (Sym2.map Subtype.val)) at hhi
  rw [exponentWeight_map_cutIndicator, exponentWeight_eq_multiplicity, hwb, hw] at hhi
  exact ⟨hd0, le_antisymm hhi hlo⟩

/-- A degree-two coefficient of an ambient principal Tutte determinant
certifies a matching crossing the actual odd cut exactly once. -/
theorem singleCrossingMatching_of_cutPrincipalSlice {G : SimpleGraph V} {D Y : Set V}
    [Fintype Y] [Fintype (Sym2 Y)] (hD : D ⊆ Y) (hodd : Odd D.ncard)
    (h : weightSlice (cutIndicator D) 2
      ((integerTutteMatrix G).submatrix (Subtype.val : Y → V) Subtype.val).det ≠ 0) :
    SingleCrossingMatching G D Y := by
  classical
  let Z := integerTutteMatrix (G.induce Y)
  let e : Sym2 Y → Sym2 V := Sym2.map Subtype.val
  have hm := integerTutteDet_cast_rat (G.induce Y)
  rw [ambientPrincipalDet_rename] at h
  obtain ⟨a, ha, hw⟩ := (weightSlice_ne_zero_iff _ _ _).mp h
  obtain ⟨b, hb, hcoef⟩ := MvPolynomial.coeff_rename_ne_zero e Z.det a ha
  rw [← hb, exponentWeight_map_cutIndicator] at hw
  have hslice : weightSlice (cutIndicator (Subtype.val ⁻¹' D : Set Y)) 2 Z.det ≠ 0 :=
    (weightSlice_ne_zero_iff _ _ _).mpr ⟨b, hcoef, hw⟩
  obtain ⟨M, hM, hweight⟩ := singleCrossing_of_cutSlice (G.induce Y) _ Z.det hm
    (oddCut_weight_pos hD hodd) hslice
  exact singleCrossingMatching_of_cutWeight_one hD hodd M hM hweight

end MMN.RandomizedQuartic
