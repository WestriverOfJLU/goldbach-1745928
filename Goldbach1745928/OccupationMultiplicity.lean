import Goldbach1745928.CorrectionCounting
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped Classical

namespace Goldbach1745928

open CorrectionGeometry

noncomputable def occupationFactors (N m : ℕ) (i : Fin 5) : List ℕ :=
  m.primeFactorsList.filter fun q => factorClass N q == i

private noncomputable def occupationArrangements (N m : ℕ) : Finset (Fin 5 → List ℕ) :=
  Fintype.piFinset fun i => (occupationFactors N m i).permutations.toFinset

private def flattenArrangement (f : Fin 5 → List ℕ) : List ℕ :=
  f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

/-- Labelled factor lists in the same fixed band order as the simplex grid. -/
noncomputable def labelledOccupationFactors (N m : ℕ) : Finset (List ℕ) :=
  (occupationArrangements N m).image flattenArrangement

private theorem parts_perm {N m : ℕ} {f : Fin 5 → List ℕ} (hf : f ∈ occupationArrangements N m)
    (i : Fin 5) : (f i).Perm (occupationFactors N m i) :=
  List.mem_permutations.mp (List.mem_toFinset.mp (Fintype.mem_piFinset.mp hf i))

private theorem class_of_mem_part {N m : ℕ} {f : Fin 5 → List ℕ} (hf : f ∈ occupationArrangements N m)
    {i : Fin 5} {q : ℕ} (hq : q ∈ f i) : factorClass N q = i :=
  beq_iff_eq.mp (List.mem_filter.mp ((parts_perm hf i).mem_iff.mp hq)).2

private theorem filter_part {N m : ℕ} {f : Fin 5 → List ℕ} (hf : f ∈ occupationArrangements N m)
    (i j : Fin 5) : (f j).filter (fun q => factorClass N q == i) = if i = j then f j else [] := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    exact List.filter_eq_self.mpr fun _ hq => beq_iff_eq.mpr (class_of_mem_part hf hq)
  · rw [if_neg he]
    exact List.filter_eq_nil_iff.mpr fun _ hq => by simp [class_of_mem_part hf hq, Ne.symm he]

private theorem filter_arrangement {N m : ℕ} {f : Fin 5 → List ℕ} (hf : f ∈ occupationArrangements N m)
    (i : Fin 5) : (flattenArrangement f).filter (fun q => factorClass N q == i) = f i := by
  simp only [flattenArrangement, List.filter_append, filter_part hf]
  fin_cases i <;> simp

private theorem length_occupationFactors (N m : ℕ) (i : Fin 5) :
    (occupationFactors N m i).length = (factorClasses N m).count i := by
  rw [occupationFactors, ← List.countP_eq_length_filter, factorClasses, List.count_eq_countP,
    List.countP_map]
  rfl

/-- For a squarefree product, fixed allocation of bands leaves exactly
the product of the factorials of the five occupation numbers. -/
theorem labelledOccupationFactors_card {N m : ℕ} (hm : Squarefree m) :
    (labelledOccupationFactors N m).card = occupationFactorials (remainderOccupation N m) := by
  rw [labelledOccupationFactors, card_image_of_injOn]
  · rw [occupationArrangements, Fintype.card_piFinset]
    have hc (i : Fin 5) : (occupationFactors N m i).permutations.toFinset.card =
        ((factorClasses N m).count i).factorial := by
      have hnd : (occupationFactors N m i).Nodup := hm.nodup_primeFactorsList.filter _
      rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hnd),
        List.length_permutations, length_occupationFactors]
    simp only [hc, Fin.prod_univ_five, occupationFactorials, remainderOccupation,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  · intro f hf g hg he
    funext i
    rw [← filter_arrangement hf i, ← filter_arrangement hg i, he]

private theorem count_occupationFactors (N m q : ℕ) (i : Fin 5) :
    (occupationFactors N m i).count q =
      if factorClass N q = i then m.primeFactorsList.count q else 0 := by
  by_cases h : factorClass N q = i
  · simp only [occupationFactors, if_pos h]
    exact List.count_filter (beq_iff_eq.mpr h)
  · rw [if_neg h]
    exact List.count_eq_zero_of_not_mem fun hq => h (beq_iff_eq.mp (List.mem_filter.mp hq).2)

theorem labelledOccupationFactors_perm {N m : ℕ} {xs : List ℕ} (hx : xs ∈ labelledOccupationFactors N m) :
    xs.Perm m.primeFactorsList := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
  apply List.perm_iff_count.mpr
  intro q
  have hp (i : Fin 5) := (List.perm_iff_count.mp (parts_perm hf i)) q
  simp only [flattenArrangement, List.count_append, hp, count_occupationFactors]
  generalize factorClass N q = i
  fin_cases i <;> simp

theorem labelledOccupationFactors_product {N m : ℕ} {xs : List ℕ} (hm : m ≠ 0)
    (hx : xs ∈ labelledOccupationFactors N m) : xs.prod = m :=
  (labelledOccupationFactors_perm hx).prod_eq.trans (Nat.prod_primeFactorsList hm)

theorem labelledOccupationFactors_slots {N m : ℕ} {xs : List ℕ} (hx : xs ∈ labelledOccupationFactors N m) :
    (xs.map fun q => (factorClass N q).val) = classSlots (remainderOccupation N m) := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hx
  have hm (i : Fin 5) : ((f i).map fun q => (factorClass N q).val) =
      List.replicate ((factorClasses N m).count i) i.val := by
    apply List.eq_replicate_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [List.length_map, (parts_perm hf i).length_eq, length_occupationFactors]
    · intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      rw [class_of_mem_part hf hq]
  simp [flattenArrangement, hm, classSlots, remainderOccupation]

noncomputable def labelledCorrectionFactors (N : ℕ) (c : ℕ × List ℕ) : Finset (List ℕ) :=
  (correctionPrimes N c).biUnion fun p => labelledOccupationFactors N (N - p)

/-- Distinct prime summands have distinct remainder products, so their
labelled factor lists are disjoint. Each fiber carries the same multiplicity. -/
theorem labelledCorrectionFactors_card (N : ℕ) (c : ℕ × List ℕ) :
    (labelledCorrectionFactors N c).card =
      (correctionPrimes N c).card * occupationFactorials c.2 := by
  unfold labelledCorrectionFactors
  rw [card_biUnion]
  · calc
      _ = ∑ p ∈ correctionPrimes N c, occupationFactorials c.2 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨_, hw, hc⟩ := mem_filter.mp hp
        rw [labelledOccupationFactors_card hw.2.2.2.1, (Prod.mk.inj hc).2]
      _ = _ := by simp
  · intro p hp q hq hne
    change Disjoint (labelledOccupationFactors N (N - p)) (labelledOccupationFactors N (N - q))
    rw [Finset.disjoint_left]
    intro xs hp' hq'
    have hpN : p < N := mem_range.mp (mem_filter.mp hp).1
    have hqN : q < N := mem_range.mp (mem_filter.mp hq).1
    have hprod := (labelledOccupationFactors_product (by omega) hp').symm.trans
      (labelledOccupationFactors_product (by omega) hq')
    exact hne (by omega)

private theorem occupationFactorials_pos (v : List ℕ) : 0 < occupationFactorials v := by
  induction v with
  | nil => decide
  | cons a as ih => exact Nat.mul_pos (Nat.factorial_pos a) ih

theorem correctionOccupationNormalized_eq_labelled {N : ℕ} (hN : 2 ≤ N) (c : ℕ × List ℕ) :
    correctionOccupationNormalized c N =
      (((labelledCorrectionFactors N c).card : ℝ) / H N) / (occupationFactorials c.2 : ℝ) := by
  have hfac : (0 : ℝ) < occupationFactorials c.2 := by exact_mod_cast occupationFactorials_pos c.2
  rw [correctionOccupationNormalized, labelledCorrectionFactors_card, Nat.cast_mul]
  field_simp [(H_pos hN).ne', hfac.ne']

/-- The geometric upper bound can use actual labelled lists directly, with
their exact multiplicity divided off before combining occupations. -/
theorem correctionUpper_of_labelled_counts {K : ℝ}
    (h : ∀ c ∈ correctionGridCases, AsymptoticUpper (fun N =>
      ((labelledCorrectionFactors N c).card : ℝ) / H N)
      (K * ExactGrid.occupationRegionMass c.1 c.2)) :
    AsymptoticUpper correctionNormalized (K * ExactGrid.correctionIntegral) := by
  apply correctionUpper_of_occupations
  intro c hc ε hε
  have hfac : (0 : ℝ) < occupationFactorials c.2 := by exact_mod_cast occupationFactorials_pos c.2
  obtain ⟨n, hn⟩ := h c hc (ε * (occupationFactorials c.2 : ℝ)) (mul_pos hε hfac)
  refine ⟨max 2 n, fun N hN he => ?_⟩
  change correctionOccupationNormalized c N ≤ _
  rw [correctionOccupationNormalized_eq_labelled ((le_max_left ..).trans hN)]
  calc
    _ ≤ (K * ExactGrid.occupationRegionMass c.1 c.2 + ε * (occupationFactorials c.2 : ℝ)) /
        (occupationFactorials c.2 : ℝ) :=
      div_le_div_of_nonneg_right (hn N ((le_max_right ..).trans hN) he) hfac.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hfac.ne']

end Goldbach1745928
