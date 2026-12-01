import Goldbach1745928.ExactGridSoundness
import Goldbach1745928.RefinedBound

open Finset
open scoped Classical

namespace Goldbach1745928

open CorrectionGeometry CorrectionGeometry.ExactGrid

noncomputable def remainderOccupation (N m : ℕ) : List ℕ :=
  let c := factorClasses N m
  [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]

private theorem five_counts_eq_length (c : List (Fin 5)) :
    c.count 0 + c.count 1 + c.count 2 + c.count 3 + c.count 4 = c.length := by
  induction c with
  | nil => decide
  | cons a as ih => fin_cases a <;> simp at * <;> omega

theorem remainderOccupation_sum (N m : ℕ) : (remainderOccupation N m).sum = omegaCount m := by
  have h := five_counts_eq_length (factorClasses N m)
  simp only [factorClasses, List.length_map] at h
  simpa [remainderOccupation, omegaCount, factorClasses, add_assoc] using h

noncomputable def correctionPrimes (N : ℕ) (c : ℕ × List ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun p =>
    weightApplies N p ∧ (omegaCount (N - p), remainderOccupation N (N - p)) = c

private noncomputable def correctionCases : Finset (ℕ × List ℕ) := correctionGridCases.toFinset

private theorem correctionAt_as_occupation_sum (N p : ℕ) (hN : 2 ≤ N) :
    correctionAt N p = ∑ c ∈ correctionCases, if weightApplies N p ∧
      (omegaCount (N - p), remainderOccupation N (N - p)) = c then
      ((occupationWeight c.2).toNat : ℤ) else 0 := by
  classical
  let m := N - p
  let k := omegaCount m
  let v := remainderOccupation N m
  change correctionAt N p = ∑ c ∈ correctionCases, if weightApplies N p ∧ (k, v) = c then
    ((occupationWeight c.2).toNat : ℤ) else 0
  by_cases hw : weightApplies N p
  · simp only [hw, true_and]
    rw [Finset.sum_ite_eq]
    have he : weightAt N p = occupationWeight v := by
      simp [weightAt, hw, v, m, remainderOccupation, occupationWeight]
    rw [correctionAt, he]
    change correction k (occupationWeight v) = _
    have hkhi : k ≤ 11 := rough_rank_le_eleven hN hw.2.2.1 (Nat.sub_le ..) hw.2.2.2.2
    have hmem : (k, v) ∈ correctionCases ↔ 3 ≤ k := by
      rw [correctionCases, List.mem_toFinset, correctionGridCases_mem]
      have hlen : v.length = 5 := rfl
      have hsum : v.sum = k := remainderOccupation_sum N m
      simp [hlen, hsum, hkhi]
    simp only [hmem, correction]
    split_ifs
    · omega
    · rfl
  · simp [correctionAt, weightAt, correction, hw]

/-- V7 §6 partitions the high-rank correction by the five occupations of
the actual squarefree rough remainders. Each prime summand is counted once. -/
theorem correctionSum_eq_occupation_counts {N : ℕ} (hN : 2 ≤ N) :
    correctionSum N = ∑ c ∈ correctionGridCases.toFinset,
      ((occupationWeight c.2).toNat : ℤ) * ((correctionPrimes N c).card : ℤ) := by
  classical
  unfold correctionSum
  simp_rw [correctionAt_as_occupation_sum N _ hN]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter]
  simp [correctionPrimes, mul_comm]

noncomputable def correctionOccupationNormalized (c : ℕ × List ℕ) (N : ℕ) : ℝ :=
  (correctionPrimes N c).card / H N

theorem correctionNormalized_eq_occupation_counts {N : ℕ} (hN : 2 ≤ N) :
    correctionNormalized N = ∑ c ∈ correctionGridCases.toFinset,
      ((occupationWeight c.2).toNat : ℝ) / 7 * correctionOccupationNormalized c N := by
  rw [correctionNormalized, correctionSum_eq_occupation_counts hN]
  push_cast
  simp only [Finset.sum_div, correctionOccupationNormalized]
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem asymptotic_upper_mul {f : ℕ → ℝ} {a w : ℝ}
    (h : AsymptoticUpper f a) (hw : 0 ≤ w) :
    AsymptoticUpper (fun N => w * f N) (w * a) := by
  intro ε hε
  rcases hw.eq_or_lt with rfl | hwpos
  · exact ⟨0, fun _ _ _ => by simpa using hε.le⟩
  · obtain ⟨n, hn⟩ := h (ε / w) (div_pos hε hwpos)
    refine ⟨n, fun N hN he => ?_⟩
    calc
      _ ≤ w * (a + ε / w) := mul_le_mul_of_nonneg_left (hn N hN he) hwpos.le
      _ = w * a + ε := by field_simp [hwpos.ne']

private theorem asymptotic_upper_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (h : ∀ i ∈ s, AsymptoticUpper (f i) (a i)) :
    AsymptoticUpper (fun N => ∑ i ∈ s, f i N) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun ε hε => ⟨0, fun _ _ _ => by simpa using hε.le⟩
  | @insert i s hi ih =>
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨n₁, hn₁⟩ := h i (Finset.mem_insert_self ..) (ε / 2) hhalf
    obtain ⟨n₂, hn₂⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) (ε / 2) hhalf
    refine ⟨max n₁ n₂, fun N hN he => ?_⟩
    simp only [Finset.sum_insert hi]
    linarith only [hn₁ N ((le_max_left ..).trans hN) he, hn₂ N ((le_max_right ..).trans hN) he]

/-- The upper bounds for the individual unlabelled prime-product counts
combine to bound the full normalized correction by the geometric integral. -/
theorem correctionUpper_of_occupations {K : ℝ}
    (h : ∀ c ∈ correctionGridCases, AsymptoticUpper (correctionOccupationNormalized c)
      (K * occupationRegionMass c.1 c.2 / (occupationFactorials c.2 : ℝ))) :
    AsymptoticUpper correctionNormalized (K * correctionIntegral) := by
  let w := fun c : ℕ × List ℕ => ((occupationWeight c.2).toNat : ℝ) / 7
  have hcases : ∀ c ∈ correctionGridCases.toFinset,
      AsymptoticUpper (fun N => w c * correctionOccupationNormalized c N)
        (K * weightedOccupationIntegral c.1 c.2) := by
    intro c hc
    have hb := asymptotic_upper_mul (h c (List.mem_toFinset.mp hc))
      (show 0 ≤ w c by dsimp [w]; positivity)
    have he : w c * (K * occupationRegionMass c.1 c.2 / (occupationFactorials c.2 : ℝ)) =
        K * weightedOccupationIntegral c.1 c.2 := by
      unfold w weightedOccupationIntegral
      ring
    rwa [he] at hb
  have hs := asymptotic_upper_sum correctionGridCases.toFinset _ _ hcases
  rw [← Finset.mul_sum, List.sum_toFinset _ correctionGridCases_nodup] at hs
  change AsymptoticUpper _ (K * correctionIntegral) at hs
  intro ε hε
  obtain ⟨n, hn⟩ := hs ε hε
  refine ⟨max 2 n, fun N hN he => ?_⟩
  change correctionNormalized N ≤ _
  rw [correctionNormalized_eq_occupation_counts ((le_max_left ..).trans hN)]
  exact hn N ((le_max_right ..).trans hN) he

end Goldbach1745928
