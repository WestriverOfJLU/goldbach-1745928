import Goldbach1745928.ExactGridSoundness
import Goldbach1745928.ExactGridArithmetic
import Goldbach1745928.ExactGridManuscript
import Goldbach1745928.CorrectionCounting

open MeasureTheory

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

/-- The geometric high-rank correction in V6 is strictly below 0.473556412. -/
theorem correctionIntegral_lt_tighter : correctionIntegral < 473556412 / 1000000000 := by
  have h := exactGridTotal_tighter_checked
  cases hr : exactGridTotal with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    have hrat : r < (473556412 : ℚ) / 1000000000 := by simpa using h
    have hreal := (Rat.cast_lt (K := ℝ)).mpr hrat
    exact (exactGridTotal_sound hr).trans_lt (by simpa using hreal)

theorem correctionIntegral_lt_J₀ : correctionIntegral < J₀ :=
  correctionIntegral_lt_tighter.trans (by norm_num [J₀])

theorem correctionIntegral_lt_refinedJ : correctionIntegral < refinedJ :=
  correctionIntegral_lt_tighter.trans (by norm_num [refinedJ])

/-- The certificate applies directly to the integration domains in V6 §6. -/
theorem manuscriptCorrection_lt_tighter :
    (correctionGridCases.map (fun c =>
      ((occupationWeight c.2).toNat : ℝ) / (7 * (occupationFactorials c.2 : ℝ)) *
        (∫ t in manuscriptRegion (occupationSlot c.1 c.2), reciprocalDensity t))).sum <
      473556412 / 1000000000 := by
  have he : correctionIntegral = (correctionGridCases.map (fun c =>
      ((occupationWeight c.2).toNat : ℝ) / (7 * (occupationFactorials c.2 : ℝ)) *
        (∫ t in manuscriptRegion (occupationSlot c.1 c.2), reciprocalDensity t))).sum := by
    unfold correctionIntegral
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    obtain ⟨k, hk, hd⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
    unfold weightedOccupationIntegral
    rw [occupationRegionMass_eq_manuscript (by omega) hv]
  exact he ▸ correctionIntegral_lt_tighter

end Goldbach1745928.CorrectionGeometry.ExactGrid

namespace Goldbach1745928

open Filter CorrectionGeometry CorrectionGeometry.ExactGrid

/-- The per-occupation prime-product bounds suffice for the high-rank
correction estimate in the V7 theorem. -/
theorem refinedCorrectionUpper_of_occupations
    (h : ∀ c ∈ correctionGridCases, AsymptoticUpper (correctionOccupationNormalized c)
      (refinedK * occupationRegionMass c.1 c.2 / (occupationFactorials c.2 : ℝ))) :
    AsymptoticUpper correctionNormalized (refinedK * refinedJ) := by
  have hK : 0 ≤ refinedK := by norm_num [refinedK]
  have hbound := mul_le_mul_of_nonneg_left correctionIntegral_lt_refinedJ.le hK
  intro ε hε
  obtain ⟨n, hn⟩ := correctionUpper_of_occupations h ε hε
  exact ⟨n, fun N hN he => (hn N hN he).trans (add_le_add_left hbound _)⟩

noncomputable def exactGridExponent : ℝ := 745923 / 1000000

theorem exactGrid_restricted_margin : (3 / 500000 : ℝ) <
    refinedL - refinedK * correctionIntegral - refinedK * Real.log (1 / exactGridExponent) := by
  have hlog : Real.log (1 / exactGridExponent) < (29313291 / 100000000 : ℝ) := by
    apply log_upper_from_five_terms (z := 254077 / 1745923) (by norm_num) (by norm_num)
    · norm_num [exactGridExponent]
    · norm_num [Finset.sum_range_succ]
  have hK : 0 < refinedK := by norm_num [refinedK]
  have hcost := mul_lt_mul_of_pos_left correctionIntegral_lt_tighter hK
  have hbad := mul_lt_mul_of_pos_left hlog hK
  norm_num [refinedL, refinedK] at hcost hbad ⊢
  linarith only [hcost, hbad]

/-- Once the actual-count estimates are supplied, the exact grid integral
and the V6 marked endpoints give the stronger exponent. -/
theorem liminf_of_exactGrid_analyticBounds
    (hL : AsymptoticLower weightedNormalized refinedL)
    (hJ : AsymptoticUpper correctionNormalized (refinedK * correctionIntegral))
    (hB : AsymptoticUpper (excludedNormalizedAt exactGridExponent)
      (refinedK * Real.log (1 / exactGridExponent))) :
    ((3 / 500000 : ℝ) : EReal) <
      liminf (fun N => (restrictedNormalizedAt exactGridExponent N : EReal)) evenAtTop := by
  have h := (countingReductionAt (by norm_num [exactGridExponent])
    (by norm_num [exactGridExponent]) hL hJ hB).2
  exact asymptoticLower_lt_liminf h exactGrid_restricted_margin

end Goldbach1745928
