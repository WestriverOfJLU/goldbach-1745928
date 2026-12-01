import Goldbach174602.Reduction

namespace Goldbach174602

open Filter

noncomputable def refinedExponent : ℝ := 93241 / 125000
noncomputable def refinedCountExponent : ℝ := 372997 / 500000
noncomputable def refinedL : ℝ := 520025515 / 100000000
noncomputable def refinedJ : ℝ := 473563690 / 1000000000
noncomputable def refinedK : ℝ := 678273257 / 100000000

/-- The unrounded endpoints preserve the signs in the marked sum. -/
theorem refinedL_lt_transcript_signed : refinedL < transcriptEndpoints.signed := by
  norm_num [refinedL, transcriptEndpoints, MarkedCounts.signed]

theorem correction_endpoint_lt_refinedJ :
    (396966088350619 / 838252800000000 : ℝ) < refinedJ := by
  norm_num [refinedJ]

theorem four_mark_endpoint_lt_refinedK :
    (287597313627080056845369 / 42220962575000000000000 : ℝ) -
      14492987501 / 500000000000 < refinedK := by
  norm_num [refinedK]

private theorem log_upper_from_five_terms {b z u : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (he : (1 + z) / (1 - z) = 1 / b)
    (hu : (∑ i ∈ Finset.range 5, z ^ (2 * i + 1) / (2 * i + 1)) +
      z ^ (2 * 5 + 1) / (1 - z ^ 2) < u / 2) :
    Real.log (1 / b) < u := by
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ 5
  rw [he] at h
  linarith only [h, hu]

theorem refined_ordinary_margin :
    (198819 / 100000 : ℝ) < refinedL - refinedK * refinedJ := by
  norm_num [refinedL, refinedK, refinedJ]

theorem refined_restricted_margin : (1 / 400000 : ℝ) <
    refinedL - refinedK * refinedJ - refinedK * Real.log (1 / refinedExponent) := by
  have hlog : Real.log (1 / refinedExponent) < (29312620 / 100000000 : ℝ) := by
    apply log_upper_from_five_terms (z := 31759 / 218241) (by norm_num) (by norm_num)
    · norm_num [refinedExponent]
    · norm_num [Finset.sum_range_succ]
  have h := mul_lt_mul_of_pos_left hlog (by norm_num [refinedK] : 0 < refinedK)
  norm_num [refinedL, refinedK, refinedJ] at h ⊢
  linarith only [h]

theorem refined_count_margin : (3 / 5000 : ℝ) <
    refinedL - refinedK * refinedJ - refinedK * Real.log (1 / refinedCountExponent) := by
  have hlog : Real.log (1 / refinedCountExponent) < (29303773 / 100000000 : ℝ) := by
    apply log_upper_from_five_terms (z := 127003 / 872997) (by norm_num) (by norm_num)
    · norm_num [refinedCountExponent]
    · norm_num [Finset.sum_range_succ]
  have h := mul_lt_mul_of_pos_left hlog (by norm_num [refinedK] : 0 < refinedK)
  norm_num [refinedL, refinedK, refinedJ] at h ⊢
  linarith only [h]

/-- The V6 analytic estimates with sharper endpoints at a fixed exponent. -/
structure RefinedAnalyticBounds (b : ℝ) : Prop where
  signedWeight : AsymptoticLower weightedNormalized refinedL
  highRankCorrection : AsymptoticUpper correctionNormalized (refinedK * refinedJ)
  excludedSemiprimes :
    AsymptoticUpper (excludedNormalizedAt b) (refinedK * Real.log (1 / b))

private theorem asymptoticLower_lt_liminf {f : ℕ → ℝ} {a c : ℝ}
    (h : AsymptoticLower f a) (hc : c < a) :
    (c : EReal) < liminf (fun N => (f N : EReal)) evenAtTop := by
  have : evenAtTop.NeBot := evenAtTop_neBot
  obtain ⟨n, hn⟩ := h ((a - c) / 2) (by linarith)
  let m : ℝ := a - (a - c) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hm : ∀ᶠ N in evenAtTop, (m : EReal) ≤ (f N : EReal) :=
    (EventuallyEven.eventually ⟨n, hn⟩).mono fun _ hN => EReal.coe_le_coe hN
  exact (EReal.coe_lt_coe_iff.mpr hcm).trans_le (le_liminf_of_le (by isBoundedDefault) hm)

theorem liminf_of_refinedAnalyticBounds (h : RefinedAnalyticBounds refinedExponent) :
    ((198819 / 100000 : ℝ) : EReal) <
      liminf (fun N => (ordinaryNormalized N : EReal)) evenAtTop ∧
    ((1 / 400000 : ℝ) : EReal) <
      liminf (fun N => (restrictedNormalizedAt refinedExponent N : EReal)) evenAtTop := by
  obtain ⟨ho, hr⟩ := countingReductionAt
    (by norm_num [refinedExponent]) (by norm_num [refinedExponent])
    h.signedWeight h.highRankCorrection h.excludedSemiprimes
  exact ⟨asymptoticLower_lt_liminf ho refined_ordinary_margin,
    asymptoticLower_lt_liminf hr refined_restricted_margin⟩

theorem retained_count_of_refinedAnalyticBounds (h : RefinedAnalyticBounds refinedCountExponent) :
    ((3 / 5000 : ℝ) : EReal) <
      liminf (fun N => (restrictedNormalizedAt refinedCountExponent N : EReal)) evenAtTop := by
  have hcount := (countingReductionAt
    (by norm_num [refinedCountExponent]) (by norm_num [refinedCountExponent])
    h.signedWeight h.highRankCorrection h.excludedSemiprimes).2
  exact asymptoticLower_lt_liminf hcount refined_count_margin

theorem representation_of_refinedAnalyticBounds (h : RefinedAnalyticBounds refinedExponent) :
    EventuallyEven fun N => ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ refinedExponent := by
  have hr := (countingReductionAt
    (by norm_num [refinedExponent]) (by norm_num [refinedExponent])
    h.signedWeight h.highRankCorrection h.excludedSemiprimes).2
  obtain ⟨n, hn⟩ := hr (1 / 400000) (by norm_num)
  exact representation_of_positive_restricted ⟨n, fun N hN he =>
    (sub_pos.mpr refined_restricted_margin).trans_le (hn N hN he)⟩

end Goldbach174602
