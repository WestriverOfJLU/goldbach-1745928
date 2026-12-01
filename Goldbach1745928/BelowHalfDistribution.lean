import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional
import MathlibNt.AnalyticNumberTheory.LargeSieve.DirectConductorWeight
import MathlibNt.AnalyticNumberTheory.LargeSieve.ImprimitiveConductorWeightLinear
import Mathlib.Tactic

open Finset Filter

namespace Goldbach1745928.BelowHalfDistribution

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.LargeSieve

/-- The interval discrepancy with the total prime count as main term.
Both endpoint counts are inclusive, so the interval is (lo, hi]. -/
noncomputable def discrepancy (lo hi q l : ℕ) : ℝ :=
  ((primesInAP hi q l : ℝ) - (primesInAP lo q l : ℝ)) -
    ((primesInAP hi 1 0 : ℝ) - (primesInAP lo 1 0 : ℝ)) / q.totient

private theorem abs_ap_error_le_prefix {y N q l : ℕ} (hy : y ≤ N)
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |standardPrimeAPError y q l| ≤ standardPrimeAPPrefixMaxError N q := by
  refine (abs_standardPrimeAPError_le_max hl).trans ?_
  unfold standardPrimeAPPrefixMaxError
  exact Finset.le_max' ((range (N + 1)).image (fun z => standardPrimeAPMaxError z q)) _
    (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (Nat.lt_succ_of_le hy), rfl⟩)

private theorem discrepancy_abs_le_prefix {lo hi N q l : ℕ} (hlo : lo ≤ N) (hhi : hi ≤ N)
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |discrepancy lo hi q l| ≤
      2 * standardPrimeAPPrefixMaxError N q +
        2 * standardPrimeAPPrefixMaxError N 1 * (q.totient : ℝ)⁻¹ := by
  have hunit : 0 ∈ AnalyticNumberTheory.Sieve.unitResidues 1 := by
    simp [AnalyticNumberTheory.Sieve.unitResidues]
  have hform : discrepancy lo hi q l =
      (standardPrimeAPError hi q l - standardPrimeAPError lo q l) -
        (standardPrimeAPError hi 1 0 - standardPrimeAPError lo 1 0) / q.totient := by
    simp only [discrepancy, standardPrimeAPError, Nat.totient_one, Nat.cast_one, div_eq_mul_inv]
    ring
  have hA : |standardPrimeAPError hi q l - standardPrimeAPError lo q l| ≤
      2 * standardPrimeAPPrefixMaxError N q := by
    apply (abs_sub _ _).trans
    linarith only [abs_ap_error_le_prefix hlo hl, abs_ap_error_le_prefix hhi hl]
  have hB : |standardPrimeAPError hi 1 0 - standardPrimeAPError lo 1 0| ≤
      2 * standardPrimeAPPrefixMaxError N 1 := by
    apply (abs_sub _ _).trans
    linarith only [abs_ap_error_le_prefix hlo hunit, abs_ap_error_le_prefix hhi hunit]
  rw [hform]
  refine (abs_sub _ _).trans (add_le_add hA ?_)
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (q.totient : ℝ) by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hB (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Finite reduction of the signed interval error to the classical
prefix-maximal error, using q=1 to pay for changing the main term. -/
theorem weighted_abs_le_prefix {lo hi N Q : ℕ} (hlo : lo ≤ N) (hhi : hi ≤ N)
    (hQ : 1 ≤ Q) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q)
    (w : ℕ → ℝ) (a : ℕ → ℕ) (hw : ∀ q ∈ S, |w q| ≤ 1)
    (ha : ∀ q ∈ S, a q ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |∑ q ∈ S, w q * discrepancy lo hi q (a q)| ≤
      2 * (1 + conductorHarmonicFactor Q ^ 2) *
        ∑ q ∈ Icc 1 Q, standardPrimeAPPrefixMaxError N q := by
  let e := standardPrimeAPPrefixMaxError N
  have he : ∀ q, 0 ≤ e q := standardPrimeAPPrefixMaxError_nonneg N
  have hsum : ∑ q ∈ S, e q ≤ ∑ q ∈ Icc 1 Q, e q :=
    sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => he q)
  have hone : e 1 ≤ ∑ q ∈ Icc 1 Q, e q :=
    single_le_sum (fun q _ => he q) (mem_Icc.mpr ⟨le_rfl, hQ⟩)
  have hharm : ∑ q ∈ S, (q.totient : ℝ)⁻¹ ≤ conductorHarmonicFactor Q ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hS fun q _ _ =>
      inv_nonneg.mpr (Nat.cast_nonneg _)).trans (sum_inv_totient_le_harmonic_sq Q)
  calc
    _ ≤ ∑ q ∈ S, |w q * discrepancy lo hi q (a q)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ q ∈ S, (2 * e q + 2 * e 1 * (q.totient : ℝ)⁻¹) := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw q hq)).trans
        (discrepancy_abs_le_prefix hlo hhi (ha q hq))
    _ = 2 * (∑ q ∈ S, e q) + (2 * e 1) * (∑ q ∈ S, (q.totient : ℝ)⁻¹) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (∑ q ∈ Icc 1 Q, e q) +
        (2 * (∑ q ∈ Icc 1 Q, e q)) * conductorHarmonicFactor Q ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left hone (by norm_num)) hharm
          (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          (mul_nonneg (by norm_num) (sum_nonneg fun q _ => he q)))
    _ = _ := by ring

/-- The ordinary below-half distribution branch for bounded signed
sieve coefficients, with arbitrary logarithmic saving and the exact
prime-count main term. -/
theorem signed_window_below_half {ε A : ℝ} (hε : 0 < ε) (hεmax : ε < 1 / 2) (hA : 0 < A) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      ∀ lo hi : ℕ, lo ≤ N → hi ≤ N →
      ∀ (S : Finset ℕ), S ⊆ Icc 1 (LiuWeight.liuSourceDEpsilon N ε) →
      ∀ (w : ℕ → ℝ) (a : ℕ → ℕ),
        (∀ q ∈ S, |w q| ≤ 1) →
        (∀ q ∈ S, a q ∈ AnalyticNumberTheory.Sieve.unitResidues q) →
        |∑ q ∈ S, w q * discrepancy lo hi q (a q)| ≤ C * (N : ℝ) / Real.log N ^ A := by
  obtain ⟨B, hB, C, hC, hBV⟩ :=
    Bombieri1965Richert418.standardBombieriVinogradov (A + 2) (by positivity)
  refine ⟨10 * C, by positivity, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hBV, LiuWeight.eventually_liuSourceDEpsilon_le_panModulusCutoff ε B hε hB,
    eventually_ge_atTop (2 : ℕ), hlog] with N hBVN hQwindow hN hlogN
  intro lo hi hlo hhi S hS w a hw ha
  let Q := LiuWeight.liuSourceDEpsilon N ε
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ₁ : 1 ≤ Q := by
    unfold Q LiuWeight.liuSourceDEpsilon
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hN₁ (by linarith)
  have hQN : Q ≤ N := by
    unfold Q LiuWeight.liuSourceDEpsilon
    exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hN₁ (by linarith))
  have hSum : (∑ q ∈ Icc 1 Q, standardPrimeAPPrefixMaxError N q) ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ (A + 2) :=
    (sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right hQwindow)
      (fun q _ _ => standardPrimeAPPrefixMaxError_nonneg N q)).trans (hBVN hN)
  have hH : conductorHarmonicFactor Q ≤ 1 + Real.log (N : ℝ) := by
    have hqpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hqle : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
    exact (conductorHarmonicFactor_le Q).trans (by linarith only [Real.log_le_log hqpos hqle])
  have hH₂ : 2 * (1 + conductorHarmonicFactor Q ^ 2) ≤ 10 * Real.log (N : ℝ) ^ 2 := by
    have hh : 0 ≤ conductorHarmonicFactor Q := conductorHarmonicFactor_nonneg _
    nlinarith only [sq_le_sq' (by linarith : -(1 + Real.log (N : ℝ)) ≤ conductorHarmonicFactor Q) hH,
      mul_nonneg (show 0 ≤ Real.log (N : ℝ) - 1 by linarith)
        (show 0 ≤ 2 * Real.log (N : ℝ) + 1 by linarith)]
  calc
    _ ≤ 2 * (1 + conductorHarmonicFactor Q ^ 2) *
          ∑ q ∈ Icc 1 Q, standardPrimeAPPrefixMaxError N q :=
      weighted_abs_le_prefix hlo hhi hQ₁ S hS w a hw ha
    _ ≤ (10 * Real.log (N : ℝ) ^ 2) * (C * (N : ℝ) / Real.log (N : ℝ) ^ (A + 2)) :=
      mul_le_mul hH₂ hSum (sum_nonneg fun q _ => standardPrimeAPPrefixMaxError_nonneg N q)
        (by positivity)
    _ = _ := by
      have hlp : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.rpow_add hlp, Real.rpow_ofNat]
      field_simp [hlp.ne', (Real.rpow_pos_of_pos hlp A).ne']

end Goldbach1745928.BelowHalfDistribution
