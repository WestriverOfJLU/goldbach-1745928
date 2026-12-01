import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Goldbach1745928

noncomputable def boundExponent : ℝ := 37301 / 50000
noncomputable def L₀ : ℝ := 520024 / 100000
noncomputable def K₀ : ℝ := 6783 / 1000
noncomputable def J₀ : ℝ := 473564 / 1000000

structure MarkedCounts where
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  s4 : ℝ
  s5 : ℝ
  s6 : ℝ
  s7 : ℝ
  s8 : ℝ
  s9 : ℝ
  s10 : ℝ
  sBB : ℝ

/-- Signed marked contribution in (W), before subtracting the correction. -/
noncomputable def MarkedCounts.signed (s : MarkedCounts) : ℝ :=
  (6 * s.s1 + s.s2 - 4 * s.s3 - 2 * (s.s4 + s.s5 + s.s6) - s.s7 +
    2 * s.s8 + 2 * s.s9 + s.s10 + s.sBB) / 7

/-- V6 Table 1, after including the separate saving and gains. -/
structure TableBounds (s : MarkedCounts) : Prop where
  s1 : 12475796 / 1000000 ≤ s.s1
  s2 : 6951911 / 1000000 ≤ s.s2
  s3 : s.s3 ≤ (9699736 - 4271) / 1000000
  s4 : s.s4 ≤ 3259341 / 1000000
  s5 : s.s5 ≤ 272400 / 1000000
  s6 : s.s6 ≤ 2296754 / 1000000
  s7 : s.s7 ≤ 2207973 / 1000000
  s8 : (1744428 + 17663) / 1000000 ≤ s.s8
  s9 : (1382621 + 5986) / 1000000 ≤ s.s9
  s10 : 712449 / 1000000 ≤ s.s10
  sBB : 228061 / 1000000 ≤ s.sBB

/-- Exact scalar endpoints transcribed from the four marked-component logs.
This records the outputs to check their use and rounding. -/
noncomputable def transcriptEndpoints : MarkedCounts where
  s1 := 9356847524533 / 750000000000
  s2 := 215509262438483 / 31000000000000
  s3 := 4849867909025793 / 500000000000000 - 4271466465703 / 1000000000000000
  s4 := 3259340659879813 / 1000000000000000
  s5 := 272399240070581 / 1000000000000000
  s6 := 459350772621713 / 200000000000000
  s7 := 2207972642452751 / 1000000000000000
  s8 := 872214265541087 / 500000000000000 + 1103947732167 / 62500000000000
  s9 := 1382621979308897 / 1000000000000000 + 5986965065431 / 1000000000000000
  s10 := 178112306973303 / 250000000000000
  sBB := 228061287264107 / 1000000000000000

theorem transcript_rounding : TableBounds transcriptEndpoints := by
  constructor <;> norm_num [transcriptEndpoints]

theorem signed_ge_table {s : MarkedCounts} (h : TableBounds s) :
    (3640177 / 700000 : ℝ) ≤ s.signed := by
  unfold MarkedCounts.signed
  linarith only [h.s1, h.s2, h.s3, h.s4, h.s5, h.s6, h.s7,
    h.s8, h.s9, h.s10, h.sBB]

theorem L₀_lt_signed {s : MarkedCounts} (h : TableBounds s) : L₀ < s.signed :=
  lt_of_lt_of_le (by norm_num [L₀]) (signed_ge_table h)

/-- Scalar comparison using the exact endpoint recorded in `J32000.txt`. -/
theorem correction_endpoint_lt : (396966088350619 / 838252800000000 : ℝ) < J₀ := by
  norm_num [J₀]

/-- Scalar comparison using the exact endpoints in `base4800.txt` and `four1000.txt`. -/
theorem four_mark_endpoint_lt :
    (287597313627080056845369 / 42220962575000000000000 : ℝ) -
      14492987501 / 500000000000 < K₀ := by
  norm_num [K₀]

/-- Independent analytic bound using Mathlib's checked logarithm series. Its
five terms and tail suffice for the margin, even with a coarser remainder
estimate than the 24-term Python verifier. -/
theorem log_one_div_exponent_lt : Real.log (1 / boundExponent) < 293002871 / 1000000000 := by
  let z : ℝ := 12699 / 87301
  have h := Real.log_div_le_sum_range_add (x := z) (by norm_num [z]) (by norm_num [z]) 5
  have hz : (1 + z) / (1 - z) = 1 / boundExponent := by norm_num [z, boundExponent]
  rw [hz] at h
  have hr : (∑ i ∈ Finset.range 5, z ^ (2 * i + 1) / (2 * i + 1)) +
      z ^ (2 * 5 + 1) / (1 - z ^ 2) < (293002871 / 1000000000 : ℝ) / 2 := by
    norm_num [z, Finset.sum_range_succ]
  linarith only [h, hr]

theorem ordinary_margin : (198805 / 100000 : ℝ) < L₀ - K₀ * J₀ := by
  norm_num [L₀, K₀, J₀]

theorem restricted_margin : (3 / 5000 : ℝ) < L₀ - K₀ * J₀ -
    K₀ * Real.log (1 / boundExponent) := by
  have hcost := mul_lt_mul_of_pos_left log_one_div_exponent_lt (by norm_num [K₀] : 0 < K₀)
  norm_num [L₀, K₀, J₀] at hcost ⊢
  linarith only [hcost]

end Goldbach1745928
