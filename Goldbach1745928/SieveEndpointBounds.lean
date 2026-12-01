import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Goldbach1745928.SieveEndpointBounds

private theorem log_lt_of_four_terms {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < ∑ i ∈ Finset.range 4, y ^ i / i.factorial) :
    Real.log x < y :=
  (Real.log_lt_iff_lt_exp hx).mpr (h.trans_le (Real.sum_le_exp_of_nonneg hy 4))

/-- The four strict log comparisons used in the derivative enclosure of §7. -/
theorem elementary_log_upper :
    Real.log (5 / 4) < 1 / 4 ∧ Real.log (3 / 2) < 1 / 2 ∧
    Real.log (7 / 4) < 3 / 5 ∧ Real.log 2 < 7 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply log_lt_of_four_terms <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The rational Q_F lower endpoints in the derivative-gain scripts,
using the lower envelope and monotonicity proved from the profile equations. -/
theorem derivative_grade_bounds (Q : ℝ → ℝ)
    (hmono : AntitoneOn Q (Set.Icc 3 4))
    (henv : ∀ s ∈ Set.Icc (3 : ℝ) 4, 1 - s * Real.log (s - 2) / (s - 1) ≤ Q s) :
    (∀ s ∈ Set.Icc (3 : ℝ) (13 / 4), 23 / 36 ≤ Q s) ∧
    (∀ s ∈ Set.Icc (13 / 4 : ℝ) (7 / 2), 3 / 10 ≤ Q s) ∧
    (∀ s ∈ Set.Icc (7 / 2 : ℝ) (15 / 4), 2 / 11 ≤ Q s) ∧
    (∀ s ∈ Set.Icc (15 / 4 : ℝ) 4, 1 / 15 ≤ Q s) := by
  obtain ⟨hlog₁, hlog₂, hlog₃, hlog₄⟩ := elementary_log_upper
  have hb₁ : (23 / 36 : ℝ) ≤ Q (13 / 4) := by
    have h := henv (13 / 4) (by constructor <;> norm_num)
    rw [show (13 / 4 : ℝ) - 2 = 5 / 4 by norm_num] at h
    rw [show (13 / 4 : ℝ) * Real.log (5 / 4) / (13 / 4 - 1) =
      (13 / 9 : ℝ) * Real.log (5 / 4) by ring] at h
    linarith only [h, hlog₁]
  have hb₂ : (3 / 10 : ℝ) ≤ Q (7 / 2) := by
    have h := henv (7 / 2) (by constructor <;> norm_num)
    rw [show (7 / 2 : ℝ) - 2 = 3 / 2 by norm_num] at h
    rw [show (7 / 2 : ℝ) * Real.log (3 / 2) / (7 / 2 - 1) =
      (7 / 5 : ℝ) * Real.log (3 / 2) by ring] at h
    linarith only [h, hlog₂]
  have hb₃ : (2 / 11 : ℝ) ≤ Q (15 / 4) := by
    have h := henv (15 / 4) (by constructor <;> norm_num)
    rw [show (15 / 4 : ℝ) - 2 = 7 / 4 by norm_num] at h
    rw [show (15 / 4 : ℝ) * Real.log (7 / 4) / (15 / 4 - 1) =
      (15 / 11 : ℝ) * Real.log (7 / 4) by ring] at h
    linarith only [h, hlog₃]
  have hb₄ : (1 / 15 : ℝ) ≤ Q 4 := by
    have h := henv 4 (by constructor <;> norm_num)
    rw [show (4 : ℝ) - 2 = 2 by norm_num] at h
    linarith only [h, hlog₄]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hb₁.trans (hmono ⟨hs.1, hs.2.trans (by norm_num)⟩ (by constructor <;> norm_num) hs.2)
  · intro s hs
    exact hb₂.trans (hmono ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩
      (by constructor <;> norm_num) hs.2)
  · intro s hs
    exact hb₃.trans (hmono ⟨le_trans (by norm_num) hs.1, hs.2.trans (by norm_num)⟩
      (by constructor <;> norm_num) hs.2)
  · intro s hs
    exact hb₄.trans (hmono ⟨le_trans (by norm_num) hs.1, hs.2⟩ (by constructor <;> norm_num) hs.2)

end Goldbach1745928.SieveEndpointBounds
