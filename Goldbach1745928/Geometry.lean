import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Goldbach1745928

/-- The excluded semiprime inequalities on the face `tᵣ + t_q = 1`. -/
theorem excluded_exponents_iff {b t : ℝ} (hb : 0 < b) :
    (b * (1 - t) < t ∧ t ≤ 1 - t) ↔ b / (1 + b) < t ∧ t ≤ 1 / 2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 1 + b)]
  constructor <;> intro ⟨hl, hr⟩ <;> constructor <;> linarith

/-- The real integral evaluated in the last paragraph of V6 §6. The passage
from prime-product counts to this density is a separate analytic estimate. -/
theorem excluded_semiprime_mass {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    (∫ t in (b / (1 + b))..(1 / 2), 1 / (t * (1 - t))) = Real.log (1 / b) := by
  let a : ℝ := b / (1 + b)
  have ha : 0 < a := div_pos hb (by linarith)
  have ha₂ : a ≤ 1 / 2 := by
    dsimp [a]
    apply (div_le_iff₀ (by linarith : 0 < 1 + b)).mpr
    linarith
  have hdom : ∀ t ∈ Set.uIcc a (1 / 2 : ℝ), 0 < t ∧ 0 < 1 - t := by
    intro t ht
    rw [Set.uIcc_of_le ha₂] at ht
    exact ⟨ha.trans_le ht.1, by linarith [ht.2]⟩
  let F : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.uIcc a (1 / 2 : ℝ),
      HasDerivAt F (1 / (t * (1 - t))) t := by
    intro t ht
    obtain ⟨ht₀, ht₁⟩ := hdom t ht
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => 1) - id) (-1) t
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hd : HasDerivAt F (t⁻¹ - (1 - t)⁻¹ * (-1)) t := (Real.hasDerivAt_log ht₀.ne').sub
      ((Real.hasDerivAt_log ht₁.ne').comp t hsub)
    have heq : t⁻¹ - (1 - t)⁻¹ * (-1) = 1 / (t * (1 - t)) := by
      field_simp [ht₀.ne', ht₁.ne']; ring
    exact heq ▸ hd
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * (1 - t))) MeasureTheory.volume a (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
      (fun t ht => mul_ne_zero (hdom t ht).1.ne' (hdom t ht).2.ne')
  change (∫ t in a..(1 / 2), 1 / (t * (1 - t))) = Real.log (1 / b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hratio : (1 - a) / a = 1 / b := by
    dsimp [a]
    field_simp [hb.ne', (show 1 + b ≠ 0 by linarith)]; ring
  rw [← hratio, Real.log_div (by linarith : 1 - a ≠ 0) ha.ne']
  dsimp [F]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  ring

end Goldbach1745928
