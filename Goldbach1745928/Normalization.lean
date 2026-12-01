import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology

namespace Goldbach1745928

noncomputable def primeDefect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

/-- The first, infinite product in `C(N)` in V6 §2. -/
noncomputable def universalFactor : ℝ := ∏' p : ℕ, (1 - primeDefect p)

/-- The finite correction over odd prime divisors of `N`. -/
noncomputable def divisorFactor (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

noncomputable def singularFactor (N : ℕ) : ℝ := universalFactor * divisorFactor N

noncomputable def H (N : ℕ) : ℝ := singularFactor N * N / Real.log (N : ℝ) ^ 2

theorem universalFactor_pos : 0 < universalFactor := by
  have hs : Summable (fun p : ℕ => primeDefect p) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 4)
    · intro p
      unfold primeDefect
      split <;> positivity
    · intro p
      unfold primeDefect
      split_ifs with h
      · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
        have hp₁ : (0 : ℝ) < p - 1 := by linarith
        have hp₀ : (0 : ℝ) < p := by linarith
        rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hp₁ _) (pow_pos hp₀ _)]
        nlinarith only [mul_nonneg (show (0 : ℝ) ≤ p - 2 by linarith)
          (show (0 : ℝ) ≤ 3 * p - 2 by linarith)]
      · positivity
  have hp : ∀ p, 0 < 1 - primeDefect p := by
    intro p
    unfold primeDefect
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
      apply sub_pos.mpr
      have hp₁ : (0 : ℝ) < p - 1 := by linarith
      apply (div_lt_iff₀ (pow_pos hp₁ _)).mpr
      nlinarith only [hp, sq_nonneg ((p : ℝ) - 2)]
    · norm_num
  have hlog : Summable (fun p : ℕ => Real.log (1 - primeDefect p)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  unfold universalFactor
  rw [← Real.rexp_tsum_eq_tprod hp hlog]
  exact Real.exp_pos _

theorem H_pos {N : ℕ} (hN : 2 ≤ N) : 0 < H N := by
  have hf : 0 < divisorFactor N := by
    refine Finset.prod_pos ?_
    intro p hp
    have hp₂ : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_pos (by linarith) (by linarith)
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact div_pos (mul_pos (mul_pos universalFactor_pos hf) (by linarith))
    (pow_pos (Real.log_pos hn) 2)

theorem one_le_divisorFactor (N : ℕ) : 1 ≤ divisorFactor N := by
  unfold divisorFactor
  apply Finset.one_le_prod
  intro p hp
  have hp₂ : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < p - 2)).mpr
  linarith

theorem universalFactor_le_singularFactor (N : ℕ) : universalFactor ≤ singularFactor N := by
  unfold singularFactor
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (one_le_divisorFactor N) universalFactor_pos.le

/-- The lower normalization bound claimed in §2, uniform in all integers. -/
theorem normalized_base_le (N : ℕ) :
    universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2) ≤ H N := by
  rw [← mul_div_assoc]
  unfold H
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (universalFactor_le_singularFactor N) (Nat.cast_nonneg N))
    (sq_nonneg _)

theorem H_tendsto_atTop : Tendsto H atTop atTop := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hplus :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlog, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    exact div_pos (pow_pos (Real.log_pos hN₁) _) (by linarith)
  have hinv := tendsto_inv_nhdsGT_zero.comp hplus
  have hscale : Tendsto (fun N : ℕ => universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2))
      atTop atTop := by
    simpa only [Function.comp_def, inv_div] using hinv.const_mul_atTop universalFactor_pos
  exact tendsto_atTop_mono' _ (Eventually.of_forall normalized_base_le) hscale

end Goldbach1745928
