import Goldbach1745928.RoughConvolution
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWUniform

open Finset Filter
open scoped Topology

namespace Goldbach1745928.HeathBrown

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The prime slot in V6's rank-at-least-three branch, with the same
auxiliary coprimality condition on both sides of the progression error. -/
theorem prime_slot_sw_eventually (B : ℕ) :
    ∃ C > 0, ∀ᶠ U : ℝ in atTop, ∀ u v : ℝ,
      U ≤ u → u ≤ v → v ≤ 2 * U →
        ∀ q d b : ℕ, 0 < q → 0 < d → b.Coprime q →
          |betaCoprimeAPDiscrepancy (primeSWInterval u v) primeSWBeta q d b| ≤
            C * U * (fouvryTau 2 d : ℝ) / Real.log U ^ B := by
  obtain ⟨C, hC, h⟩ := primeSW_uniform_eventually B
  refine ⟨2 * C, by positivity, ?_⟩
  have hmul : Tendsto (fun U : ℝ => 2 * U) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hf : Tendsto (fun U : ℝ => ⌊2 * U⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hmul
  filter_upwards [hf.eventually h, eventually_ge_atTop (2 : ℝ)] with U hU hU₂
  intro u v hu huv hv q d b hq hd hb
  let N := ⌊2 * U⌋₊
  have hN : (N : ℝ) ≤ 2 * U := Nat.floor_le (by linarith)
  have hUN : U ≤ (N : ℝ) := by
    have hN' := Nat.lt_floor_add_one (2 * U)
    change 2 * U < (N : ℝ) + 1 at hN'
    linarith
  have hu₂ : 2 ≤ ⌊u⌋₊ := by
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith
  have huN : ⌊u⌋₊ ≤ N := Nat.floor_mono (huv.trans hv)
  have hv₂ : 2 ≤ ⌊v⌋₊ := hu₂.trans (Nat.floor_mono huv)
  have hvN : ⌊v⌋₊ ≤ N := Nat.floor_mono hv
  have hlog : 0 < Real.log U := Real.log_pos (by linarith)
  have hlogN : Real.log U ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hUN
  calc
    _ ≤ C * (N : ℝ) * (fouvryTau 2 d : ℝ) / Real.log (N : ℝ) ^ B :=
      hU u v huv (mem_Icc.mpr ⟨hu₂, huN⟩) (mem_Icc.mpr ⟨hv₂, hvN⟩) q d hq hd b hb
    _ ≤ C * (2 * U) * (fouvryTau 2 d : ℝ) / Real.log (N : ℝ) ^ B := by
      gcongr
    _ ≤ C * (2 * U) * (fouvryTau 2 d : ℝ) / Real.log U ^ B := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hlog _)
      exact pow_le_pow_left₀ hlog.le hlogN _
    _ = _ := by ring

noncomputable def lichtmanRoughCutoff (x : ℝ) : ℝ :=
  x ^ (1 / (Real.log (Real.log x)) ^ 3)

theorem lichtmanCutoff_lt_medium {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, lichtmanRoughCutoff x < x ^ (3 * δ) := by
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (1 / (3 * δ) + 1)),
    eventually_gt_atTop (1 : ℝ)] with x hlogx hx
  let l := Real.log (Real.log x)
  have hl₁ : 1 ≤ l := (le_max_left _ _).trans hlogx
  have hlarge : 1 / (3 * δ) < l := by
    have h := (le_max_right 1 (1 / (3 * δ) + 1)).trans hlogx
    change 1 / (3 * δ) + 1 ≤ l at h
    linarith only [h]
  have hpow : l ≤ l ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl₁ (by decide : (1 : ℕ) ≤ 3)
  have hD : 0 < 3 * δ := by positivity
  have hpay : 1 < l ^ 3 * (3 * δ) := by
    exact (div_lt_iff₀ hD).mp (hlarge.trans_le hpow)
  unfold lichtmanRoughCutoff
  apply (Real.rpow_lt_rpow_left_iff hx).mpr
  exact (div_lt_iff₀ (pow_pos (by linarith : 0 < l) _)).mpr (by
    simpa only [mul_comm] using hpay)

end Goldbach1745928.HeathBrown
