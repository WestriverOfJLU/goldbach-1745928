import Goldbach1745928.SimplexGridCell
import Goldbach1745928.DirectedConvolution

open Filter Finset Set MeasureTheory
open scoped ENNReal

namespace Goldbach1745928.CorrectionGeometry

noncomputable def reciprocalDensity {d : ℕ} (t : Fin d → ℝ) : ℝ :=
  (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))

noncomputable def gridDensityCeiling {d : ℕ} (M : ℕ) (a : Fin d → ℕ) (last : ℕ) : ℝ :=
  (∏ i, (M : ℝ) / a i) * ((M : ℝ) / last)

theorem measurable_simplexGridCell {d : ℕ} (M : ℕ) (a : Fin d → ℕ) (last : ℕ) :
    MeasurableSet (simplexGridCell M a last) := by
  have h₁ : MeasurableSet {t : Fin d → ℝ |
      ∀ i, t i ∈ Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)} := by
    rw [show {t : Fin d → ℝ | ∀ i, t i ∈ Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)} =
        ⋂ i : Fin d, {t | t i ∈ Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)} by ext; simp]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ico
  have hₘ : Measurable fun t : Fin d → ℝ => 1 - ∑ i, t i := by fun_prop
  exact h₁.inter (hₘ measurableSet_Ico)

theorem simplexGridCell_volume_ne_top {d : ℕ} (M : ℕ) (a : Fin d → ℕ) (last : ℕ) :
    volume (simplexGridCell M a last) ≠ ∞ := by
  let u : Fin d → ℝ := fun i => (a i : ℝ) / M
  let v : Fin d → ℝ := fun i => ((a i : ℝ) + 1) / M
  have hsub : simplexGridCell M a last ⊆ Set.Icc u v := by
    intro x hx
    exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2.le⟩
  exact measure_ne_top_of_subset hsub (isCompact_Icc.measure_lt_top.ne)

/-- On every included cell, all reciprocal factors, including the
dependent last coordinate, admit the directed rational upper bound. -/
theorem density_le_gridCeiling {d M last : ℕ} (a : Fin d → ℕ)
    (hM : 0 < M) (ha : ∀ i, 0 < a i) (hlast : 0 < last)
    {t : Fin d → ℝ} (ht : t ∈ simplexGridCell M a last) :
    0 ≤ reciprocalDensity t ∧ reciprocalDensity t ≤ gridDensityCeiling M a last := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have htry (i : Fin d) : (0 : ℝ) < t i :=
    (div_pos (by exact_mod_cast ha i) hM').trans_le (ht.1 i).1
  have hlast' : (0 : ℝ) < 1 - ∑ i, t i :=
    (div_pos (by exact_mod_cast hlast) hM').trans_le ht.2.1
  have hfirst := DirectedConvolution.reciprocal_cell_upper
    (univ : Finset (Fin d)) t a hM (fun i _ => ha i) (fun i _ => (ht.1 i).1)
  have hlastb :
      1 / (1 - ∑ i, t i) ≤ (M : ℝ) / last := by
    simpa only [one_div_div] using
      one_div_le_one_div_of_le (div_pos (by exact_mod_cast hlast) hM') ht.2.1
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (prod_nonneg fun i _ => one_div_nonneg.mpr (htry i).le)
      (one_div_nonneg.mpr hlast'.le)
  · unfold reciprocalDensity gridDensityCeiling
    exact mul_le_mul hfirst hlastb (one_div_nonneg.mpr hlast'.le) (by positivity)

theorem integrable_gridCellDensity {d M last : ℕ} (a : Fin d → ℕ)
    (hM : 0 < M) (ha : ∀ i, 0 < a i) (hlast : 0 < last) :
    IntegrableOn reciprocalDensity (simplexGridCell M a last) volume := by
  let S := simplexGridCell M a last
  let B := gridDensityCeiling M a last
  have hS : MeasurableSet S := measurable_simplexGridCell _ _ _
  have hfin : volume S ≠ ∞ := simplexGridCell_volume_ne_top _ _ _
  have hf : Measurable (reciprocalDensity (d := d)) := by unfold reciprocalDensity; fun_prop
  have hc : IntegrableOn (fun _ : Fin d → ℝ => B) S volume :=
    integrableOn_const hfin
  have hnorm : ∀ᵐ t ∂volume.restrict S, ‖reciprocalDensity t‖ ≤ B := by
    filter_upwards [ae_restrict_mem hS] with t ht
    have h := density_le_gridCeiling a hM ha hlast ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  exact hc.mono' hf.aestronglyMeasurable hnorm

/-- The directed bound for the actual cell integral. The multiplier is
the exact Lebesgue volume of the grid cell. -/
theorem reciprocal_gridCell_integral_le {d M last : ℕ} (a : Fin d → ℕ)
    (hM : 0 < M) (ha : ∀ i, 0 < a i) (hlast : 0 < last) :
    (∫ t in simplexGridCell M a last, reciprocalDensity t) ≤
      gridDensityCeiling M a last * volume.real (simplexGridCell M a last) := by
  let S := simplexGridCell M a last
  let B := gridDensityCeiling M a last
  have hS : MeasurableSet S := measurable_simplexGridCell _ _ _
  have hfin : volume S ≠ ∞ := simplexGridCell_volume_ne_top _ _ _
  have hc : IntegrableOn (fun _ : Fin d → ℝ => B) S volume := integrableOn_const hfin
  have hbound : ∀ᵐ t ∂volume.restrict S, reciprocalDensity t ≤ B := by
    filter_upwards [ae_restrict_mem hS] with t ht
    exact (density_le_gridCeiling a hM ha hlast ht).2
  calc
    _ ≤ ∫ _t in S, B := integral_mono_ae (integrable_gridCellDensity a hM ha hlast) hc hbound
    _ = _ := by simp [B, S, Measure.real, integral_const, mul_comm]

end Goldbach1745928.CorrectionGeometry
