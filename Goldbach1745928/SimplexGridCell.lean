import Goldbach1745928.CubeSliceVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Constructions

open Finset Set MeasureTheory
open scoped ENNReal Pointwise

namespace Goldbach1745928.CorrectionGeometry

/-- Grid cell on the normalized simplex. The last coordinate is
dependent and equals one minus the sum of the independent coordinates. -/
def simplexGridCell {d : ℕ} (M : ℕ) (a : Fin d → ℕ) (last : ℕ) : Set (Fin d → ℝ) :=
  {t | (∀ i, t i ∈ Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)) ∧
    1 - (∑ i, t i) ∈ Ico ((last : ℝ) / M) (((last : ℝ) + 1) / M)}

private def stretchCell {d : ℕ} (M : ℕ) (a : Fin d → ℕ) (t : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (M : ℝ) * t i - (a i : ℝ)

/-- Sending each independent grid coordinate to its fractional coordinate
identifies the cell with the Eulerian slice. The cadence of the half-open
grid intervals already gives the correct open and closed sum endpoints. -/
theorem gridCell_iff_cubeSlice {d M last j : ℕ} (hM : 0 < M)
    (a : Fin d → ℕ) (hsum : M = (∑ i, a i) + last + j + 1) (t : Fin d → ℝ) :
    t ∈ simplexGridCell M a last ↔ stretchCell M a t ∈ cubeSlice d j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum' : (M : ℝ) = (∑ i, (a i : ℝ)) + last + j + 1 := by exact_mod_cast hsum
  have hy : (∑ i, stretchCell M a t i) =
      (M : ℝ) * (∑ i, t i) - (∑ i, (a i : ℝ)) := by
    simp only [stretchCell, sum_sub_distrib, ← mul_sum]
  rw [mem_cubeSlice]
  change ((∀ i, t i ∈ Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)) ∧
    1 - (∑ i, t i) ∈ Ico ((last : ℝ) / M) (((last : ℝ) + 1) / M)) ↔
      (∀ i, stretchCell M a t i ∈ Ico (0 : ℝ) 1) ∧
        (j : ℝ) < (∑ i, stretchCell M a t i) ∧ (∑ i, stretchCell M a t i) ≤ (j : ℝ) + 1
  rw [hy]
  constructor
  · rintro ⟨hc, hlast⟩
    have hlo := (div_le_iff₀ hM').mp hlast.1
    have hhi := (lt_div_iff₀ hM').mp hlast.2
    refine ⟨?_, by nlinarith only [hhi, hsum'], by nlinarith only [hlo, hsum']⟩
    intro i
    obtain ⟨hlo, hhi⟩ := hc i
    have hlo' := (div_le_iff₀ hM').mp hlo
    have hhi' := (lt_div_iff₀ hM').mp hhi
    exact ⟨by dsimp [stretchCell]; nlinarith only [hlo'],
      by dsimp [stretchCell]; nlinarith only [hhi']⟩
  · rintro ⟨hc, hlo, hhi⟩
    refine ⟨?_, ⟨(div_le_iff₀ hM').mpr (by nlinarith only [hhi, hsum']),
      (lt_div_iff₀ hM').mpr (by nlinarith only [hlo, hsum'])⟩⟩
    intro i
    obtain ⟨hlo, hhi⟩ := hc i
    change 0 ≤ (M : ℝ) * t i - (a i : ℝ) at hlo
    change (M : ℝ) * t i - (a i : ℝ) < 1 at hhi
    exact ⟨(div_le_iff₀ hM').mpr (by nlinarith only [hlo]),
      (lt_div_iff₀ hM').mpr (by nlinarith only [hhi])⟩

/-- The exact Lebesgue volume of one nondegenerate correction grid cell. -/
theorem simplexGridCell_volume_real {d M last j : ℕ} (hd : 0 < d) (hdmax : d ≤ 10)
    (hj : j < d) (hM : 0 < M)
    (a : Fin d → ℕ) (hsum : M = (∑ i, a i) + last + j + 1) :
    volume.real (simplexGridCell M a last) =
      ((M : ℝ)⁻¹) ^ d * ((eulerian d j : ℝ) / (d.factorial : ℝ)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let b : Fin d → ℝ := fun i => (a i : ℝ) / M
  have hcell :
      simplexGridCell M a last = (fun x => -b + x) ⁻¹' (((M : ℝ)⁻¹) • cubeSlice d j) := by
    ext t
    rw [gridCell_iff_cubeSlice hM a hsum]
    change stretchCell M a t ∈ cubeSlice d j ↔
      ∃ u ∈ cubeSlice d j, (M : ℝ)⁻¹ • u = -b + t
    constructor
    · intro h
      refine ⟨stretchCell M a t, h, ?_⟩
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, stretchCell, Pi.add_apply, Pi.neg_apply, b]
      field_simp [hM'.ne']; ring
    · rintro ⟨u, hu, he⟩
      have hu' : u = stretchCell M a t := by
        ext i
        have hi := congrFun he i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, b] at hi
        field_simp [hM'.ne'] at hi
        change u i = (M : ℝ) * t i - (a i : ℝ)
        linarith only [hi]
      rwa [hu'] at hu
  unfold Measure.real
  rw [hcell, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hM'.le), Module.finrank_pi, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hM'.le) _)]
  exact congrArg (fun x : ℝ => ((M : ℝ)⁻¹) ^ d * x) (cubeSlice_volume_real hd hdmax hj)

end Goldbach1745928.CorrectionGeometry
