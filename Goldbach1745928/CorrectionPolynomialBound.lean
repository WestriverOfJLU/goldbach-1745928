import Goldbach1745928.BandCorrectionIntegral

open Finset Set MeasureTheory Polynomial
open scoped ENNReal Classical

namespace Goldbach1745928.CorrectionGeometry

/-- Product of the band polynomials in the same order as the labelled
grid coordinates, including the dependent coordinate. -/
noncomputable def regionPolynomial {d : ℕ} (lo hi : Fin d → ℕ) (loLast hiLast : ℕ) : ℝ[X] :=
  (∏ i, bandPolynomial (Finset.Ico (lo i) (hi i))) * bandPolynomial (Finset.Ico loLast hiLast)

noncomputable def sliceMultiplier (d M ell : ℕ) : ℝ :=
  (M : ℝ) * ((eulerian d (ell - 1) : ℝ) / (d.factorial : ℝ))

private theorem degenerate_grid_measure_zero {d M last : ℕ}
    (hd : 0 < d) (hM : 0 < M) (a : Fin d → ℕ)
    (he : M = (∑ i, a i) + last) : volume (simplexGridCell M a last) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact measure_mono_null (degenerate_grid_subset_singleton hM a he) (measure_singleton _)

private theorem slice_sum_nonneg {d M : ℕ} (ab : (Fin d → ℕ) × ℕ) :
    0 ≤ ∑ ell ∈ Finset.Icc 1 d, if assignmentDegree ab + ell = M then
      sliceMultiplier d M ell * assignmentReciprocals ab else 0 := by
  refine sum_nonneg fun ell _ => ?_
  split_ifs
  · unfold sliceMultiplier assignmentReciprocals
    positivity
  · exact le_rfl

/-- One cell contributes at its own integer residual. Empty cells and
the residual-zero singleton contribute no mass. -/
theorem cellContribution_le_sliceSum {d M : ℕ} (hd : 0 < d) (hmax : d ≤ 10) (hM : 0 < M)
    (ab : (Fin d → ℕ) × ℕ) :
    gridDensityCeiling M ab.1 ab.2 * volume.real (simplexGridCell M ab.1 ab.2) ≤
      ∑ ell ∈ Finset.Icc 1 d, if assignmentDegree ab + ell = M then
        sliceMultiplier d M ell * assignmentReciprocals ab else 0 := by
  by_cases hx : (simplexGridCell M ab.1 ab.2).Nonempty
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨hlo, hhi⟩ := nonempty_grid_residual hM ab.1 hx
    let ell := M - assignmentDegree ab
    have hsum : assignmentDegree ab + ell = M := by dsimp [ell, assignmentDegree]; omega
    have hbound : ell ≤ d := by dsimp [ell, assignmentDegree]; omega
    by_cases hzero : ell = 0
    · have hdeg : M = (∑ i, ab.1 i) + ab.2 := by
        dsimp [assignmentDegree] at hsum
        omega
      have hz := degenerate_grid_measure_zero hd hM ab.1 hdeg
      have hZ : volume.real (simplexGridCell M ab.1 ab.2) = 0 := by simp [Measure.real, hz]
      rw [hZ, mul_zero]
      exact slice_sum_nonneg ab
    · have hl : ell ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, hbound⟩
      have he : M = (∑ i, ab.1 i) + ab.2 + (ell - 1) + 1 := by
        dsimp [assignmentDegree] at hsum
        omega
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hcancel : (M : ℝ) ^ d * ((M : ℝ)⁻¹) ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hM'.ne', one_pow]
      have hv := simplexGridCell_volume_real hd hmax (show ell - 1 < d by omega) hM ab.1 he
      have hm :
          gridDensityCeiling M ab.1 ab.2 * volume.real (simplexGridCell M ab.1 ab.2) =
            sliceMultiplier d M ell * assignmentReciprocals ab := by
        rw [hv]
        unfold gridDensityCeiling sliceMultiplier assignmentReciprocals
        simp only [div_eq_mul_inv, one_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        calc
          _ = ((M : ℝ) ^ d * ((M : ℝ)⁻¹) ^ d) *
              ((M : ℝ) * ((eulerian d (ell - 1) : ℝ) * (d.factorial : ℝ)⁻¹) *
                ((∏ i, ((ab.1 i : ℝ)⁻¹)) * (ab.2 : ℝ)⁻¹)) := by ring
          _ = _ := by rw [hcancel, one_mul]
      rw [hm]
      have hs := single_le_sum (s := Finset.Icc 1 d)
        (f := fun k => if assignmentDegree ab + k = M then
          sliceMultiplier d M k * assignmentReciprocals ab else 0)
        (fun k _ => by
          split_ifs
          · unfold sliceMultiplier assignmentReciprocals
            positivity
          · exact le_rfl) hl
      simpa only [if_pos hsum] using hs
  · have hset : simplexGridCell M ab.1 ab.2 = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
    rw [hset, measureReal_empty, mul_zero]
    exact slice_sum_nonneg ab

/-- The geometric correction integral is bounded by the exact polynomial
coefficient formula. No discretized numerical output is assumed here. -/
theorem bandIntegral_le_exactPolynomial {d M : ℕ} (hd : 0 < d) (hmax : d ≤ 10)
    (hM : 0 < M) (hdM : d ≤ M) (lo hi : Fin d → ℕ) (loLast hiLast : ℕ)
    (hlo : ∀ i, 0 < lo i) (hloLast : 0 < loLast) :
    (∫ t in bandRegion M lo hi loLast hiLast, reciprocalDensity t) ≤
      ∑ ell ∈ Finset.Icc 1 d, sliceMultiplier d M ell *
        (regionPolynomial lo hi loLast hiLast).coeff (M - ell) := by
  calc
    _ ≤ ∑ ab ∈ bandAssignments lo hi loLast hiLast,
        gridDensityCeiling M ab.1 ab.2 * volume.real (simplexGridCell M ab.1 ab.2) :=
      bandRegion_integral_le hM lo hi loLast hiLast hlo hloLast
    _ ≤ ∑ ab ∈ bandAssignments lo hi loLast hiLast, ∑ ell ∈ Finset.Icc 1 d,
        if assignmentDegree ab + ell = M then sliceMultiplier d M ell * assignmentReciprocals ab else 0 :=
      sum_le_sum fun ab _ => cellContribution_le_sliceSum hd hmax hM ab
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun ell he => ?_
      have heM : ell ≤ M := (Finset.mem_Icc.mp he).2.trans hdM
      unfold regionPolynomial bandAssignments
      rw [band_product_with_last_coefficient, mul_sum]
      refine sum_congr ?_ fun ab _ => ?_
      · ext ab
        simp [Finset.mem_product, Fintype.mem_piFinset]
      by_cases h : assignmentDegree ab + ell = M
      · have h' : assignmentDegree ab = M - ell := by omega
        simp only [if_pos h, if_pos h']
      · have h' : assignmentDegree ab ≠ M - ell := by omega
        simp only [if_neg h, if_neg h', mul_zero]

end Goldbach1745928.CorrectionGeometry
