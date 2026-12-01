import Goldbach1745928.GridCellIntegral

open Finset Set MeasureTheory

namespace Goldbach1745928.CorrectionGeometry

/-- A half-open real grid interval gives precisely an integer band
index. In particular no spurious right endpoint is inserted. -/
theorem index_mem_of_mem_band {M lo hi : ℕ} {x : ℝ} (hM : 0 < M)
    (hx : x ∈ Ico ((lo : ℝ) / M) ((hi : ℝ) / M)) :
    ⌊(M : ℝ) * x⌋₊ ∈ Finset.Ico lo hi := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo := (div_le_iff₀ hM').mp hx.1
  have hhi := (lt_div_iff₀ hM').mp hx.2
  have hlo₀ : (0 : ℝ) ≤ lo := Nat.cast_nonneg lo
  have h0 : 0 ≤ (M : ℝ) * x := by linarith only [hlo₀, hlo]
  exact Finset.mem_Ico.mpr ⟨Nat.le_floor (by simpa only [mul_comm] using hlo),
    (Nat.floor_lt h0).mpr (by simpa only [mul_comm] using hhi)⟩

private theorem mem_natural_grid_interval {M : ℕ} {x : ℝ} (hM : 0 < M) (hx : 0 ≤ x) :
    x ∈ Ico ((⌊(M : ℝ) * x⌋₊ : ℝ) / M) (((⌊(M : ℝ) * x⌋₊ : ℝ) + 1) / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo := Nat.floor_le (mul_nonneg hM'.le hx)
  have hhi := Nat.lt_floor_add_one ((M : ℝ) * x)
  exact ⟨(div_le_iff₀ hM').mpr (by simpa only [mul_comm] using hlo),
    (lt_div_iff₀ hM').mpr (by simpa only [mul_comm] using hhi)⟩

/-- Take the unique half-open grid indices by flooring each coordinate,
including the dependent final coordinate. -/
theorem mem_simplexGridCell_floor {d M : ℕ} (hM : 0 < M) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hdep : 0 ≤ 1 - ∑ i, x i) :
    x ∈ simplexGridCell M (fun i => ⌊(M : ℝ) * x i⌋₊) ⌊(M : ℝ) * (1 - ∑ i, x i)⌋₊ :=
  ⟨fun i => mem_natural_grid_interval hM (hx i), mem_natural_grid_interval hM hdep⟩

/-- A nonempty cell can have only the integer slice indices from zero
through the number of independent coordinates. -/
theorem nonempty_grid_residual {d M last : ℕ} (hM : 0 < M) (a : Fin d → ℕ)
    {x : Fin d → ℝ} (hx : x ∈ simplexGridCell M a last) :
    ((∑ i, a i) + last ≤ M) ∧ (M ≤ (∑ i, a i) + last + d) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo : (∑ i, (a i : ℝ)) ≤ (∑ i, x i) * (M : ℝ) := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun i _ => (div_le_iff₀ hM').mp (hx.1 i).1
  have hhi : (∑ i, x i) * (M : ℝ) ≤ (∑ i, (a i : ℝ)) + d := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ i, ((a i : ℝ) + 1) :=
        sum_le_sum fun i _ => ((lt_div_iff₀ hM').mp (hx.1 i).2).le
      _ = _ := by simp [sum_add_distrib]
  have hdlo := (div_le_iff₀ hM').mp hx.2.1
  have hdhi := (lt_div_iff₀ hM').mp hx.2.2
  have hleft : (∑ i, (a i : ℝ)) + last ≤ (M : ℝ) := by nlinarith only [hlo, hdlo]
  have hright : (M : ℝ) < (∑ i, (a i : ℝ)) + last + d + 1 := by
    nlinarith only [hhi, hdhi]
  exact ⟨by exact_mod_cast hleft, Nat.le_of_lt_succ (by exact_mod_cast hright)⟩

/-- Residual zero means all fractional coordinates are zero. The
entire degenerate cell is therefore contained in a singleton. -/
theorem degenerate_grid_subset_singleton {d M last : ℕ} (hM : 0 < M) (a : Fin d → ℕ)
    (h : M = (∑ i, a i) + last) :
    simplexGridCell M a last ⊆ {fun i => (a i : ℝ) / M} := by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  ext i
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h' : (M : ℝ) = (∑ i, (a i : ℝ)) + last := by exact_mod_cast h
  let y (k : Fin d) := (x k) * (M : ℝ) - (a k : ℝ)
  have hy (k : Fin d) : 0 ≤ y k := sub_nonneg.mpr ((div_le_iff₀ hM').mp (hx.1 k).1)
  have hs : (∑ k, y k) ≤ 0 := by
    simp only [y, sum_sub_distrib, ← sum_mul]
    have hd := (div_le_iff₀ hM').mp hx.2.1
    nlinarith only [hd, h']
  have hcoord : y i ≤ 0 := (single_le_sum (fun k _ => hy k) (Finset.mem_univ i)).trans hs
  apply (eq_div_iff hM'.ne').mpr
  exact sub_eq_zero.mp (le_antisymm hcoord (hy i))

end Goldbach1745928.CorrectionGeometry
