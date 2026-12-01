import Goldbach1745928.GridCover
import Goldbach1745928.GridPolynomialMass

open Finset Set MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.CorrectionGeometry

def bandRegion {d : ℕ} (M : ℕ) (lo hi : Fin d → ℕ) (loLast hiLast : ℕ) :
    Set (Fin d → ℝ) :=
  {t | (∀ i, t i ∈ Ico ((lo i : ℝ) / M) ((hi i : ℝ) / M)) ∧
    1 - (∑ i, t i) ∈ Ico ((loLast : ℝ) / M) ((hiLast : ℝ) / M)}

noncomputable def bandAssignments {d : ℕ} (lo hi : Fin d → ℕ) (loLast hiLast : ℕ) :
    Finset ((Fin d → ℕ) × ℕ) :=
  Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)) ×ˢ Finset.Ico loLast hiLast

private theorem mem_band_of_cell {M a lo hi : ℕ} {x : ℝ}
    (ha : a ∈ Finset.Ico lo hi)
    (hx : x ∈ Ico ((a : ℝ) / M) (((a : ℝ) + 1) / M)) :
    x ∈ Ico ((lo : ℝ) / M) ((hi : ℝ) / M) := by
  have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hA := Finset.mem_Ico.mp ha
  have hlo : (lo : ℝ) ≤ a := by exact_mod_cast hA.1
  have hhi : (a : ℝ) + 1 ≤ (hi : ℝ) := by exact_mod_cast hA.2
  exact ⟨(div_le_div_of_nonneg_right hlo hM').trans hx.1,
    hx.2.trans_le (div_le_div_of_nonneg_right hhi hM')⟩

theorem bandRegion_eq_grid_union {d M : ℕ} (hM : 0 < M)
    (lo hi : Fin d → ℕ) (loLast hiLast : ℕ) :
    bandRegion M lo hi loLast hiLast =
      ⋃ a ∈ bandAssignments lo hi loLast hiLast, simplexGridCell M a.1 a.2 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    let a (i : Fin d) := ⌊(M : ℝ) * x i⌋₊
    let b := ⌊(M : ℝ) * (1 - ∑ i, x i)⌋₊
    have ha : a ∈ Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)) :=
      Fintype.mem_piFinset.mpr fun i => index_mem_of_mem_band hM (hx.1 i)
    have hb : b ∈ Finset.Ico loLast hiLast := index_mem_of_mem_band hM hx.2
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
      mem_simplexGridCell_floor hM x
        (fun i => (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hx.1 i).1)
        ((div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hx.2.1)⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp ha
    exact ⟨fun i => mem_band_of_cell (Fintype.mem_piFinset.mp hA i) (hx.1 i),
      mem_band_of_cell hB hx.2⟩

private theorem cell_floor_eq {M a : ℕ} {x : ℝ} (hM : 0 < M)
    (hx : x ∈ Ico ((a : ℝ) / M) (((a : ℝ) + 1) / M)) :
    ⌊(M : ℝ) * x⌋₊ = a := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hM'.le).trans hx.1
  refine (Nat.floor_eq_iff (mul_nonneg hM'.le h0)).mpr ⟨?_, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ hM').mp hx.1
  · simpa only [mul_comm] using (lt_div_iff₀ hM').mp hx.2

theorem simplexGridCells_disjoint {d M : ℕ} (hM : 0 < M)
    {a b : (Fin d → ℕ) × ℕ} (hne : a ≠ b) :
    Disjoint (simplexGridCell M a.1 a.2) (simplexGridCell M b.1 b.2) := by
  rw [Set.disjoint_left]
  intro x ha hb
  apply hne
  apply Prod.ext
  · funext i
    exact (cell_floor_eq hM (ha.1 i)).symm.trans (cell_floor_eq hM (hb.1 i))
  · exact (cell_floor_eq hM ha.2).symm.trans (cell_floor_eq hM hb.2)

/-- A region with prescribed bands is bounded by the sum of its
directed-cell contributions. The index product is exactly the one
used by the polynomial convolution. -/
theorem bandRegion_integral_le {d M : ℕ} (hM : 0 < M)
    (lo hi : Fin d → ℕ) (loLast hiLast : ℕ)
    (hlo : ∀ i, 0 < lo i) (hloLast : 0 < loLast) :
    (∫ t in bandRegion M lo hi loLast hiLast, reciprocalDensity t) ≤
      ∑ a ∈ bandAssignments lo hi loLast hiLast,
        gridDensityCeiling M a.1 a.2 * volume.real (simplexGridCell M a.1 a.2) := by
  let T := bandAssignments lo hi loLast hiLast
  have hpos : ∀ a ∈ T, (∀ i, 0 < a.1 i) ∧ 0 < a.2 := by
    intro a ha
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp ha
    exact ⟨fun i => (hlo i).trans_le (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hA i)).1,
      hloLast.trans_le (Finset.mem_Ico.mp hB).1⟩
  rw [bandRegion_eq_grid_union hM,
    integral_biUnion_finset T
      (fun a _ => measurable_simplexGridCell M a.1 a.2)
      (fun _ _ _ _ hne => simplexGridCells_disjoint hM hne)
      (fun a ha => integrable_gridCellDensity a.1 hM (hpos a ha).1 (hpos a ha).2)]
  exact Finset.sum_le_sum fun a ha =>
    reciprocal_gridCell_integral_le a.1 hM (hpos a ha).1 (hpos a ha).2

end Goldbach1745928.CorrectionGeometry
