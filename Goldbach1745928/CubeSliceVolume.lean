import Goldbach1745928.CubeVolume

open Finset Set MeasureTheory
open scoped ENNReal

namespace Goldbach1745928.CorrectionGeometry

theorem measurable_cubeCumulative (n j : ℕ) : MeasurableSet (cubeCumulative n j) := by
  unfold cubeCumulative
  apply (measurable_positiveSimplex _ _).inter
  rw [show {x : Fin n → ℝ | ∀ i, x i < 1} = ⋂ i : Fin n, {x | x i < 1} by ext x; simp]
  exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const

def cubeSlice (n j : ℕ) : Set (Fin n → ℝ) :=
  cubeCumulative n (j + 1) \ cubeCumulative n j

/-- With the unit cube's upper walls excluded, this slice is described
by the sum of the coordinates, open at the lower sum and closed at the upper. -/
theorem mem_cubeSlice {n j : ℕ} {x : Fin n → ℝ} :
    x ∈ cubeSlice n j ↔
      (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ (j : ℝ) < (∑ i, x i) ∧
        (∑ i, x i) ≤ (j : ℝ) + 1 := by
  unfold cubeSlice cubeCumulative positiveSimplex
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one,
    Set.mem_Ico, forall_and]
  constructor
  · rintro ⟨⟨⟨h₀, htop⟩, h₁⟩, hlo⟩
    exact ⟨⟨h₀, h₁⟩, lt_of_not_ge (fun hf => hlo ⟨⟨h₀, hf⟩, h₁⟩), htop⟩
  · rintro ⟨⟨h₀, h₁⟩, hlow, htop⟩
    exact ⟨⟨⟨h₀, htop⟩, h₁⟩, fun hb => (not_le_of_gt hlow) hb.1.2⟩

/-- Eulerian slice volume for the entire dimension range used in the
correction integral. The Eulerian factors are exactly the numbers in
the supplement's recurrence. -/
theorem cubeSlice_volume_real {n j : ℕ} (hn : 0 < n) (hmax : n ≤ 10) (hj : j < n) :
    volume.real (cubeSlice n j) = (eulerian n j : ℝ) / (n.factorial : ℝ) := by
  have hsub : cubeCumulative n j ⊆ cubeCumulative n (j + 1) := by
    intro x hx
    rcases hx with ⟨⟨hpos, hs⟩, hc⟩
    exact ⟨⟨hpos, hs.trans (by exact_mod_cast Nat.le_succ j)⟩, hc⟩
  have hfinite : volume (cubeCumulative n (j + 1)) ≠ ∞ := by
    apply measure_ne_top_of_subset Set.inter_subset_left
    rw [volume_positiveSimplex _ _ (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hsplit := measureReal_sdiff_add_inter (μ := volume)
    (s := cubeCumulative n (j + 1)) (measurable_cubeCumulative n j) hfinite
  rw [Set.inter_eq_right.mpr hsub] at hsplit
  change volume.real (cubeSlice n j) + volume.real (cubeCumulative n j) =
    volume.real (cubeCumulative n (j + 1)) at hsplit
  rw [cubeCumulative_volume_real hn, cubeCumulative_volume_real hn] at hsplit
  have hnum : (cubeCumulativeNumerator n (j + 1) : ℝ) - (cubeCumulativeNumerator n j : ℝ) =
      (eulerian n j : ℝ) := by exact_mod_cast cube_slice_numerator hn hmax hj
  calc
    _ = (cubeCumulativeNumerator n (j + 1) : ℝ) / (n.factorial : ℝ) -
        (cubeCumulativeNumerator n j : ℝ) / (n.factorial : ℝ) := by linarith only [hsplit]
    _ = _ := by rw [← sub_div, hnum]

end Goldbach1745928.CorrectionGeometry
