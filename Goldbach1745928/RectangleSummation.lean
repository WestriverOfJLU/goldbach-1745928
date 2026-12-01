import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach1745928.RectangleSummation

/-- Finite summation by parts with a freely chosen exterior right endpoint. -/
theorem summation_by_parts (w v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, w i * v i) =
      w n * (∑ i ∈ range n, v i) -
        ∑ i ∈ range n, (w (i + 1) - w i) * (∑ j ∈ range (i + 1), v j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (f := fun i => w i * v i), ih, sum_range_succ (f := v)]
    rw [sum_range_succ (f := fun i => (w (i + 1) - w i) * (∑ j ∈ range (i + 1), v j))]
    rw [sum_range_succ (f := v)]
    ring

private theorem sum_diff (w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i + 1) - w i)) = w n - w 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- An absolute prefix bound is preserved after inserting a nonnegative
monotone weight, at a cost of at most twice its exterior endpoint. -/
theorem weighted_prefix_abs_le (w v : ℕ → ℝ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hmono : Monotone w) (hw₀ : 0 ≤ w 0)
    (hprefix : ∀ k ≤ n, |∑ i ∈ range k, v i| ≤ C) :
    |∑ i ∈ range n, w i * v i| ≤ 2 * C * w n := by
  have hw (i : ℕ) : 0 ≤ w i := hw₀.trans (hmono (Nat.zero_le _))
  have htail :
      |∑ i ∈ range n, (w (i + 1) - w i) * (∑ j ∈ range (i + 1), v j)| ≤
        (w n - w 0) * C := by
    calc
      _ ≤ ∑ i ∈ range n, |(w (i + 1) - w i) * (∑ j ∈ range (i + 1), v j)| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, (w (i + 1) - w i) * C := by
        refine sum_le_sum fun i hi => ?_
        have hdiff := sub_nonneg.mpr (hmono (Nat.le_succ i))
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_left (hprefix _ (mem_range.mp hi)) hdiff
      _ = _ := by rw [← sum_mul, sum_diff]
  rw [summation_by_parts]
  calc
    _ ≤ |w n * (∑ i ∈ range n, v i)| +
        |∑ i ∈ range n, (w (i + 1) - w i) * (∑ j ∈ range (i + 1), v j)| := abs_sub _ _
    _ ≤ w n * C + (w n - w 0) * C := by
      rw [abs_mul, abs_of_nonneg (hw n)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hw n)) htail
    _ ≤ _ := by nlinarith only [mul_nonneg hw₀ hC]

/-- Weighted rectangular discrepancy bound, proved by applying summation
by parts in each coordinate. This covers both the constant and logarithmic
weights in V6's completed-interval lemma. -/
theorem weighted_rectangle_abs_le (e : ℕ → ℕ → ℝ) (w v : ℕ → ℝ) (n m : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hw : Monotone w) (hv : Monotone v) (hw₀ : 0 ≤ w 0) (hv₀ : 0 ≤ v 0)
    (hrect : ∀ k ≤ n, ∀ l ≤ m, |∑ i ∈ range k, ∑ j ∈ range l, e i j| ≤ C) :
    |∑ i ∈ range n, ∑ j ∈ range m, w i * (v j * e i j)| ≤ 4 * C * w n * v m := by
  let f (i : ℕ) := ∑ j ∈ range m, v j * e i j
  have hvp : 0 ≤ v m := hv₀.trans (hv (Nat.zero_le _))
  have hf : ∀ k ≤ n, |∑ i ∈ range k, f i| ≤ 2 * C * v m := by
    intro k hk
    have hswap : (∑ i ∈ range k, f i) = ∑ j ∈ range m, v j * ∑ i ∈ range k, e i j := by
      dsimp [f]
      rw [sum_comm]
      simp only [mul_sum]
    rw [hswap]
    apply weighted_prefix_abs_le v _ m hC hv hv₀
    intro l hl
    rw [sum_comm]
    exact hrect k hk l hl
  have hcap : 0 ≤ 2 * C * v m := mul_nonneg (mul_nonneg (by norm_num) hC) hvp
  calc
    _ = |∑ i ∈ range n, w i * f i| := by
      simp only [f, mul_sum]
    _ ≤ 2 * (2 * C * v m) * w n := weighted_prefix_abs_le w f n hcap hw hw₀ hf
    _ = _ := by ring

end Goldbach1745928.RectangleSummation
