import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace Goldbach1745928.CorrectionGeometry

/-- The descent-number recurrence used in the supplementary verifier. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j =>
    if j < n + 1 then
      (j + 1) * eulerian n j +
        (n + 1 - j) * (if j = 0 then 0 else eulerian n (j - 1))
    else 0

/-- The numerator of the positive-orthant inclusion-exclusion formula
at an integer cutoff, before dividing by the factorial. -/
def cubeCumulativeNumerator (n j : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((j - i : ℕ) : ℤ) ^ n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- The only dimensions needed in V6 are at most ten. The recurrence
and the inclusion-exclusion difference agree in the entire used range.
This finite check is carried out by kernel reduction. -/
theorem cube_slice_numerator_table :
    ∀ n j : Fin 11, 0 < n.val → j.val < n.val →
      cubeCumulativeNumerator n.val (j.val + 1) - cubeCumulativeNumerator n.val j.val =
        (eulerian n.val j.val : ℤ) := by
  decide

theorem cube_slice_numerator {n j : ℕ} (hn : 0 < n) (hmax : n ≤ 10) (hj : j < n) :
    cubeCumulativeNumerator n (j + 1) - cubeCumulativeNumerator n j = (eulerian n j : ℤ) :=
  cube_slice_numerator_table ⟨n, Nat.lt_succ_of_le hmax⟩
    ⟨j, hj.trans (Nat.lt_succ_of_le hmax)⟩ hn hj

end Goldbach1745928.CorrectionGeometry
