import Goldbach1745928.ExactGridNumerics

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The integer products and the rational comparison are evaluated by the
kernel. Successful evaluation also checks the per-product no-carry guards. -/
theorem exactGridTotal_tighter_checked :
    (exactGridTotal.map (fun r : ℚ => decide (r < (473556412 : ℚ) / 1000000000))).getD false = true := by
  decide +kernel

theorem exactGridTotal_checked :
    (exactGridTotal.map (fun r : ℚ => decide (r < (473564 : ℚ) / 1000000))).getD false = true := by
  have h := exactGridTotal_tighter_checked
  cases hr : exactGridTotal with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at h ⊢
    exact h.trans (by norm_num)

end Goldbach1745928.CorrectionGeometry.ExactGrid
