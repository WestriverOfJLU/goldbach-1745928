import Goldbach174602.ExactGridNumerics

namespace Goldbach174602.CorrectionGeometry.ExactGrid

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The integer products and the rational comparison are evaluated by the
kernel. Successful evaluation also checks the per-product no-carry guards. -/
theorem exactGridTotal_checked :
    (exactGridTotal.map (fun r : ℚ => decide (r < (473564 : ℚ) / 1000000))).getD false = true := by
  decide +kernel

end Goldbach174602.CorrectionGeometry.ExactGrid
