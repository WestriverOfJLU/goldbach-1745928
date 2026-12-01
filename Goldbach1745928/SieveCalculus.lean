import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace Goldbach1745928.SieveCalculus

/-- The scaling rule in V6 (B). It applies to either normalized sieve
profile when paired with the other profile in its differential equation. -/
theorem scaled_profile_deriv (F G : ℝ → ℝ) {R u : ℝ} (hR : R ≠ 0) (hu : u ≠ 0)
    (h : HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u)) :
    HasDerivAt (fun v => F (R / v) / v) (-G (R / u - 1) / u ^ 2) u := by
  have harg : HasDerivAt (fun v : ℝ => R / v) (-R / u ^ 2) u := by
    simpa using (hasDerivAt_const u R).fun_div (hasDerivAt_id u) hu
  have hcomp : HasDerivAt (fun v => (R / v) * F (R / v) / R)
      (G (R / u - 1) * (-R / u ^ 2) / R) u := (h.comp u harg).div_const R
  have hev : (fun v => F (R / v) / v) =ᶠ[𝓝 u] (fun v => (R / v) * F (R / v) / R) := by
    filter_upwards [eventually_ne_nhds hu] with v hv
    field_simp [hR, hv]
  have hscale : G (R / u - 1) * (-R / u ^ 2) / R = -G (R / u - 1) / u ^ 2 := by
    field_simp [hR, hu]
  rw [hscale] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

/-- The integrated form of (B) used to compare a fourth mark at the
default cap with the child at the larger cap. -/
theorem scaled_profile_integral (F G : ℝ → ℝ) {R a b : ℝ} (hR : R ≠ 0)
    (hpos : ∀ u ∈ Set.uIcc a b, u ≠ 0)
    (h : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u))
    (hi : IntervalIntegrable (fun u => G (R / u - 1) / u ^ 2) MeasureTheory.volume a b) :
    F (R / a) / a - F (R / b) / b = ∫ u in a..b, G (R / u - 1) / u ^ 2 := by
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun v => F (R / v) / v) (-(G (R / u - 1) / u ^ 2)) u := by
    intro u hu
    simpa only [neg_div] using scaled_profile_deriv F G hR (hpos u hu) (h u hu)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.neg
  rw [intervalIntegral.integral_neg] at heq
  linarith only [heq]

/-- The inverse-square decay step in §4. For the application, D is the
difference of the upper and lower normalized sieve profiles. -/
theorem profile_difference_tail (D : ℝ → ℝ) {s₀ s : ℝ}
    (hs₀ : 3 ≤ s₀) (hs : s₀ ≤ s) (hmono : AntitoneOn D (Set.Ici 2))
    (h : ∀ u ≥ s₀, HasDerivAt (fun v => v * D v) (-D (u - 1)) u) :
    D s ≤ (s₀ ^ 2 * D s₀) / s ^ 2 := by
  have hderiv : ∀ u ≥ s₀, HasDerivAt (fun v => v * (v * D v))
      (u * (D u - D (u - 1))) u := by
    intro u hu
    have hm := (hasDerivAt_id u).fun_mul (h u hu)
    change HasDerivAt (fun v => v * (v * D v)) (1 * (u * D u) + u * (-D (u - 1))) u at hm
    convert hm using 1
    ring
  have ha : AntitoneOn (fun v => v * (v * D v)) (Set.Ici s₀) := by
    have hdiff : DifferentiableOn ℝ (fun v => v * (v * D v)) (Set.Ici s₀) :=
      fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici s₀) hdiff.continuousOn
      (hdiff.mono interior_subset) ?_
    intro u hu
    have hu₁ : s₀ ≤ u := interior_subset hu
    rw [(hderiv u hu₁).deriv]
    have hm : D u ≤ D (u - 1) :=
      hmono (show 2 ≤ u - 1 by linarith) (show 2 ≤ u by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hm)
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < s) 2)).mpr
  have hh := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  nlinarith only [hh]

end Goldbach1745928.SieveCalculus
