import AnalyticNumberTheory.Mertens.PartialSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Real
open scoped Topology

namespace Goldbach1745928.PrimeReciprocalMass

open AnalyticNumberTheory.Mertens

noncomputable def error (x : ℝ) : ℝ :=
  primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant)

theorem error_tendsto_zero : Tendsto error atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := mertensSecond_eventually
  have hc : Tendsto (fun x : ℝ => C / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  apply squeeze_zero_norm' _ hc
  simpa only [error, Real.norm_eq_abs] using hC

/-- On every fixed positive exponent interval the reciprocal prime mass
converges to the integral of dt/t. The floor conventions here count
the interval open at its left endpoint and closed at its right endpoint. -/
theorem exponent_interval_tendsto {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => primeReciprocalSum ⌊x ^ b⌋₊ - primeReciprocalSum ⌊x ^ a⌋₊)
      atTop (𝓝 (log (b / a))) := by
  have herr := (error_tendsto_zero.comp (tendsto_rpow_atTop hb)).sub
    (error_tendsto_zero.comp (tendsto_rpow_atTop ha))
  have hlimit : Tendsto (fun x : ℝ => log (b / a) + (error (x ^ b) - error (x ^ a)))
      atTop (𝓝 (log (b / a))) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add herr
  refine hlimit.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : 0 < log x := log_pos hx
  unfold error
  rw [Real.log_rpow (by linarith : 0 < x), Real.log_rpow (by linarith : 0 < x)]
  rw [Real.log_mul hb.ne' hlog.ne', Real.log_mul ha.ne' hlog.ne',
    Real.log_div hb.ne' ha.ne']
  ring

/-- The natural sequence used in the paper, obtained without changing
the exponent interval or imposing a subsequence. -/
theorem exponent_interval_tendsto_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ => primeReciprocalSum ⌊(N : ℝ) ^ b⌋₊ -
      primeReciprocalSum ⌊(N : ℝ) ^ a⌋₊) atTop (𝓝 (log (b / a))) :=
  (exponent_interval_tendsto ha hb).comp tendsto_natCast_atTop_atTop

end Goldbach1745928.PrimeReciprocalMass
