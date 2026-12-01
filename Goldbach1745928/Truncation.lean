import Goldbach1745928.LabelledConvolution
import Goldbach1745928.Normalization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

open Filter Finset
open scoped Topology

namespace Goldbach1745928.Truncation

open Goldbach1745928.LabelledConvolution

/-- The number of labelled tuples with small products, including tuples
with repeated primes. The factorial bound is on the actual product fibers. -/
theorem card_le_cutoff_mul_factorial {box : Finset (List ℕ)} {cutoff R : ℕ}
    (hprime : ∀ xs ∈ box, ∀ p ∈ xs, p.Prime)
    (hrank : ∀ xs ∈ box, xs.length ≤ R)
    (hcut : ∀ xs ∈ box, xs.prod ≤ cutoff) :
    box.card ≤ cutoff * R.factorial := by
  classical
  have hmaps : (box : Set (List ℕ)).MapsTo List.prod (Icc 1 cutoff : Finset ℕ) := by
    intro xs hx
    have hp : 0 < xs.prod := List.prod_pos (fun p hp => (hprime xs hx p hp).pos)
    exact Finset.mem_Icc.mpr ⟨hp, hcut xs hx⟩
  calc
    box.card = ∑ q ∈ Icc 1 cutoff, (box.filter (fun xs => xs.prod = q)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _q ∈ Icc 1 cutoff, R.factorial := by
      exact Finset.sum_le_sum fun q _ => by
        rw [← coeff_eq_fiber_card]
        exact group_coefficient_le_factorial hprime hrank
    _ = cutoff * R.factorial := by simp

/-- The upper bound for the normalized contribution removed at the
logarithmic product cutoff in §§3–6. -/
theorem cutoff_div_H_le {N k : ℕ} (hN : 2 ≤ N) (hlog : 1 ≤ Real.log (N : ℝ)) (hk : 3 ≤ k) :
    (N : ℝ) / Real.log (N : ℝ) ^ k / H N ≤ 1 / (universalFactor * Real.log (N : ℝ)) := by
  have hlogp : 0 < Real.log (N : ℝ) := by linarith
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbase : 0 < universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2) :=
    mul_pos universalFactor_pos (div_pos hNp (pow_pos hlogp 2))
  calc
    _ ≤ ((N : ℝ) / Real.log (N : ℝ) ^ 3) / H N :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_left hNp.le (pow_pos hlogp 3) (pow_le_pow_right₀ hlog hk))
        (H_pos hN).le
    _ ≤ ((N : ℝ) / Real.log (N : ℝ) ^ 3) /
          (universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) hbase (normalized_base_le N)
    _ = _ := by
      field_simp [hlogp.ne', hNp.ne', universalFactor_pos.ne']

/-- Removing small prime-tuple products costs o(H_N), uniformly over
any family satisfying the fixed-rank and product bounds. -/
theorem truncated_tuples_normalized_tendsto_zero
    (boxes : ℕ → Finset (List ℕ)) {k R : ℕ} (hk : 3 ≤ k)
    (hprime : ∀ N xs, xs ∈ boxes N → ∀ p ∈ xs, p.Prime)
    (hrank : ∀ N xs, xs ∈ boxes N → xs.length ≤ R)
    (hcut : ∀ N xs, xs ∈ boxes N → xs.prod ≤ ⌊(N : ℝ) / Real.log (N : ℝ) ^ k⌋₊) :
    Tendsto (fun N : ℕ => ((boxes N).card : ℝ) / H N) atTop (𝓝 0) := by
  have hlogTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => (R.factorial : ℝ) /
      (universalFactor * Real.log (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlogTop.const_mul_atTop universalFactor_pos)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (H_pos hN).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hlogTop.eventually_ge_atTop 1] with N hN hl
    have hNat := card_le_cutoff_mul_factorial (hprime N) (hrank N) (hcut N)
    have hlp : 0 < Real.log (N : ℝ) := by linarith
    have hnum : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ k :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg hlp.le _)
    have hcount :
        ((boxes N).card : ℝ) ≤ ((N : ℝ) / Real.log (N : ℝ) ^ k) * (R.factorial : ℝ) :=
      (by exact_mod_cast hNat : ((boxes N).card : ℝ) ≤
        (⌊(N : ℝ) / Real.log (N : ℝ) ^ k⌋₊ : ℝ) * (R.factorial : ℝ)).trans
        (mul_le_mul_of_nonneg_right (Nat.floor_le hnum) (Nat.cast_nonneg _))
    apply (div_le_div_of_nonneg_right hcount (H_pos hN).le).trans
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left (cutoff_div_H_le hN hl hk) (Nat.cast_nonneg R.factorial)

end Goldbach1745928.Truncation
