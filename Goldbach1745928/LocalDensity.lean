import Goldbach1745928.PrimeReciprocalMass
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace Goldbach1745928.PrimeReciprocalMass

/-- The local density in V6 §2, on individual primes. -/
noncomputable def localDensity (N p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℝ) - 1) else 0

/-- Uniform bound on the number of prime divisors above an exponent cutoff. -/
theorem large_prime_divisors_card_le {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (hlarge : ∀ p ∈ S, (N : ℝ) ^ t ≤ p) : (S.card : ℝ) ≤ 1 / t := by
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hdiv : (∏ p ∈ S, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset S N.primeFactors id hS).trans (Nat.prod_primeFactors_dvd N)
  have hprod : (∏ p ∈ S, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) hdiv
  have hpow : ((N : ℝ) ^ t) ^ S.card ≤ (N : ℝ) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hN₀ _) hlarge).trans hprod
  have hrpow : (N : ℝ) ^ (t * (S.card : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_mul hN₀, Real.rpow_natCast, Real.rpow_one]
    exact hpow
  have hex := (Real.rpow_le_rpow_left_iff hN₁).mp hrpow
  exact (le_div_iff₀ ht).mpr (by linarith)

private theorem local_density_error {N p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    |localDensity N p - 1 / (p : ℝ)| ≤
      2 / (p : ℝ) ^ 2 + (if p ∣ N then 1 / (p : ℝ) else 0) := by
  have hx : (2 : ℝ) < p := by exact_mod_cast hp₂
  have hp₀ : (0 : ℝ) < p := by linarith
  have hp₁ : (0 : ℝ) < p - 1 := by linarith
  by_cases hd : p ∣ N
  · simp [localDensity, hd]
    positivity
  · simp only [localDensity, hp, hp₂, hd, not_false_eq_true, and_self, if_true, if_false, add_zero]
    rw [show 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * (p - 1)) by
      field_simp [hp₀.ne', hp₁.ne']; ring]
    rw [abs_of_nonneg (one_div_nonneg.mpr (mul_nonneg hp₀.le hp₁.le))]
    apply (div_le_div_iff₀ (mul_pos hp₀ hp₁) (pow_pos hp₀ 2)).mpr
    nlinarith only [mul_nonneg hp₀.le (show (0 : ℝ) ≤ p - 2 by linarith)]

private noncomputable def reciprocalSquare (n : ℕ) : ℝ := 2 / (n : ℝ) ^ 2

private theorem reciprocalSquare_summable : Summable reciprocalSquare := by
  change Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2)
  simpa only [mul_one_div] using
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 2

private theorem sum_reciprocalSquare_le_tail (S : Finset ℕ) (K : ℕ)
    (h : ∀ p ∈ S, K ≤ p) : ∑ p ∈ S, reciprocalSquare p ≤ ∑' n, reciprocalSquare (n + K) := by
  classical
  let image := S.image (fun p => p - K)
  have hs : Summable (fun n => reciprocalSquare (n + K)) :=
    (summable_nat_add_iff K).mpr reciprocalSquare_summable
  calc
    _ = ∑ n ∈ image, reciprocalSquare (n + K) := by
      unfold image
      rw [Finset.sum_image (fun x hx y hy hxy => by
        have := h x hx
        have := h y hy
        omega)]
      exact sum_congr rfl (fun p hp => by rw [Nat.sub_add_cancel (h p hp)])
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => by unfold reciprocalSquare; positivity)

/-- Replacing reciprocal primes by g_N and deleting primes dividing N
costs o(1), uniformly over the finite sets supported above N^t. -/
theorem local_density_mass_error_tendsto_zero (S : ℕ → Finset ℕ) {t : ℝ}
    (ht : 0 < t) (hprime : ∀ N p, p ∈ S N → p.Prime)
    (hlarge : ∀ N p, p ∈ S N → (N : ℝ) ^ t ≤ p) :
    Tendsto (fun N => ∑ p ∈ S N, |localDensity N p - 1 / (p : ℝ)|) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ t⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hpow
  have htail := (tendsto_sum_nat_add reciprocalSquare).comp hfloor
  have hquot : Tendsto (fun N : ℕ => (1 / t) / (N : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine squeeze_zero' (Eventually.of_forall fun N => sum_nonneg fun _ _ => abs_nonneg _) ?_
    (by simpa only [Function.comp_apply, zero_add] using htail.add hquot)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_gt_atTop 2] with N hN hz
  classical
  let D := (S N).filter (fun p => p ∣ N)
  have hsubset : D ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hps, hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime N p hps, hpd, by omega⟩
  have hc := large_prime_divisors_card_le hN ht hsubset
    (fun p hp => hlarge N p (mem_filter.mp hp).1)
  have hd : ∑ p ∈ D, 1 / (p : ℝ) ≤ (1 / t) / (N : ℝ) ^ t := by
    calc
      _ ≤ ∑ _p ∈ D, 1 / ((N : ℝ) ^ t) := sum_le_sum fun p hp =>
        one_div_le_one_div_of_le (by linarith) (hlarge N p (mem_filter.mp hp).1)
      _ = (D.card : ℝ) / (N : ℝ) ^ t := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hc (by linarith)
  have hsq : ∑ p ∈ S N, reciprocalSquare p ≤
      ∑' j, reciprocalSquare (j + ⌊(N : ℝ) ^ t⌋₊) :=
    sum_reciprocalSquare_le_tail _ _ (fun p hp => Nat.floor_le_of_le (hlarge N p hp))
  calc
    _ ≤ ∑ p ∈ S N, (reciprocalSquare p + (if p ∣ N then 1 / (p : ℝ) else 0)) := by
      refine sum_le_sum fun p hp => local_density_error (hprime N p hp) ?_
      exact_mod_cast hz.trans_le (hlarge N p hp)
    _ = (∑ p ∈ S N, reciprocalSquare p) + ∑ p ∈ D, 1 / (p : ℝ) := by
      rw [sum_add_distrib, sum_filter]
    _ ≤ _ := add_le_add hsq hd

open AnalyticNumberTheory.Mertens

noncomputable def exponentPrimes (N : ℕ) (a b : ℝ) : Finset ℕ :=
  primesUpTo ⌊(N : ℝ) ^ b⌋₊ \ primesUpTo ⌊(N : ℝ) ^ a⌋₊

/-- The one-dimensional local-density limit used in the marked transfer. -/
theorem exponent_local_density_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ exponentPrimes N a b, localDensity N p)
      atTop (𝓝 (Real.log (b / a))) := by
  have hpos : 0 < b := ha.trans_le hab
  have hhprime : ∀ N p, p ∈ exponentPrimes N a b → p.Prime :=
    fun _ _ hp => (mem_primesUpTo.mp (mem_sdiff.mp hp).1).1
  have hhlarge : ∀ N p, p ∈ exponentPrimes N a b → (N : ℝ) ^ a ≤ p := by
    intro N p hp
    have hf : ⌊(N : ℝ) ^ a⌋₊ < p := by
      apply lt_of_not_ge
      intro h
      exact (mem_sdiff.mp hp).2 (mem_primesUpTo.mpr ⟨hhprime N p hp, h⟩)
    exact le_of_lt ((Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg N) a)).mp hf)
  have hAbs := local_density_mass_error_tendsto_zero (fun N => exponentPrimes N a b) ha hhprime hhlarge
  have hdiff : Tendsto (fun N : ℕ => (∑ p ∈ exponentPrimes N a b, localDensity N p) -
      ∑ p ∈ exponentPrimes N a b, 1 / (p : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hAbs
    intro N
    rw [Real.norm_eq_abs, ← sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs ..
  have hprimeMass :
      Tendsto (fun N : ℕ => ∑ p ∈ exponentPrimes N a b, 1 / (p : ℝ)) atTop
        (𝓝 (Real.log (b / a))) := by
    refine (exponent_interval_tendsto_nat ha hpos).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hset : primesUpTo ⌊(N : ℝ) ^ a⌋₊ ⊆ primesUpTo ⌊(N : ℝ) ^ b⌋₊ :=
      primesUpTo_mono (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN' hab))
    unfold primeReciprocalSum exponentPrimes
    linarith only [Finset.sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hset]
  simpa using hdiff.add hprimeMass

theorem reciprocal_interval_mass_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b / a) ≤ (b - a) / a := by
  calc
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hab) ha)
    _ = _ := by field_simp [ha.ne']

end Goldbach1745928.PrimeReciprocalMass
