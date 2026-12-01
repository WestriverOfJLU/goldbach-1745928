import Goldbach1745928.LocalDensity
import Goldbach1745928.Normalization
import AnalyticNumberTheory.Mertens.Theorems

open Finset Filter Real
open scoped Topology

namespace Goldbach1745928.PrimeReciprocalMass

open AnalyticNumberTheory.Mertens

noncomputable def localCorrection (N p : ℕ) : ℝ :=
  if 2 < p ∧ p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

private noncomputable def atTwo (p : ℕ) : ℝ := if p = 2 then 2 else 1

/-- The exact Euler-factor identity behind the V6 sieve normalization. -/
theorem local_euler_factor (N p : ℕ) (hp : p.Prime) :
    1 - localDensity N p =
      atTwo p * (1 - 1 / (p : ℝ)) * (1 - primeDefect p) * localCorrection N p := by
  by_cases h₂ : p = 2
  · subst p
    norm_num [localDensity, atTwo, primeDefect, localCorrection]
  have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (fun heq => h₂ heq.symm)
  have hreal : (2 : ℝ) < p := by exact_mod_cast hp₂
  have h₀ : (p : ℝ) ≠ 0 := by linarith
  have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have h₃ : (p : ℝ) - 2 ≠ 0 := by linarith
  by_cases hd : p ∣ N <;>
    simp [localDensity, atTwo, primeDefect, localCorrection, hp, hp₂, h₂, hd] <;>
    field_simp [h₀, h₁, h₃] <;> ring

/-- The finite product splits into the standard Mertens product and
the two factors of the Goldbach singular series, at the same cutoff. -/
theorem finite_sieve_product_factorization (N : ℕ) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (h₂ : 2 ∈ S) :
    (∏ p ∈ S, (1 - localDensity N p)) =
      2 * (∏ p ∈ S, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ S, (1 - primeDefect p)) * (∏ p ∈ S, localCorrection N p) := by
  calc
    _ = ∏ p ∈ S, atTwo p * (1 - 1 / (p : ℝ)) * (1 - primeDefect p) * localCorrection N p :=
      prod_congr rfl (fun p hp => local_euler_factor N p (hprime p hp))
    _ = _ := by
      simp only [prod_mul_distrib]
      rw [show (∏ p ∈ S, atTwo p) = 2 by
        rw [prod_eq_single 2]
        · simp [atTwo]
        · intro p _ hp; simp [atTwo, hp]
        · exact fun h => (h h₂).elim]

/-- Mertens' product with its actual Euler--Mascheroni coefficient. -/
theorem log_mul_prime_product_tendsto :
    Tendsto (fun n : ℕ => log (n : ℝ) * primeProduct n) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  let c := exp (-Real.eulerMascheroniConstant)
  obtain ⟨C, _, hC⟩ := primeProduct_mertens_nat
  have htop : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC₀ : Tendsto (fun n : ℕ => C / log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hd : Tendsto (fun n : ℕ => log (n : ℝ) * primeProduct n - c) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hC₀
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hl : 0 < log (n : ℝ) := log_pos hn₁
    rw [Real.norm_eq_abs, show log (n : ℝ) * primeProduct n - c =
      log (n : ℝ) * (primeProduct n - c / log (n : ℝ)) by field_simp [hl.ne'],
      abs_mul, abs_of_pos hl]
    calc
      _ ≤ log (n : ℝ) * (C / (log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hC n hn) hl.le
      _ = _ := by field_simp [hl.ne']
  simpa [c] using hd.add (tendsto_const_nhds (x := c))

end Goldbach1745928.PrimeReciprocalMass
