import Goldbach1745928.ModulusFactorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Goldbach1745928.ModulusFactorization

/-- The four size inequalities in Lichtman's Proposition 5.2. The absolute
residue is `a`, and `U` is the first scale of the bilinear product. -/
structure PhysicalDistributionBounds (ε x a U Q₁ Q₂ Q₃ : ℝ) : Prop where
  first : Q₁ < U / x ^ ε
  second : U ^ 2 * Q₂ * Q₃ ^ 2 < x ^ (1 - 8 * ε)
  third : a ^ theta * U * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε)
  fourth : (U * Q₃ / Q₂) ^ (2 * theta) * U * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε)

theorem DistributionBounds.to_physical {ε x a u q₁ q₂ q₃ : ℝ} (hx : 1 < x)
    (h : DistributionBounds ε a u q₁ q₂ q₃) :
    PhysicalDistributionBounds ε x (x ^ a) (x ^ u) (x ^ q₁) (x ^ q₂) (x ^ q₃) := by
  have hx₀ : 0 < x := by linarith
  constructor
  · rw [← Real.rpow_sub hx₀]
    exact (Real.rpow_lt_rpow_left_iff hx).mpr h.first
  · simp only [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    apply (Real.rpow_lt_rpow_left_iff hx).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [h.second]
  · simp only [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    apply (Real.rpow_lt_rpow_left_iff hx).mpr
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h.third]
  · simp only [← Real.rpow_natCast, ← Real.rpow_sub hx₀,
      ← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    apply (Real.rpow_lt_rpow_left_iff hx).mpr
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h.fourth]

private theorem rpow_logRatio {x z : ℝ} (hx : 1 < x) (hz : 0 < z) :
    x ^ (Real.log z / Real.log x) = z := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  rw [mul_comm (Real.log x), div_mul_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hz]

/-- The log-scale stability estimate gives the physical conditions for the
actual residue and dyadic scales, without requiring exact power inputs. -/
theorem physicalDistribution_of_logBounds {ε x a U Q₁ Q₂ Q₃ : ℝ} (hx : 1 < x)
    (ha : 0 < a) (hU : 0 < U) (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃)
    (h : DistributionBounds ε (Real.log a / Real.log x) (Real.log U / Real.log x)
      (Real.log Q₁ / Real.log x) (Real.log Q₂ / Real.log x) (Real.log Q₃ / Real.log x)) :
    PhysicalDistributionBounds ε x a U Q₁ Q₂ Q₃ := by
  simpa only [rpow_logRatio hx ha, rpow_logRatio hx hU, rpow_logRatio hx hQ₁,
    rpow_logRatio hx hQ₂, rpow_logRatio hx hQ₃] using h.to_physical hx

end Goldbach1745928.ModulusFactorization
