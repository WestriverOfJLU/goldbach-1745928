import Goldbach1745928.FourierCompletion
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
open scoped Classical

namespace Goldbach1745928.FourierCompletion

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem divisible_frequencies_as_image {d m : ℕ} (hd : 0 < d) :
    (Ico 1 (d * m)).filter (fun k => d ∣ k) = (Ico 1 m).image (fun j => d * j) := by
  ext k
  constructor
  · rintro hk
    obtain ⟨hkm, j, rfl⟩ := mem_filter.mp hk
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hkm
    have hj : 1 ≤ j := by
      by_contra! hj
      have : j = 0 := by omega
      simp [this] at hpos
    exact mem_image.mpr ⟨j, mem_Ico.mpr ⟨hj, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩
  · rintro hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hj₀, hj₁⟩ := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.mul_pos hd (by omega), Nat.mul_lt_mul_of_pos_left hj₁ hd⟩, ⟨j, rfl⟩⟩

/-- The logarithmic L1 bound for nonzero frequencies divisible by a fixed
divisor. Arbitrary interval lengths are allowed. The zero frequency is
absent, so full periods cause no loss. -/
theorem intervalFourier_divisor_L1 {q : ℕ} [NeZero q] (A : ℤ) (L d : ℕ)
    (hd : 0 < d) (hdiv : d ∣ q) :
    (∑ k ∈ (Ico 1 q).filter (fun k => d ∣ k), ‖intervalFourier q A L (k : ZMod q)‖) ≤
      (q : ℝ) / d * (2 * (1 + Real.log q)) := by
  obtain ⟨m, hm⟩ := hdiv
  subst q
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (fun h => (NeZero.ne (d * m)) (by simp [h]))
  have hm₁ : m ≤ d * m := Nat.le_mul_of_pos_left m hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [divisible_frequencies_as_image hd,
    sum_image (fun j _ k _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  calc
    _ ≤ ∑ j ∈ Ico 1 m, (m : ℝ) * ((j : ℝ)⁻¹ + ((m - j : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hj₀, hj₁⟩ := mem_Ico.mp hj
      have hjp : 0 < j := hj₀
      have hb := intervalFourier_norm_le_reciprocals (q := d * m) A L (d * j)
        (Nat.mul_pos hd hjp) (Nat.mul_lt_mul_of_pos_left hj₁ hd)
      apply hb.trans_eq
      rw [← Nat.mul_sub_left_distrib, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have hjR : (0 : ℝ) < j := by exact_mod_cast hjp
      have hkR : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hj₁)
      field_simp [hdR.ne', hjR.ne', hkR.ne']
    _ = (m : ℝ) * (2 * ∑ j ∈ Ico 1 m, (j : ℝ)⁻¹) := by
      rw [← mul_sum, sum_add_distrib,
        sum_Ico_reflect (fun n : ℕ => (n : ℝ)⁻¹) 1 (m := m) (n := m) (by omega)]
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
      ring
    _ ≤ (m : ℝ) * (2 * (harmonic m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_Icc.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.le⟩)
        (fun _ _ _ => by positivity)
    _ ≤ (m : ℝ) * (2 * (1 + Real.log (d * m : ℕ))) := by
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
      have hmR' : (m : ℝ) ≤ (d * m : ℕ) := by exact_mod_cast hm₁
      have hlog := Real.log_le_log hmR hmR'
      have hh := harmonic_le_one_add_log m
      gcongr
      linarith
    _ = _ := by
      rw [Nat.cast_mul]
      field_simp [hdR.ne']

/-- L1 bound with the square root of the gcd factor from the complete
Weil estimate. The same bound pays both frequency variables. -/
theorem intervalFourier_gcd_L1 {q : ℕ} [NeZero q] (A : ℤ) (L : ℕ) :
    (∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ * Real.sqrt (q.gcd k)) ≤
      (q : ℝ) * (q.divisors.card : ℝ) * (2 * (1 + Real.log q)) := by
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ 1 + Real.log (q : ℝ) := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith [Real.log_nonneg hq₁]
  calc
    _ ≤ ∑ k ∈ Ico 1 q, ∑ d ∈ q.divisors,
        if d ∣ k then ‖intervalFourier q A L (k : ZMod q)‖ * Real.sqrt d else 0 := by
      refine sum_le_sum fun k _ => ?_
      have hgd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q k, NeZero.ne q⟩
      have hs := single_le_sum (s := q.divisors)
        (f := fun d => if d ∣ k then ‖intervalFourier q A L (k : ZMod q)‖ * Real.sqrt d else 0)
        (fun d _ => by split_ifs <;> positivity) hgd
      simpa [Nat.gcd_dvd_right] using hs
    _ = ∑ d ∈ q.divisors, (∑ k ∈ (Ico 1 q).filter (fun k => d ∣ k),
          ‖intervalFourier q A L (k : ZMod q)‖) * Real.sqrt d := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_mul, sum_filter]
    _ ≤ ∑ _d ∈ q.divisors, (q : ℝ) * (2 * (1 + Real.log q)) := by
      refine sum_le_sum fun d hd => ?_
      have hd₀ := Nat.pos_of_mem_divisors hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd₀
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
      have hsqrt : Real.sqrt (d : ℝ) ≤ d := by
        have hh := Real.sq_sqrt hdR.le
        nlinarith [Real.sqrt_nonneg (d : ℝ), mul_nonneg (sub_nonneg.mpr hd₁) hdR.le]
      calc
        _ ≤ ((q : ℝ) / d * (2 * (1 + Real.log q))) * Real.sqrt d :=
          mul_le_mul_of_nonneg_right
            (intervalFourier_divisor_L1 A L d hd₀ (Nat.mem_divisors.mp hd).1)
            (Real.sqrt_nonneg _)
        _ ≤ ((q : ℝ) / d * (2 * (1 + Real.log q))) * d :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = _ := by field_simp [hdR.ne']
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end Goldbach1745928.FourierCompletion
