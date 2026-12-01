import Goldbach1745928.CompletedKernelEstimates
import Goldbach1745928.IntervalFourierBounds
import MathlibNt.AnalyticNumberTheory.LargeSieve.DirectConductorWeight

open Finset
open scoped Classical

namespace Goldbach1745928.FourierCompletion

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable def intervalResidueMultiplicity (q : ℕ) (A : ℤ) (L : ℕ) (u : ZMod q) : ℂ :=
  ((range L).filter (fun (i : ℕ) => (A : ZMod q) + (i : ZMod q) = u)).card

theorem intervalResidue_dft {q : ℕ} [NeZero q] (A : ℤ) (L : ℕ) (j : ZMod q) :
    ZMod.dft (intervalResidueMultiplicity q A L) j = intervalFourier q A L (-j) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, intervalResidueMultiplicity, intervalFourier]
  let residue (i : ℕ) : ZMod q := (A : ZMod q) + (i : ZMod q)
  let wave (i : ℕ) : ℂ := ZMod.stdAddChar (-j * residue i)
  calc
    _ = ∑ u : ZMod q, ∑ i ∈ (range L).filter (fun i => residue i = u), wave i := by
      refine sum_congr rfl fun u _ => ?_
      have he : ∑ i ∈ (range L).filter (fun i => residue i = u), wave i =
          ∑ i ∈ (range L).filter (fun i => residue i = u), ZMod.stdAddChar (-(u * j)) := by
        refine sum_congr rfl fun i hi => ?_
        unfold wave
        rw [show residue i = u from (mem_filter.mp hi).2]
        simp [mul_comm]
      rw [he]
      simp only [sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ = _ := sum_fiberwise_of_maps_to (g := residue) (fun _ _ => mem_univ _) wave

private theorem intervalFourier_norm_neg {q : ℕ} [NeZero q] (A : ℤ) (L : ℕ) (j : ZMod q) :
    ‖intervalFourier q A L (-j)‖ = ‖intervalFourier q A L j‖ := by
  have hc (u : ZMod q) : ZMod.stdAddChar (-u) = (starRingEnd ℂ) (ZMod.stdAddChar u) := by
    simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have h : intervalFourier q A L (-j) = (starRingEnd ℂ) (intervalFourier q A L j) := by
    simp only [intervalFourier, map_sum, neg_mul, hc]
  rw [h]
  exact Complex.norm_conj _

private theorem sum_zmod_univ_eq_range {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    ∑ j : ZMod q, f j = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm

private theorem sum_zmod_nonzero_eq_Ico {q : ℕ} [NeZero q] (f : ZMod q → ℝ) :
    ∑ j ∈ (univ : Finset (ZMod q)).erase 0, f j = ∑ k ∈ Ico 1 q, f (k : ZMod q) := by
  have h := sum_erase_add (univ : Finset (ZMod q)) f (mem_univ (0 : ZMod q))
  rw [sum_zmod_univ_eq_range, sum_range_eq_add_Ico _ (NeZero.pos q)] at h
  simp only [Nat.cast_zero] at h
  linarith only [h]

theorem normalized_interval_weighted_L1 {q : ℕ} [NeZero q] (A : ℤ) (L : ℕ) :
    (∑ j ∈ (univ : Finset (ZMod q)).erase 0,
      ‖fourierCoeff q (intervalResidueMultiplicity q A L) j‖ * Real.sqrt (q.gcd j.val)) ≤
    (q.divisors.card : ℝ) * (2 * (1 + Real.log q)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [sum_zmod_nonzero_eq_Ico]
  calc
    _ = (q : ℝ)⁻¹ * ∑ k ∈ Ico 1 q,
        ‖intervalFourier q A L (k : ZMod q)‖ * Real.sqrt (q.gcd k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkq : k < q := (mem_Ico.mp hk).2
      simp only [fourierCoeff, intervalResidue_dft, norm_mul, norm_inv, Complex.norm_natCast,
        intervalFourier_norm_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hkq, mul_assoc]
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (q.divisors.card : ℝ) * (2 * (1 + Real.log q))) :=
      mul_le_mul_of_nonneg_left (intervalFourier_gcd_L1 A L) (inv_nonneg.mpr hq.le)
    _ = _ := by field_simp [hq.ne']

/-- The discrepancy of the interval residue multiplicities, with the
product of their coprime masses as mean term. -/
noncomputable def intervalDiscrepancy (q : ℕ) [NeZero q] (a : (ZMod q)ˣ)
    (A B : ℤ) (L M : ℕ) : ℂ :=
  let f := intervalResidueMultiplicity q A L
  let g := intervalResidueMultiplicity q B M
  (∑ u : (ZMod q)ˣ, f u * g (↑(a * u⁻¹) : ZMod q)) -
    (∑ u : (ZMod q)ˣ, f u) * (∑ u : (ZMod q)ˣ, g u) / (q.totient : ℂ)

/-- The two completed intervals are bounded by a square root times
fixed divisor and logarithmic losses, uniformly in both interval lengths. -/
theorem intervalDiscrepancy_log_bound {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (A B : ℤ) (L M : ℕ) :
    ‖intervalDiscrepancy q a A B L M‖ ≤
      8 * (q.divisors.card : ℝ) ^ 5 * (1 + Real.log q) ^ 2 * Real.sqrt q := by
  let τ : ℝ := q.divisors.card
  let Q := Real.sqrt (q : ℝ)
  let H := 1 + Real.log (q : ℝ)
  have hqN : 0 < q := NeZero.pos q
  have hq : (0 : ℝ) < q := by exact_mod_cast hqN
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hqN
  have hτ : 1 ≤ τ := by
    dsimp only [τ]
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, hqN.ne'⟩⟩
  have hQ : 1 ≤ Q := by simpa [Q] using Real.sqrt_le_sqrt hq₁
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hq₁]
  have htot : (q : ℝ) / q.totient ≤ τ := by
    have he := mul_le_mul_of_nonneg_left
      (AnalyticNumberTheory.LargeSieve.inv_totient_le_card_divisors_div q hqN) hq.le
    rw [show (q : ℝ) * ((q.divisors.card : ℝ) / q) = τ by dsimp [τ]; field_simp [hq.ne']] at he
    simpa [div_eq_mul_inv] using he
  have hC : τ * Q + τ ^ 2 * q / q.totient ≤ 2 * τ ^ 3 * Q := by
    have hτ₀ : 0 ≤ τ := by linarith
    have hp : 0 ≤ (τ - 1) * (τ ^ 2 + τ) := mul_nonneg (sub_nonneg.mpr hτ)
      (add_nonneg (sq_nonneg τ) hτ₀)
    have h₁ : τ * Q ≤ τ ^ 3 * Q :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hp]) (by linarith)
    have h₂ : τ ^ 2 * q / q.totient ≤ τ ^ 3 * Q := by
      calc
        _ = τ ^ 2 * ((q : ℝ) / q.totient) := by ring
        _ ≤ τ ^ 2 * τ := mul_le_mul_of_nonneg_left htot (sq_nonneg _)
        _ = τ ^ 3 := by ring
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hQ
    linarith
  let w (T : ℤ) (U : ℕ) : ℝ :=
    ∑ j ∈ (univ : Finset (ZMod q)).erase 0,
      ‖fourierCoeff q (intervalResidueMultiplicity q T U) j‖ * Real.sqrt (q.gcd j.val)
  have hw (T : ℤ) (U : ℕ) : 0 ≤ w T U := by dsimp [w]; positivity
  have hw' (T : ℤ) (U : ℕ) : w T U ≤ τ * (2 * H) := normalized_interval_weighted_L1 T U
  change ‖intervalDiscrepancy q a A B L M‖ ≤ 8 * τ ^ 5 * H ^ 2 * Q
  calc
    _ ≤ (τ * Q + τ ^ 2 * q / q.totient) * w A L * w B M :=
      completed_discrepancy_norm_le a (intervalResidueMultiplicity q A L) (intervalResidueMultiplicity q B M)
    _ ≤ (2 * τ ^ 3 * Q) * (τ * (2 * H)) * (τ * (2 * H)) := by
      gcongr <;> first | exact hC | apply hw'
    _ = _ := by ring

/-- The complete two-interval bound with a power loss small enough for
the no-medium slot regime. Both intervals may contain full periods. -/
theorem intervalDiscrepancy_sqroot_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) (_ : NeZero q) (a : (ZMod q)ˣ) (A B : ℤ) (L M : ℕ),
      ‖intervalDiscrepancy q a A B L M‖ ≤ C * (q : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨D, hD, hbound⟩ := divisors_completion_loss (ε := ε / 5) (by linarith)
  refine ⟨8 * D ^ 5, by positivity, ?_⟩
  intro q _ a A B L M
  have hqN : 0 < q := NeZero.pos q
  have hq : (0 : ℝ) < q := by exact_mod_cast hqN
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hqN)
  let T : ℝ := q.divisors.card
  let H := 1 + Real.log (q : ℝ)
  let J := 3 + 2 * Real.log (q : ℝ)
  have hHJ : H ≤ J := by dsimp [H, J]; linarith
  have hJ : 1 ≤ J := by dsimp [J]; linarith
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hHpow : H ^ 2 ≤ J ^ 5 :=
    (pow_le_pow_left₀ hH hHJ 2).trans (pow_le_pow_right₀ hJ (by decide))
  have hTp : T ^ 5 * H ^ 2 ≤ (T * J) ^ 5 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hHpow (by positivity)
  calc
    _ ≤ 8 * T ^ 5 * H ^ 2 * Real.sqrt q := intervalDiscrepancy_log_bound a A B L M
    _ ≤ 8 * (T * J) ^ 5 * Real.sqrt q := by
      rw [mul_assoc (8 : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTp (by norm_num)) (by positivity)
    _ ≤ 8 * (D * (q : ℝ) ^ (ε / 5)) ^ 5 * Real.sqrt q := by
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ T * J) (hbound q hqN) 5
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) (by positivity)
    _ = _ := by
      have hp : ((q : ℝ) ^ (ε / 5)) ^ (5 : ℕ) = (q : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, hp, Real.sqrt_eq_rpow, ← mul_assoc (8 : ℝ) (D ^ 5),
        mul_assoc (8 * D ^ 5), ← Real.rpow_add hq]
      rw [add_comm ε]

end Goldbach1745928.FourierCompletion
