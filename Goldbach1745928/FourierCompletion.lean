import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Goldbach1745928.FourierCompletion

/-- The complete Weil envelope consumed by V6's two-interval completion.
Multiplying the second frequency by a primitive residue preserves its
common divisor with the modulus. -/
theorem shifted_weil {q : ℕ} [NeZero q] (j : ZMod q) (a k : ℕ) (ha : Nat.Coprime a q) :
    ‖completeKloosterman q j (↑(a * k) : ℤ)‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (j.val.gcd k)) * Real.sqrt q := by
  have hcancel : q.gcd (j.val.gcd (a * k)) = q.gcd (j.val.gcd k) := by
    calc
      _ = j.val.gcd ((a * k).gcd q) := by ac_rfl
      _ = j.val.gcd (k.gcd q) := by rw [ha.gcd_mul_left_cancel k]
      _ = _ := by ac_rfl
  simpa only [Int.natAbs_natCast, hcancel] using
    completeKloosterman_weil_zmod q j (↑(a * k) : ℤ)

noncomputable def ramanujan (q : ℕ) [NeZero q] (j : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (j * (u : ZMod q))

noncomputable def unitKernel (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (j k : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar
    (j * (u : ZMod q) + k * (↑(a * u⁻¹) : ZMod q))

theorem ramanujan_zero {q : ℕ} [NeZero q] : ramanujan q 0 = (q.totient : ℂ) := by
  simp [ramanujan, ZMod.card_units_eq_totient]

theorem unitKernel_right_zero {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (j : ZMod q) :
    unitKernel q a j 0 = ramanujan q j := by
  simp [unitKernel, ramanujan]

theorem unitKernel_left_zero {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (k : ZMod q) :
    unitKernel q a 0 k = ramanujan q k := by
  let e : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.inv _).trans (Equiv.mulLeft a)
  simpa [unitKernel, ramanujan, e] using
    e.sum_comp (fun u => ZMod.stdAddChar (k * (u : ZMod q)))

/-- The two axes and their common origin cancel in the coprime-mean
subtraction in V6 Lemma "Two completed intervals". -/
theorem axes_cancel {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (j k : ZMod q) :
    (j = 0 ∨ k = 0) →
      unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ) = 0 := by
  have ht : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rintro (rfl | rfl)
  · rw [unitKernel_left_zero, ramanujan_zero]
    field_simp; ring
  · rw [unitKernel_right_zero, ramanujan_zero]
    field_simp; ring

noncomputable def fourierCoeff (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (j : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft f j

private theorem inversion {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (u : ZMod q) :
    f u = ∑ j : ZMod q, fourierCoeff q f j * ZMod.stdAddChar (j * u) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) u
  simp only [ZMod.invDFT_apply, smul_eq_mul] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold fourierCoeff
  ring

private theorem sum_units {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ u : (ZMod q)ˣ, f (u : ZMod q) =
    ∑ j : ZMod q, fourierCoeff q f j * ramanujan q j := by
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ j : ZMod q,
        fourierCoeff q f j * ZMod.stdAddChar (j * (u : ZMod q)) :=
      sum_congr rfl fun _ _ => inversion _ _
    _ = _ := by rw [sum_comm]; simp only [ramanujan, mul_sum]

private theorem sum_kernel {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (f g : ZMod q → ℂ) :
    ∑ u : (ZMod q)ˣ, f (u : ZMod q) * g (↑(a * u⁻¹) : ZMod q) =
    ∑ j : ZMod q, ∑ k : ZMod q, fourierCoeff q f j * fourierCoeff q g k * unitKernel q a j k := by
  calc
    _ = ∑ u : (ZMod q)ˣ, ∑ j : ZMod q, ∑ k : ZMod q,
        (fourierCoeff q f j * ZMod.stdAddChar (j * (u : ZMod q))) *
          (fourierCoeff q g k * ZMod.stdAddChar (k * (↑(a * u⁻¹) : ZMod q))) := by
      refine sum_congr rfl fun u _ => ?_
      rw [inversion f, inversion g]
      simp only [sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp only [unitKernel, mul_sum, AddChar.map_add_eq_mul]
      exact sum_congr rfl fun u _ => by ring

/-- Exact completed discrepancy for arbitrary functions of the two
residues. Interval residue multiplicities are a specialization. -/
theorem completed_discrepancy {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (f g : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f (u : ZMod q) * g (↑(a * u⁻¹) : ZMod q)) -
      (∑ u : (ZMod q)ˣ, f (u : ZMod q)) * (∑ u : (ZMod q)ˣ, g (u : ZMod q)) / (q.totient : ℂ) =
    ∑ j : ZMod q, ∑ k : ZMod q, fourierCoeff q f j * fourierCoeff q g k *
      (unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ)) := by
  have hmean :
      (∑ j : ZMod q, fourierCoeff q f j * ramanujan q j) *
          (∑ k : ZMod q, fourierCoeff q g k * ramanujan q k) / (q.totient : ℂ) =
      ∑ j : ZMod q, ∑ k : ZMod q,
        fourierCoeff q f j * fourierCoeff q g k * (ramanujan q j * ramanujan q k / (q.totient : ℂ)) := by
    simp only [div_eq_mul_inv]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_kernel, sum_units f, sum_units g, hmean, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end Goldbach1745928.FourierCompletion
