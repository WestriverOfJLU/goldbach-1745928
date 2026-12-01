import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Goldbach1745928.HeathBrown

open ArithmeticFunction

/-- The Möbius function restricted to an initial segment. -/
noncomputable def mobiusCut (Y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ Y then (μ : ArithmeticFunction ℝ) n else 0, by simp⟩

private theorem left_factor_le {n : ℕ} {ab : ℕ × ℕ} (h : ab ∈ n.divisorsAntidiagonal) :
    ab.1 ≤ n := by
  have hprod := (Nat.mem_divisorsAntidiagonal.mp h).1
  have hpos := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal h)
  exact hprod ▸ Nat.le_mul_of_pos_right ab.1 hpos

theorem mobiusCut_mul_zeta_apply {Y n : ℕ} (h : n ≤ Y) :
    (mobiusCut Y * ζ) n = (1 : ArithmeticFunction ℝ) n := by
  rw [← coe_moebius_mul_coe_zeta, mul_apply, mul_apply]
  refine sum_congr rfl fun ab hab => ?_
  have hleft := (left_factor_le hab).trans h
  simp [mobiusCut, hleft]

private theorem mul_zero_below {f g : ArithmeticFunction ℝ} {u v n : ℕ}
    (hf : ∀ a < u, f a = 0) (hg : ∀ b < v, g b = 0) (hn : n < u * v) :
    (f * g) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun ab hab => ?_
  by_cases ha : ab.1 < u
  · simp [hf ab.1 ha]
  · have hb : ab.2 < v := by
      by_contra! h₂
      have hprod := Nat.mul_le_mul (le_of_not_gt ha) h₂
      rw [(Nat.mem_divisorsAntidiagonal.mp hab).1] at hprod
      exact (not_le_of_gt hn) hprod
    simp [hg ab.2 hb]

private theorem pow_zero_below {f : ArithmeticFunction ℝ} {m : ℕ}
    (hf : ∀ a < m, f a = 0) (j : ℕ) :
    ∀ n < m ^ j, (f ^ j) n = 0 := by
  induction j with
  | zero =>
    intro n hn
    have hzero : n = 0 := by simpa using hn
    subst n
    simp
  | succ j ih =>
    intro n hn
    rw [pow_succ] at hn ⊢
    exact mul_zero_below ih hf hn

private theorem nat_smul_eval (k : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (k • f) n = k • f n := by
  induction k with
  | zero => simp
  | succ k ih => simp only [succ_nsmul, ArithmeticFunction.add_apply, ih]

/-- The order-three Heath--Brown identity used in V6. The sharp condition
is that three integers strictly exceeding the cutoff cannot multiply to n.
All multiplications of arithmetic functions here are Dirichlet convolutions. -/
theorem order_three {Y n : ℕ} (hn : n < (Y + 1) ^ 3) :
    Λ n =
      3 * (mobiusCut Y * ArithmeticFunction.log) n -
      3 * (mobiusCut Y ^ 2 * ζ * ArithmeticFunction.log) n +
          (mobiusCut Y ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 * ArithmeticFunction.log) n := by
  let M := mobiusCut Y
  let E : ArithmeticFunction ℝ := 1 - M * ζ
  have hE : ∀ d < Y + 1, E d = 0 := by
    intro d hd
    have hm : (M * ζ) d = (1 : ArithmeticFunction ℝ) d := mobiusCut_mul_zeta_apply (by omega)
    simp only [E, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
    rw [hm, add_neg_cancel]
  have hon : ((E ^ 3) * Λ) n = 0 := by
    apply mul_zero_below (u := (Y + 1) ^ 3) (v := 1)
    · exact pow_zero_below hE 3
    · intro d hd
      have hzero : d = 0 := by omega
      simp [hzero]
    · simpa using hn
  have hid : Λ - ((3 : ℕ) • (M * ArithmeticFunction.log) -
        (3 : ℕ) • (M ^ 2 * ζ * ArithmeticFunction.log) +
        M ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 * ArithmeticFunction.log) = E ^ 3 * Λ := by
    rw [← zeta_mul_vonMangoldt]
    dsimp only [E]
    simp only [nsmul_eq_mul]
    ring
  have hp := (congrArg (fun f : ArithmeticFunction ℝ => f n) hid).trans hon
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, nat_smul_eval] at hp
  apply sub_eq_zero.mp
  simpa only [M, sub_eq_add_neg, nsmul_eq_mul,
    Nat.cast_ofNat] using hp

/-- With cutoff floor(X^(1/3)), the same identity holds on all integers
through the actual real endpoint X, including nonintegral endpoints. -/
theorem order_three_on_interval {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : (n : ℝ) ≤ X) :
    let Y := ⌊X ^ (1 / 3 : ℝ)⌋₊
    Λ n =
      3 * (mobiusCut Y * ArithmeticFunction.log) n -
      3 * (mobiusCut Y ^ 2 * ζ * ArithmeticFunction.log) n +
          (mobiusCut Y ^ 3 * (ζ : ArithmeticFunction ℝ) ^ 2 * ArithmeticFunction.log) n := by
  dsimp only
  have hc : X ^ (1 / 3 : ℝ) < (⌊X ^ (1 / 3 : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcube : (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have hh := pow_lt_pow_left₀ hc (Real.rpow_nonneg hX _) (by norm_num : (3 : ℕ) ≠ 0)
  rw [hcube] at hh
  apply order_three
  exact_mod_cast hn.trans_lt hh

end Goldbach1745928.HeathBrown
