import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaConvolution
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeGCDOriginal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Classical

namespace Goldbach1745928.ExceptionalValues

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable def progressionRow (Q : Finset ℕ) (c : ℕ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, if Int.ModEq q n a then c q else 0

noncomputable def coprimeRow (Q : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, if Nat.Coprime n q then c q / (q.totient : ℝ) else 0

theorem progressionRow_abs_le {s n : ℕ} {a : ℤ} (hne : (n : ℤ) ≠ a)
    (Q : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau s q : ℝ)) :
    |progressionRow Q c a n| ≤ (fouvryTau (s + 1) ((n : ℤ) - a).natAbs : ℝ) := by
  have he : (1 : ℤ) * n - a ≠ 0 := by simpa only [one_mul] using sub_ne_zero.mpr hne
  calc
    _ ≤ ∑ q ∈ Q, |if Int.ModEq q n a then c q else 0| :=
      Finset.abs_sum_le_sum_abs ..
    _ = ∑ q ∈ Q, if Int.ModEq q n a then |c q| else 0 := by
      exact sum_congr rfl fun q _ => by split_ifs <;> simp
    _ ≤ _ := by
      simpa only [Nat.cast_one, one_mul] using sum_modEq_abs_le_fouvryTau s Q c hc 1 n a he

theorem coprimeRow_abs_le {s n : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau s q : ℝ)) :
    |coprimeRow Q c n| ≤ (1 + Real.log x) ^ (2 * s) := by
  calc
    _ ≤ ∑ q ∈ Q, |if Nat.Coprime n q then c q / (q.totient : ℝ) else 0| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ q ∈ Q, (fouvryTau s q : ℝ) / (q.totient : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      split_ifs
      · rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (q.totient : ℝ) by positivity)]
        exact div_le_div_of_nonneg_right (hc q hq) (Nat.cast_nonneg _)
      · simpa only [abs_zero] using
          div_nonneg (Nat.cast_nonneg (fouvryTau s q)) (Nat.cast_nonneg q.totient)
    _ ≤ _ :=
      (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)).trans
        (sum_fouvryTau_div_totient_le_real s hx)

private theorem cauchy_card {S : Finset ℕ} (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, (f n) ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

/-- A squared finite exceptional-set bound for the congruence part of
V6's signed error. The size of E is retained rather than paid by a
worst-case bound on all integers. -/
theorem progression_exceptional_sq_le {r s : ℕ} {a : ℤ} {x D : ℝ}
    (hx : 1 ≤ x) (ha : |(a : ℝ)| ≤ x) (hD : 0 ≤ D)
    (E Q : Finset ℕ) (hE : E ⊆ Ioc 0 ⌊x⌋₊)
    (hne : ∀ n ∈ E, (n : ℤ) ≠ a)
    (f c : ℕ → ℝ) (hf : ∀ n ∈ E, |f n| ≤ D * (fouvryTau r n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau s q : ℝ)) :
    |∑ n ∈ E, f n * progressionRow Q c a n| ^ 2 ≤
      D ^ 2 * (E.card : ℝ) * (5 * x * (1 + Real.log (2 * x)) ^ ((r ^ 2) ^ 2 + ((s + 1) ^ 2) ^ 2)) := by
  let w (n : ℕ) : ℝ := (fouvryTau r n : ℝ) * fouvryTau (s + 1) ((n : ℤ) - a).natAbs
  have habs : |∑ n ∈ E, f n * progressionRow Q c a n| ≤ D * ∑ n ∈ E, w n := by
    calc
      _ ≤ ∑ n ∈ E, |f n * progressionRow Q c a n| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ n ∈ E, D * w n := by
        refine sum_le_sum fun n hn => ?_
        rw [abs_mul]
        calc
          _ ≤ (D * (fouvryTau r n : ℝ)) *
              (fouvryTau (s + 1) ((n : ℤ) - a).natAbs : ℝ) :=
            mul_le_mul (hf n hn) (progressionRow_abs_le (hne n hn) Q c hc)
              (abs_nonneg _) (mul_nonneg hD (Nat.cast_nonneg _))
          _ = _ := by dsimp [w]; ring
      _ = _ := (mul_sum ..).symm
  have hsquares : (∑ n ∈ E, w n ^ 2) ≤
      5 * x * (1 + Real.log (2 * x)) ^ ((r ^ 2) ^ 2 + ((s + 1) ^ 2) ^ 2) := by
    calc
      _ ≤ ∑ n ∈ E, (fouvryTau (r ^ 2) n : ℝ) *
          fouvryTau ((s + 1) ^ 2) ((n : ℤ) - a).natAbs := by
        refine sum_le_sum fun n _ => ?_
        dsimp [w]
        rw [mul_pow]
        exact mul_le_mul (by exact_mod_cast fouvryTau_sq_le r n)
          (by exact_mod_cast fouvryTau_sq_le (s + 1) ((n : ℤ) - a).natAbs)
          (sq_nonneg _) (Nat.cast_nonneg _)
      _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (r ^ 2) n : ℝ) *
          fouvryTau ((s + 1) ^ 2) ((n : ℤ) - a).natAbs :=
        sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => by positivity)
      _ ≤ _ := highOmega_shifted_tau_sum_le (r ^ 2) ((s + 1) ^ 2) hx a ha
  calc
    _ ≤ (D * ∑ n ∈ E, w n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs _
    _ = D ^ 2 * (∑ n ∈ E, w n) ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * ((E.card : ℝ) * ∑ n ∈ E, w n ^ 2) :=
      mul_le_mul_of_nonneg_left (cauchy_card w) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _)) (sq_nonneg _)

/-- The mean contribution also gains the square root of the size of
the exceptional set, using the unshifted divisor moment. -/
theorem coprime_exceptional_sq_le {r s : ℕ} {x D : ℝ}
    (hx : 1 ≤ x) (hD : 0 ≤ D)
    (E Q : Finset ℕ) (hE : E ⊆ Ioc 0 ⌊x⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (f c : ℕ → ℝ) (hf : ∀ n ∈ E, |f n| ≤ D * (fouvryTau r n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau s q : ℝ)) :
    |∑ n ∈ E, f n * coprimeRow Q c n| ^ 2 ≤
      D ^ 2 * (E.card : ℝ) * (x * (1 + Real.log x) ^ (r ^ 2 + 4 * s)) := by
  let H := 1 + Real.log x
  let w (n : ℕ) : ℝ := fouvryTau r n
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hx]
  have habs : |∑ n ∈ E, f n * coprimeRow Q c n| ≤
      (D * H ^ (2 * s)) * ∑ n ∈ E, w n := by
    calc
      _ ≤ ∑ n ∈ E, |f n * coprimeRow Q c n| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ n ∈ E, (D * H ^ (2 * s)) * w n := by
        refine sum_le_sum fun n hn => ?_
        rw [abs_mul]
        calc
          _ ≤ (D * w n) * H ^ (2 * s) :=
            mul_le_mul (hf n hn) (coprimeRow_abs_le hx Q hQ c hc)
              (abs_nonneg _) (mul_nonneg hD (Nat.cast_nonneg _))
          _ = _ := by ring
      _ = _ := (mul_sum ..).symm
  have hsquares : (∑ n ∈ E, w n ^ 2) ≤ x * H ^ (r ^ 2) := by
    calc
      _ ≤ ∑ n ∈ E, (fouvryTau (r ^ 2) n : ℝ) :=
        sum_le_sum fun n _ => by dsimp [w]; exact_mod_cast fouvryTau_sq_le r n
      _ ≤ _ := highOmega_sum_tau_le (r ^ 2) hx E hE
  calc
    _ ≤ ((D * H ^ (2 * s)) * ∑ n ∈ E, w n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs _
    _ = (D * H ^ (2 * s)) ^ 2 * (∑ n ∈ E, w n) ^ 2 := mul_pow _ _ _
    _ ≤ (D * H ^ (2 * s)) ^ 2 * ((E.card : ℝ) * ∑ n ∈ E, w n ^ 2) :=
      mul_le_mul_of_nonneg_left (cauchy_card w) (sq_nonneg _)
    _ ≤ (D * H ^ (2 * s)) ^ 2 * ((E.card : ℝ) * (x * H ^ (r ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by
      change (D * H ^ (2 * s)) ^ 2 * ((E.card : ℝ) * (x * H ^ (r ^ 2))) =
        D ^ 2 * (E.card : ℝ) * (x * H ^ (r ^ 2 + 4 * s))
      rw [mul_pow, ← pow_mul, pow_add, show (2 * s) * 2 = 4 * s by omega]
      ring

def exceptionalExponent (r s : ℕ) : ℕ := (r ^ 2) ^ 2 + ((s + 1) ^ 2) ^ 2 + (r ^ 2 + 4 * s)

/-- Full signed exceptional-set estimate away from the equality value.
It bounds the actual progression and exact coprime mean together. -/
theorem exceptional_signed_sq_le {r s : ℕ} {a : ℤ} {x D : ℝ}
    (hx : 1 ≤ x) (ha : |(a : ℝ)| ≤ x) (hD : 0 ≤ D)
    (E Q : Finset ℕ) (hE : E ⊆ Ioc 0 ⌊x⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (hne : ∀ n ∈ E, (n : ℤ) ≠ a)
    (f c : ℕ → ℝ) (hf : ∀ n ∈ E, |f n| ≤ D * (fouvryTau r n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau s q : ℝ)) :
    |∑ n ∈ E, f n * (progressionRow Q c a n - coprimeRow Q c n)| ^ 2 ≤
      D ^ 2 * (E.card : ℝ) * (12 * x * (1 + Real.log (2 * x)) ^ exceptionalExponent r s) := by
  let H := 1 + Real.log (2 * x)
  let S := ∑ n ∈ E, f n * progressionRow Q c a n
  let T := ∑ n ∈ E, f n * coprimeRow Q c n
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg (by linarith : 1 ≤ 2 * x)]
  have hlog : 1 + Real.log x ≤ H := by
    dsimp [H]
    linarith [Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 2 * x)]
  have hpowS : H ^ ((r ^ 2) ^ 2 + ((s + 1) ^ 2) ^ 2) ≤ H ^ exceptionalExponent r s := by
    exact pow_le_pow_right₀ hH (by unfold exceptionalExponent; omega)
  have hpowT : (1 + Real.log x) ^ (r ^ 2 + 4 * s) ≤ H ^ exceptionalExponent r s := by
    have hlog₀ : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    exact (pow_le_pow_left₀ hlog₀ hlog _).trans (pow_le_pow_right₀ hH
      (by unfold exceptionalExponent; omega))
  have hS : |S| ^ 2 ≤ D ^ 2 * (E.card : ℝ) * (5 * x * H ^ exceptionalExponent r s) :=
    (progression_exceptional_sq_le hx ha hD E Q hE hne f c hf hc).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowS (by positivity)) (by positivity))
  have hT : |T| ^ 2 ≤ D ^ 2 * (E.card : ℝ) * (x * H ^ exceptionalExponent r s) :=
    (coprime_exceptional_sq_le hx hD E Q hE hQ f c hf hc).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowT (by positivity)) (by positivity))
  simp only [mul_sub, sum_sub_distrib]
  change |S - T| ^ 2 ≤ D ^ 2 * (E.card : ℝ) * (12 * x * H ^ exceptionalExponent r s)
  calc
    _ ≤ (|S| + |T|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 2
    _ ≤ 2 * (|S| ^ 2 + |T| ^ 2) := by nlinarith only [sq_nonneg (|S| - |T|)]
    _ ≤ _ := by nlinarith only [hS, hT]

end Goldbach1745928.ExceptionalValues
