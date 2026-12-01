import Goldbach1745928.Weight
import Goldbach1745928.Counting
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FinCases

open Finset

namespace Goldbach1745928

/-- Classes A, B, C, D*, E* of V6 §6, numbered from zero. This is used only
for factors at or above the roughness cutoff. -/
noncomputable def factorClass (N q : ℕ) : Fin 5 :=
  if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
  else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
  else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
  else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
  else 4

noncomputable def factorClasses (N m : ℕ) : List (Fin 5) :=
  m.primeFactorsList.map (factorClass N)

private theorem first_four_counts_le (classes : List (Fin 5)) :
    classes.count 0 + classes.count 1 + classes.count 2 + classes.count 3 ≤ classes.length := by
  induction classes with
  | nil => decide
  | cons x xs ih =>
    fin_cases x <;> simp at * <;> omega

def weightApplies (N p : ℕ) : Prop :=
  let m := N - p
  p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
    ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)

noncomputable def weightAt (N p : ℕ) : ℤ := by
  classical
  let classes := factorClasses N (N - p)
  exact if weightApplies N p then
    chenWeight (classes.count 0) (classes.count 1) (classes.count 2) (classes.count 3)
  else 0

noncomputable def correctionAt (N p : ℕ) : ℤ := correction (omegaCount (N - p)) (weightAt N p)

noncomputable def weightedSum (N : ℕ) : ℤ := ∑ p ∈ range N, weightAt N p

noncomputable def correctionSum (N : ℕ) : ℤ := ∑ p ∈ range N, correctionAt N p

private theorem rough_product_ge {x : ℝ} (hx : 0 < x) (factors : List ℕ)
    (h : ∀ p ∈ factors, x ^ (9 / 100 : ℝ) ≤ (p : ℝ)) :
    x ^ ((9 / 100 : ℝ) * factors.length) ≤ (factors.prod : ℝ) := by
  induction factors with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hx,
      List.prod_cons, Nat.cast_mul, mul_comm (x ^ ((9 / 100 : ℝ) * ps.length))]
    exact mul_le_mul hp hps (Real.rpow_nonneg hx.le _) (Nat.cast_nonneg _)

/-- The fixed rank cutoff in §§5–6, proved from the roughness threshold. -/
theorem rough_rank_le_eleven {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) (hmN : m ≤ N)
    (hrough : ∀ p ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (p : ℝ)) :
    omegaCount m ≤ 11 := by
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hprod := rough_product_ge (by linarith : (0 : ℝ) < N) m.primeFactorsList hrough
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hprod
  have hN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hpow : (N : ℝ) ^ ((9 / 100 : ℝ) * omegaCount m) ≤ (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact hprod.trans hN'
  have hdegrees := (Real.rpow_le_rpow_left_iff hN₁).mp hpow
  by_contra! hbad
  have hbad' : (12 : ℝ) ≤ omegaCount m := by exact_mod_cast (show 12 ≤ omegaCount m by omega)
  linarith only [hdegrees, hbad']

private theorem weightAt_le (N p : ℕ) :
    weightAt N p - correctionAt N p ≤ if p.Prime ∧ chenRemainder (N - p) then 7 else 0 := by
  classical
  by_cases hp : weightApplies N p
  · have hprime : p.Prime := hp.1
    have hm : 2 ≤ N - p := hp.2.2.1
    have hc := first_four_counts_le (factorClasses N (N - p))
    simp only [factorClasses, List.length_map] at hc
    simpa [correctionAt, weightAt, hp, chenRemainder, hprime, hm, factorClasses] using
      chenWeight_sub_correction_le _ _ _ _ (omegaCount (N - p)) hc
  · simp [correctionAt, weightAt, hp, correction]
    split <;> decide

/-- The exact finite upper comparison behind (W), for weights on actual
squarefree rough remainders. The analytic conversion to marked sieve sums is
a separate argument. -/
theorem weightedSum_sub_correctionSum_le (N : ℕ) :
    weightedSum N - correctionSum N ≤ 7 * ((chenPrimes N).card : ℤ) := by
  classical
  unfold weightedSum correctionSum
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ range N, if p.Prime ∧ chenRemainder (N - p) then (7 : ℤ) else 0 :=
          Finset.sum_le_sum fun p _ => weightAt_le N p
    _ = 7 * ((chenPrimes N).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [chenPrimes, mul_comm]

end Goldbach1745928
