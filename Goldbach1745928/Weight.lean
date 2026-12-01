import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace Goldbach1745928

/-- V6 §5. The arguments count the factors in the first four disjoint classes
`[α, β)`, `[β, d₀)`, `[d₀, σ)`, and `[σ, τ)`. The fifth class only affects rank. -/
def chenWeight (a b c d : ℕ) : ℤ :=
  let r : ℤ := a
  let d₀ : ℤ := r + b
  let s : ℤ := d₀ + c
  let t : ℤ := s + d
  6 + (if a = 0 then 1 else 0) - 2 * t - d₀ - s +
    r * (d₀ + s - r - 1) + (b.choose 2 : ℤ)

private theorem twice_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => decide
  | succ n =>
    have h : 2 * (n + 1).choose 2 = (n + 1) * n := by
      rw [mul_comm 2, Nat.choose_two_right,
        Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (n + 1))]
      simp
    rw [show ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
    exact_mod_cast h

/-- The algebraic expansion of `(W)` per squarefree rough remainder. The term
`-2*(c+d)` aggregates the three consecutive single-mark intervals in §5. -/
theorem chenWeight_marked (a b c d : ℕ) :
    chenWeight a b c d =
      6 + (if a = 0 then 1 else 0) - 4 * ((a : ℤ) + b) - 2 * ((c : ℤ) + d) - c +
        2 * (a.choose 2 : ℤ) + 2 * (a : ℤ) * b + (a : ℤ) * c + (b.choose 2 : ℤ) := by
  rw [twice_choose_two]
  unfold chenWeight
  ring

def correction (rank : ℕ) (w : ℤ) : ℤ :=
  if 3 ≤ rank then max w 0 else 0

/-- V6 Lemma `lem:weight`. The rank counts prime factors with multiplicity. -/
theorem chenWeight_sub_correction_le (a b c d rank : ℕ) (h : a + b + c + d ≤ rank) :
    chenWeight a b c d - correction rank (chenWeight a b c d) ≤
      if rank ≤ 2 then 7 else 0 := by
  by_cases hr : rank ≤ 2
  · have h₃ : ¬ 3 ≤ rank := by omega
    simp only [correction, if_neg h₃, if_pos hr, sub_zero]
    have ha : a ≤ 2 := by omega
    have hb : b ≤ 2 := by omega
    have hc : c ≤ 2 := by omega
    have hd : d ≤ 2 := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
      (try omega) <;> decide
  · have h₃ : 3 ≤ rank := by omega
    simp only [correction, if_pos h₃, if_neg hr, sub_nonpos]
    exact le_max_left _ _

end Goldbach1745928
