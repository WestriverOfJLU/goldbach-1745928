import Goldbach1745928.HeathBrown

open Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta Classical

namespace Goldbach1745928.HeathBrown

open ArithmeticFunction

/-- Every prime divisor is strictly larger than the threshold. -/
def Rough (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)

theorem rough_one (z : ℝ) : Rough z 1 := by
  intro p hp h
  exact (hp.not_dvd_one h).elim

theorem rough_mul {z : ℝ} {a b : ℕ} : Rough z (a * b) ↔ Rough z a ∧ Rough z b := by
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (hpa.mul_right b),
      fun p hp hpb => h p hp (hpb.mul_left a)⟩
  · rintro ⟨ha, hb⟩ p hp hpd
    rcases hp.dvd_mul.mp hpd with hd | hd
    · exact ha p hp hd
    · exact hb p hp hd

noncomputable def roughPart (z : ℝ) {R : Type*} [Zero R] (f : ArithmeticFunction R) :
    ArithmeticFunction R := by
  classical
  exact ⟨fun n => if Rough z n then f n else 0, by split <;> simp⟩

theorem roughPart_apply (z : ℝ) {R : Type*} [Zero R] (f : ArithmeticFunction R) (n : ℕ) :
    (roughPart z f) n = (if Rough z n then f n else 0) := by
  classical
  rfl

/-- Roughness can be imposed on each slot independently before taking
their Dirichlet convolution, since prime divisors of a product are
exactly the union of the prime divisors of its factors. -/
noncomputable def roughRestrict (z : ℝ) {R : Type*} [Semiring R] :
    ArithmeticFunction R →+* ArithmeticFunction R where
  toFun := roughPart z
  map_one' := by
    classical
    ext n
    by_cases hn : n = 1
    · subst n
      simp [roughPart_apply, rough_one]
    · simp [roughPart_apply, hn]
  map_zero' := by
    classical
    ext n
    simp [roughPart_apply]
  map_add' := by
    classical
    intro f g
    ext n
    by_cases hn : Rough z n <;> simp [roughPart_apply, hn]
  map_mul' := by
    classical
    intro f g
    ext n
    rw [roughPart_apply, mul_apply, mul_apply]
    by_cases hn : Rough z n
    · rw [if_pos hn]
      refine sum_congr rfl fun ab hab => ?_
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have ⟨ha, hb⟩ := rough_mul.mp (hprod.symm ▸ hn)
      simp [roughPart_apply, ha, hb]
    · rw [if_neg hn, eq_comm]
      refine sum_eq_zero fun ab hab => ?_
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
      by_cases ha : Rough z ab.1
      · have hb : ¬ Rough z ab.2 := fun hb => hn (hprod ▸ rough_mul.mpr ⟨ha, hb⟩)
        simp [roughPart_apply, hb]
      · simp [roughPart_apply, ha]

theorem roughRestrict_apply (z : ℝ) {R : Type*} [Semiring R] (f : ArithmeticFunction R) (n : ℕ) :
    (roughRestrict z f) n = (if Rough z n then f n else 0) := by
  classical
  rfl

/-- The order-three identity for the rough number support in V6.
This is already factorized into independently restricted slots. -/
theorem order_three_on_rough_support {Y n : ℕ} (hn : n < (Y + 1) ^ 3) (z : ℝ) :
    let C := roughRestrict z (mobiusCut Y)
    let Z := roughRestrict z (ζ : ArithmeticFunction ℝ)
    let L := roughRestrict z ArithmeticFunction.log
    (roughRestrict z Λ) n = 3 * (C * L) n - 3 * (C ^ 2 * Z * L) n + (C ^ 3 * Z ^ 2 * L) n := by
  classical
  simp only [← map_pow, ← map_mul, roughRestrict_apply]
  by_cases h : Rough z n
  · simpa [h] using order_three hn
  · simp [h]

end Goldbach1745928.HeathBrown
