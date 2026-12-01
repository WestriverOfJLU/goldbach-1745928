import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

open Finset
open scoped ArithmeticFunction

namespace Goldbach1745928.HeathBrown

/-- The normalized von Mangoldt coefficient used in rectangularization. -/
noncomputable def logNormalized (n : ℕ) : ℝ := Λ n / Real.log (n : ℝ)

noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

def ExceptionalPrimePower (n : ℕ) : Prop := IsPrimePow n ∧ ¬ n.Prime

theorem logNormalized_eq_primeIndicator {n : ℕ} (h : ¬ ExceptionalPrimePower n) :
    logNormalized n = primeIndicator n := by
  by_cases hp : n.Prime
  · have hh : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    simp [logNormalized, primeIndicator, hp, ArithmeticFunction.vonMangoldt_apply_prime hp,
      (Real.log_pos hh).ne']
  · have hpp : ¬ IsPrimePow n := fun h' => h ⟨h', hp⟩
    simp [logNormalized, primeIndicator, ArithmeticFunction.vonMangoldt_apply, hp, hpp]

theorem logNormalized_bounds (n : ℕ) : 0 ≤ logNormalized n ∧ logNormalized n ≤ 1 := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog.le,
      (div_le_one₀ hlog).mpr ArithmeticFunction.vonMangoldt_le_log⟩
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl <;> simp [logNormalized]

noncomputable def exceptionalPrimePowers (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X + 1)).filter ExceptionalPrimePower

/-- Exact finite bound underlying the O(sqrt(X) log(X)) count of
nonprime prime powers in the distribution argument. -/
theorem exceptional_prime_powers_card (X : ℕ) :
    (exceptionalPrimePowers X).card ≤ (X.sqrt + 1) * (Nat.log 2 X + 1) := by
  classical
  let index := (range (X.sqrt + 1)) ×ˢ (range (Nat.log 2 X + 1))
  have hsub : exceptionalPrimePowers X ⊆ index.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hX, hpp, hnp⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := Nat.le_of_lt_succ (mem_range.mp hX)
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk₂ : 2 ≤ k := by
      by_contra! hh
      have hk₁ : k = 1 := by omega
      exact hnp (by simpa [hk₁] using hp)
    have hp_le : p ≤ X.sqrt := Nat.le_sqrt'.mpr
      ((pow_le_pow_right₀ hp.one_lt.le hk₂).trans hnX)
    have hk_le : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans hnX)
    exact mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hp_le), mem_range.mpr (Nat.lt_succ_of_le hk_le)⟩, rfl⟩
  calc
    _ ≤ (index.image (fun pk => pk.1 ^ pk.2)).card := card_le_card hsub
    _ ≤ index.card := card_image_le
    _ = _ := by simp [index]

/-- In rank two, replacing both prime indicators can affect only this
many different products. Repetitions of a product are counted once. -/
theorem exceptional_pair_products_card (I J E F : Finset ℕ) :
    ((E ×ˢ J).image (fun ab => ab.1 * ab.2) ∪
      (I ×ˢ F).image (fun ab => ab.1 * ab.2)).card ≤ E.card * J.card + I.card * F.card := by
  calc
    _ ≤ ((E ×ˢ J).image (fun ab => ab.1 * ab.2)).card +
        ((I ×ˢ F).image (fun ab => ab.1 * ab.2)).card := card_union_le _ _
    _ ≤ (E ×ˢ J).card + (I ×ˢ F).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp

end Goldbach1745928.HeathBrown
