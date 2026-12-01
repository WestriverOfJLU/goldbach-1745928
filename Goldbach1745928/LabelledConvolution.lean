import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach1745928.LabelledConvolution

/-- Each labelled choice contributes one at its integer group product.
Equal product values retain their multiplicities. -/
noncomputable def coefficients {α : Type*} (box : Finset α) (value : α → ℕ) :
    MonoidAlgebra ℕ ℕ :=
  ∑ x ∈ box, MonoidAlgebra.single (value x) 1

theorem coeff_eq_fiber_card {α : Type*} (box : Finset α) (value : α → ℕ) (q : ℕ) :
    (coefficients box value).coeff q = (box.filter (fun x => value x = q)).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [coefficients, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The two-group identity in the multiplicative monoid algebra. -/
theorem coefficients_product {α β : Type*} (s : Finset α) (t : Finset β)
    (a : α → ℕ) (b : β → ℕ) :
    coefficients (s ×ˢ t) (fun x => a x.1 * b x.2) =
      coefficients s a * coefficients t b := by
  classical
  simp [coefficients, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- V6 (P4) at the level of labelled tuples. This equality includes
temporarily repeated primes, which are distinct choices of labels. -/
theorem threefold_coefficients {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ) :
    coefficients (s ×ˢ (t ×ˢ u)) (fun x => a x.1 * (b x.2.1 * c x.2.2)) =
      coefficients s a * (coefficients t b * coefficients u c) := by
  rw [coefficients_product s (t ×ˢ u) a (fun x => b x.1 * c x.2), coefficients_product]

/-- (P4) as the ordinary double divisor-antidiagonal sum at a positive modulus. -/
theorem threefold_dirichlet {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ) {d : ℕ} (hd : d ≠ 0) :
    ((s ×ˢ (t ×ˢ u)).filter (fun x => a x.1 * (b x.2.1 * c x.2.2) = d)).card =
      ∑ qr ∈ d.divisorsAntidiagonal,
        (s.filter (fun x => a x = qr.1)).card *
          (∑ ij ∈ qr.2.divisorsAntidiagonal,
            (t.filter (fun x => b x = ij.1)).card * (u.filter (fun x => c x = ij.2)).card) := by
  classical
  rw [← coeff_eq_fiber_card, threefold_coefficients,
    MonoidAlgebra.coeff_mul_antidiag _ _ _ d.divisorsAntidiagonal (by simp [hd])]
  refine sum_congr rfl fun qr hqr => ?_
  have hq : qr.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hqr
  rw [MonoidAlgebra.coeff_mul_antidiag _ _ _ qr.2.divisorsAntidiagonal (by simp [hq])]
  simp only [coeff_eq_fiber_card]

theorem coeff_zero_of_not_coprime {α : Type*} {box : Finset α} {value : α → ℕ} {N q : ℕ}
    (h : ∀ x ∈ box, Nat.Coprime (value x) N) (hq : ¬ Nat.Coprime q N) :
    (coefficients box value).coeff q = 0 := by
  rw [coeff_eq_fiber_card, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hb, heq⟩ := Finset.mem_filter.mp hx
  exact hq (heq ▸ h x hb)

/-- A product of prime slots admits at most R! ordered assignments, also
when the prime factorization contains repeated factors. -/
theorem group_coefficient_le_factorial {box : Finset (List ℕ)} {q R : ℕ}
    (hprime : ∀ xs ∈ box, ∀ p ∈ xs, p.Prime)
    (hrank : ∀ xs ∈ box, xs.length ≤ R) :
    (coefficients box List.prod).coeff q ≤ R.factorial := by
  classical
  rw [coeff_eq_fiber_card]
  let fiber := box.filter fun xs => xs.prod = q
  change fiber.card ≤ R.factorial
  have hperm : ∀ xs ∈ fiber, xs.Perm q.primeFactorsList := by
    intro xs hx
    obtain ⟨hb, hq⟩ := Finset.mem_filter.mp hx
    exact Nat.primeFactorsList_unique hq (hprime xs hb)
  by_cases h : fiber.Nonempty
  · obtain ⟨xs, hx⟩ := h
    have hlen : q.primeFactorsList.length ≤ R := by
      rw [← (hperm xs hx).length_eq]
      exact hrank xs (Finset.mem_filter.mp hx).1
    have hs : fiber ⊆ q.primeFactorsList.permutations.toFinset :=
      fun ys hy => List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm ys hy))
    calc
      fiber.card ≤ q.primeFactorsList.permutations.toFinset.card := Finset.card_le_card hs
      _ ≤ q.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = q.primeFactorsList.length.factorial := List.length_permutations _
      _ ≤ R.factorial := Nat.factorial_le hlen
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

end Goldbach1745928.LabelledConvolution
