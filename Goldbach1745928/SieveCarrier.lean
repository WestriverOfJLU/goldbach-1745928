import Goldbach1745928.Buchstab
import Goldbach1745928.WeightedSum

open Finset

namespace Goldbach1745928

/-- The allowed primes in the range relevant to any remainder m ≤ N. -/
def allowedPrimes (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)

/-- V6's prime inputs before the remainder map. -/
def primeInputs (N : ℕ) : Finset ℕ := (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

def primeRemainders (N : ℕ) : Finset ℕ := (primeInputs N).image (fun p => N - p)

theorem primeRemainders_card (N : ℕ) : (primeRemainders N).card = (primeInputs N).card := by
  unfold primeRemainders
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  change N - p = N - q at heq
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hqN := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  omega

theorem factor_mem_allowedPrimes {N p : ℕ} (hN : Even N) (hp : p ∈ primeInputs N)
    {q : ℕ} (hq : q ∈ (N - p).primeFactorsList) : q ∈ allowedPrimes N := by
  obtain ⟨hpN, hpp, hpd⟩ := Finset.mem_filter.mp hp
  have hp_lt : p < N := Finset.mem_range.mp hpN
  have hq_le : q ≤ N - p := Nat.le_of_mem_primeFactorsList hq
  have hq_prime := Nat.prime_of_mem_primeFactorsList hq
  have hq_div := Nat.dvd_of_mem_primeFactorsList hq
  have hq_not_dvd : ¬ q ∣ N := by
    intro hqd
    have hqp : q ∣ p := (Nat.dvd_sub_iff_right hp_lt.le hqd).mp hq_div
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hpp).mp hqp
    exact hpd (heq ▸ hqd)
  have htwo : 2 ∣ N := by
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by omega⟩
  have hq₂ : 2 < q := by
    by_contra! hbad
    have heq : q = 2 := le_antisymm hbad hq_prime.two_le
    exact hq_not_dvd (heq.symm ▸ htwo)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_prime, hq₂, hq_not_dvd⟩

/-- Exact equivalence between the manuscript's sieve indicator and the
factor-list roughness condition used by the finite Chen weight. -/
theorem survives_iff_factor_rough {N p : ℕ} (hN : Even N) (hp : p ∈ primeInputs N) (z : ℝ) :
    Buchstab.survives (allowedPrimes N) z (N - p) ↔
      ∀ q ∈ (N - p).primeFactorsList, z ≤ (q : ℝ) := by
  constructor
  · intro h q hq
    exact le_of_not_gt (fun hn => h q (factor_mem_allowedPrimes hN hp hq) hn
      (Nat.dvd_of_mem_primeFactorsList hq))
  · intro h q hq hqz hqd
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hm : N - p ≠ 0 := by omega
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hm hqp).mpr hqd
    exact (not_lt_of_ge (h q hmem)) hqz

end Goldbach1745928
