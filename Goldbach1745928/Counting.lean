import Goldbach1745928.Certificate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Prod

open Finset

namespace Goldbach1745928

/-- The factor count includes multiplicities, so a prime square has rank two. -/
def omegaCount (m : ℕ) : ℕ := m.primeFactorsList.length

def chenRemainder (m : ℕ) : Prop := 2 ≤ m ∧ omegaCount m ≤ 2

instance (m : ℕ) : Decidable (chenRemainder m) := by
  unfold chenRemainder
  infer_instance

def restrictedRemainder (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ m = r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b

def excludedRemainder (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ m = r * q ∧ (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q

private theorem factors_of_ordered_pair {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hle : r ≤ q) :
    (r * q).primeFactorsList = [r, q] := by
  have h := Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq] at h
  exact List.Perm.eq_of_sortedLE (Nat.primeFactorsList_sorted _) (by
    simpa [List.sortedLE_iff_pairwise] using hle) h

private theorem ordered_pair_unique {r q s t : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hrq : r ≤ q) (hst : s ≤ t) (h : r * q = s * t) : r = s ∧ q = t := by
  have hp : (r * q).primeFactorsList = (s * t).primeFactorsList := congrArg _ h
  simpa [factors_of_ordered_pair hr hq hrq, factors_of_ordered_pair hs ht hst] using hp

private theorem factor_le_of_rpow {b : ℝ} (hb : b ≤ 1) {r q : ℕ} (hq : q.Prime)
    (h : (r : ℝ) ≤ (q : ℝ) ^ b) : r ≤ q := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  exact_mod_cast h.trans (Real.rpow_le_self_of_one_le hq₁ hb)

theorem restricted_is_chen {b : ℝ} (hb : b ≤ 1) {m : ℕ} (h : restrictedRemainder b m) :
    chenRemainder m := by
  obtain ⟨r, q, hr, hq, rfl, hs⟩ := h
  rcases hr with rfl | hr
  · simpa [chenRemainder, omegaCount, Nat.primeFactorsList_prime hq] using hq.two_le
  · refine ⟨?_, ?_⟩
    · exact hq.two_le.trans (Nat.le_mul_of_pos_left _ hr.pos)
    · simp [omegaCount, factors_of_ordered_pair hr hq (factor_le_of_rpow hb hq hs)]

theorem excluded_is_chen {b : ℝ} {m : ℕ} (h : excludedRemainder b m) : chenRemainder m := by
  obtain ⟨r, q, hr, hq, rfl, _, hle⟩ := h
  exact ⟨hq.two_le.trans (Nat.le_mul_of_pos_left _ hr.pos),
    by simp [omegaCount, factors_of_ordered_pair hr hq hle]⟩

theorem excluded_not_restricted {b : ℝ} (hb : b ≤ 1) {m : ℕ}
    (h : excludedRemainder b m) : ¬ restrictedRemainder b m := by
  obtain ⟨r, q, hr, hq, hm, hbad, hrq⟩ := h
  rintro ⟨s, t, hs, ht, he, hgood⟩
  have hp : m.primeFactorsList = [r, q] := by rw [hm, factors_of_ordered_pair hr hq hrq]
  rcases hs with rfl | hs
  · simp only [one_mul] at he
    rw [he, Nat.primeFactorsList_prime ht] at hp
    simp at hp
  · obtain ⟨rfl, rfl⟩ := ordered_pair_unique hr hq hs ht hrq
      (factor_le_of_rpow hb ht hgood) (hm.symm.trans he)
    exact (not_lt_of_ge hgood) hbad

theorem chen_iff_restricted_or_excluded {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) {m : ℕ} :
    chenRemainder m ↔ restrictedRemainder b m ∨ excludedRemainder b m := by
  constructor
  · rintro ⟨hm, hlen⟩
    have hn : m ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hn
    have hsorted := Nat.primeFactorsList_sorted m
    unfold omegaCount at hlen
    cases hf : m.primeFactorsList with
    | nil => simp [hf] at hprod; omega
    | cons r rs =>
      have hr := Nat.prime_of_mem_primeFactorsList (n := m) (p := r) (by simp [hf])
      cases hs : rs with
      | nil =>
        have hq₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_lt.le
        exact Or.inl ⟨1, r, Or.inl rfl, hr, by simpa [hf, hs, eq_comm] using hprod,
          by simpa using Real.one_le_rpow hq₁ hb₀⟩
      | cons q qs =>
        have hnil : qs = [] := by simpa [hf, hs] using hlen
        have hfac : m.primeFactorsList = [r, q] := by simp [hf, hs, hnil]
        have hq := Nat.prime_of_mem_primeFactorsList (n := m) (p := q) (by simp [hfac])
        have hle : r ≤ q := by simpa [hfac, List.sortedLE_iff_pairwise] using hsorted
        have he : m = r * q := by simpa [hfac, eq_comm] using hprod
        by_cases h : (r : ℝ) ≤ (q : ℝ) ^ b
        · exact Or.inl ⟨r, q, Or.inr hr, hq, he, h⟩
        · exact Or.inr ⟨r, q, hr, hq, he, lt_of_not_ge h, hle⟩
  · rintro (h | h)
    · exact restricted_is_chen hb₁ h
    · exact excluded_is_chen h

noncomputable def chenPrimes (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun p => p.Prime ∧ chenRemainder (N - p))

noncomputable def restrictedPrimes (b : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun p => p.Prime ∧ restrictedRemainder b (N - p))

noncomputable def excludedPrimes (b : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun p => p.Prime ∧ excludedRemainder b (N - p))

/-- `B_b(N)` as a count of ordered prime triples, including the case `r = q`. -/
noncomputable def excludedTriples (b : ℝ) (N : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((range N) ×ˢ ((range N) ×ˢ (range N))).filter (fun (p, r, q) =>
    p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧ (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q)

theorem excludedTriples_inj_product (b : ℝ) (N : ℕ) :
    (excludedTriples b N : Set (ℕ × ℕ × ℕ)).InjOn (fun x => x.2.1 * x.2.2) := by
  rintro ⟨p, r, q⟩ hx ⟨p', r', q'⟩ hy he
  simp only [excludedTriples, mem_coe, mem_filter, mem_product, mem_range] at hx hy
  obtain ⟨_, _, hr, hq, hN, _, hrq⟩ := hx
  obtain ⟨_, _, hr', hq', hN', _, hrq'⟩ := hy
  obtain ⟨rfl, rfl⟩ := ordered_pair_unique hr hq hr' hq' hrq hrq' he
  have hp : p = p' := by omega
  subst p'
  rfl

theorem excludedTriples_card (b : ℝ) (N : ℕ) :
    (excludedTriples b N).card = (excludedPrimes b N).card := by
  classical
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · rintro ⟨p, r, q⟩ hx
    simp only [excludedTriples, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨hpN, _, _⟩, hp, hr, hq, hN, hbad, hrq⟩ := hx
    exact mem_filter.mpr ⟨mem_range.mpr hpN, hp, r, q, hr, hq, by omega, hbad, hrq⟩
  · rintro ⟨p, r, q⟩ hx ⟨p', s, t⟩ hy (hp : p = p')
    subst p'
    simp only [excludedTriples, mem_filter, mem_product, mem_range] at hx hy
    obtain ⟨_, _, hr, hq, hN, _, hrq⟩ := hx
    obtain ⟨_, _, hs, ht, hN', _, hst⟩ := hy
    obtain ⟨rfl, rfl⟩ := ordered_pair_unique hr hq hs ht hrq hst (by omega)
    rfl
  · intro p hp
    obtain ⟨hpN, hp, r, q, hr, hq, hm, hbad, hrq⟩ := Finset.mem_filter.mp hp
    have hpN' := Finset.mem_range.mp hpN
    have hqN : q < N := by
      have := Nat.le_mul_of_pos_left q hr.pos
      have := hp.two_le
      omega
    refine ⟨(p, r, q), ?_, rfl⟩
    simp only [excludedTriples, mem_filter, mem_product, mem_range]
    exact ⟨⟨hpN', lt_of_le_of_lt hrq hqN, hqN⟩, hp, hr, hq, by omega, hbad, hrq⟩

/-- Exact finite counting identity of the reduction in V6 §2. -/
theorem counting_partition {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (N : ℕ) :
    (chenPrimes N).card = (restrictedPrimes b N).card + (excludedTriples b N).card := by
  classical
  have hu : chenPrimes N = restrictedPrimes b N ∪ excludedPrimes b N := by
    ext p
    simp only [chenPrimes, restrictedPrimes, excludedPrimes, mem_filter, mem_union]
    rw [chen_iff_restricted_or_excluded hb₀ hb₁]
    tauto
  have hd : Disjoint (restrictedPrimes b N) (excludedPrimes b N) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact excluded_not_restricted hb₁ (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.2
  rw [hu, card_union_of_disjoint hd, excludedTriples_card]

theorem exponent_as_nat_powers (r q : ℕ) :
    (r : ℝ) ≤ (q : ℝ) ^ boundExponent ↔ r ^ 50000 ≤ q ^ 37301 := by
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_le_rpow_iff hr (Real.rpow_nonneg hq _) (by norm_num : (0 : ℝ) < 50000),
    ← Real.rpow_mul hq]
  have hmul : boundExponent * 50000 = (37301 : ℝ) := by norm_num [boundExponent]
  rw [hmul, show (50000 : ℝ) = ((50000 : ℕ) : ℝ) by norm_num,
    show (37301 : ℝ) = ((37301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast (Iff.rfl : (r ^ 50000 ≤ q ^ 37301) ↔ (r ^ 50000 ≤ q ^ 37301))

end Goldbach1745928
