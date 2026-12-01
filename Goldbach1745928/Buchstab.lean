import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset

namespace Goldbach1745928.Buchstab

/-- Surviving the strict prime cutoff in V6. The caller supplies the
allowed prime set, which may depend on the even integer. -/
def survives (primes : Finset ℕ) (z : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ primes, (p : ℝ) < z → ¬ p ∣ n

theorem survives_of_le {primes : Finset ℕ} {z w : ℝ} {n : ℕ}
    (hwz : w ≤ z) (h : survives primes z n) : survives primes w n :=
  fun p hp hpw => h p hp (hpw.trans_le hwz)

noncomputable def sifted (primes : Finset ℕ) (z : ℝ) (n : ℕ) : ℕ := by
  classical
  exact if survives primes z n then 1 else 0

noncomputable def interval (primes : Finset ℕ) (w z : ℝ) : Finset ℕ :=
  primes.filter (fun p => w ≤ (p : ℝ) ∧ (p : ℝ) < z)

noncomputable def child (primes : Finset ℕ) (q n : ℕ) : ℕ :=
  if q ∣ n then sifted primes q n else 0

/-- Exact Buchstab partition for one value. The child is indexed by the
least allowed divisor below z, and equality at w is included in the child. -/
theorem pointwise {primes : Finset ℕ} {w z : ℝ} (hwz : w ≤ z) (n : ℕ) :
    sifted primes w n = sifted primes z n + ∑ q ∈ interval primes w z, child primes q n := by
  classical
  by_cases hz : survives primes z n
  · have hw := survives_of_le hwz hz
    have hsum : ∑ q ∈ interval primes w z, child primes q n = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      simp [child, hz q hq'.1 hq'.2.2]
    simp [sifted, hz, hw, hsum]
  · by_cases hw : survives primes w n
    · let divisors := primes.filter (fun (p : ℕ) => (p : ℝ) < z ∧ p ∣ n)
      have hd : divisors.Nonempty := by
        by_contra hh
        apply hz
        intro p hp hpz hpn
        exact hh ⟨p, Finset.mem_filter.mpr ⟨hp, hpz, hpn⟩⟩
      let p := divisors.min' hd
      obtain ⟨hp, hpz, hpn⟩ := Finset.mem_filter.mp (Finset.min'_mem divisors hd)
      have hpn' : p ∣ n := hpn
      have hpw : w ≤ (p : ℝ) := le_of_not_gt fun h => hw p hp h hpn
      have hmin : ∀ q ∈ primes, (q : ℝ) < z → q ∣ n → p ≤ q :=
        fun q hq hqz hqn => Finset.min'_le divisors q (Finset.mem_filter.mpr ⟨hq, hqz, hqn⟩)
      have hps : survives primes p n := by
        intro q hq hqp hqn
        have hqp' : q < p := by exact_mod_cast hqp
        exact (not_le_of_gt hqp') (hmin q hq (hqp.trans hpz) hqn)
      have hmem : p ∈ interval primes w z := Finset.mem_filter.mpr ⟨hp, hpw, hpz⟩
      rw [Finset.sum_eq_single p]
      · simp [sifted, child, hw, hz, hps, hpn']
      · intro q hq hne
        have hq' := Finset.mem_filter.mp hq
        by_cases hqn : q ∣ n
        · have hpq : p < q := lt_of_le_of_ne (hmin q hq'.1 hq'.2.2 hqn) hne.symm
          have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
          have hn : ¬ survives primes q n := fun h => h p hp hpq' hpn
          simp [child, sifted, hqn, hn]
        · simp [child, hqn]
      · exact fun h => (h hmem).elim
    · have hsum : ∑ q ∈ interval primes w z, child primes q n = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hn : ¬ survives primes q n := fun h => hw (survives_of_le hq'.2.1 h)
        simp [child, sifted, hn]
      simp [sifted, hw, hz, hsum]

noncomputable def count {α : Type*} (source : Finset α) (value : α → ℕ)
    (primes : Finset ℕ) (z : ℝ) : ℕ :=
  ∑ x ∈ source, sifted primes z (value x)

noncomputable def markedCount {α : Type*} (source : Finset α) (value : α → ℕ)
    (primes : Finset ℕ) (q : ℕ) : ℕ :=
  ∑ x ∈ source, child primes q (value x)

/-- Exact Buchstab expansion for a finite source of labelled values.
Previously imposed marks can be fixed by filtering the source first. -/
theorem count_split {α : Type*} (source : Finset α) (value : α → ℕ)
    {primes : Finset ℕ} {w z : ℝ} (hwz : w ≤ z) :
    count source value primes w =
      count source value primes z + ∑ q ∈ interval primes w z, markedCount source value primes q := by
  unfold count markedCount
  rw [Finset.sum_comm (s := interval primes w z), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => pointwise hwz (value x)

def mark {α : Type*} (source : Finset α) (value : α → ℕ) (p : ℕ) : Finset α :=
  source.filter (fun x => p ∣ value x)

theorem markedCount_eq_count {α : Type*} (source : Finset α) (value : α → ℕ)
    (primes : Finset ℕ) (p : ℕ) :
    markedCount source value primes p = count (mark source value p) value primes p := by
  simp only [markedCount, count, child, mark, Finset.sum_filter]

noncomputable def signedCount {α : Type*} (source : Finset α) (value : α → ℕ)
    (primes : Finset ℕ) (z : ℝ) : ℤ := count source value primes z

theorem signed_split {α : Type*} (source : Finset α) (value : α → ℕ)
    {primes : Finset ℕ} {w z : ℝ} (hwz : w ≤ z) :
    signedCount source value primes w =
      signedCount source value primes z +
        ∑ q ∈ interval primes w z, signedCount (mark source value q) value primes q := by
  have h := count_split source value (primes := primes) hwz
  simp only [markedCount_eq_count] at h
  unfold signedCount
  exact_mod_cast h

/-- The exact first three levels of the alternating expansion in §4.
The same one-step identity expands any third child at its own cutoff. -/
theorem three_mark_expansion {α : Type*} (source : Finset α) (value : α → ℕ)
    {primes : Finset ℕ} {h z : ℝ} (hhz : h ≤ z) :
    signedCount source value primes z = signedCount source value primes h -
      (∑ p ∈ interval primes h z, signedCount (mark source value p) value primes h) +
      (∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p,
        signedCount (mark (mark source value p) value q) value primes h) -
      ∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p, ∑ r ∈ interval primes h q,
        signedCount (mark (mark (mark source value p) value q) value r) value primes r := by
  have h₁ := signed_split source value (primes := primes) hhz
  have h₂ :
      (∑ p ∈ interval primes h z, signedCount (mark source value p) value primes h) =
        (∑ p ∈ interval primes h z, signedCount (mark source value p) value primes p) +
        ∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p,
          signedCount (mark (mark source value p) value q) value primes q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact signed_split (mark source value p) value (Finset.mem_filter.mp hp).2.1
  have h₃ :
      (∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p,
        signedCount (mark (mark source value p) value q) value primes h) =
      (∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p,
        signedCount (mark (mark source value p) value q) value primes q) +
      ∑ p ∈ interval primes h z, ∑ q ∈ interval primes h p, ∑ r ∈ interval primes h q,
        signedCount (mark (mark (mark source value p) value q) value r) value primes r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact signed_split (mark (mark source value p) value q) value (Finset.mem_filter.mp hq).2.1
  linarith only [h₁, h₂, h₃]

end Goldbach1745928.Buchstab
