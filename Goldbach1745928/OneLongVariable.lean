import Goldbach1745928.RectangleSummation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Totient

open Finset
open scoped Classical

namespace Goldbach1745928.OneLongVariable

private noncomputable def hit {q : ℕ} (u : ZMod q) (n : ℕ) : ℝ :=
  if (n : ZMod q) = u then 1 else 0

/-- Discrepancy for one completed interval, with the reduced residue mean. -/
noncomputable def pointError {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (n : ℕ) : ℝ :=
  hit (a : ZMod q) n - (∑ u : (ZMod q)ˣ, hit (u : ZMod q) n) / Fintype.card (ZMod q)ˣ

theorem pointError_eq_coprimeMean {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (n : ℕ) :
    pointError a n = (if (n : ZMod q) = (a : ZMod q) then 1 else 0) -
      (if n.Coprime q then 1 else 0) / (q.totient : ℝ) := by
  have he : (∑ u : (ZMod q)ˣ, hit (u : ZMod q) n) = if n.Coprime q then 1 else 0 := by
    by_cases h : n.Coprime q
    · have hu := (ZMod.isUnit_iff_coprime n q).mpr h
      rw [sum_eq_single hu.unit]
      · simp only [hit, if_pos h, if_pos hu.unit_spec.symm]
      · intro u _ hne
        have hr : (n : ZMod q) ≠ (u : ZMod q) := fun hnu =>
          hne (Units.ext (hnu.symm.trans hu.unit_spec.symm))
        simp only [hit, if_neg hr]
      · simp
    · rw [if_neg h]
      apply sum_eq_zero
      intro u _
      have hn : (n : ZMod q) ≠ (u : ZMod q) := fun he =>
        h ((ZMod.isUnit_iff_coprime n q).mp (he ▸ u.isUnit))
      simp only [hit, if_neg hn]
  simp only [pointError, he, ZMod.card_units_eq_totient]
  rfl

private noncomputable def hits {q : ℕ} (A L : ℕ) (u : ZMod q) : ℝ :=
  ∑ i ∈ range L, hit u (A + i)

private theorem hits_eq_one {q : ℕ} [NeZero q] {A L : ℕ} {u : ZMod q}
    (hL : L ≤ q) {i : ℕ} (hi : i < L) (he : ((A + i : ℕ) : ZMod q) = u) :
    hits A L u = 1 := by
  unfold hits
  rw [sum_eq_single i]
  · simp only [hit, if_pos he]
  · intro j hj hji
    have hneq : ((A + j : ℕ) : ZMod q) ≠ u := by
      intro h
      have hh : (j : ZMod q) = (i : ZMod q) := by
        simp only [Nat.cast_add] at h he
        exact add_left_cancel (h.trans he.symm)
      apply hji
      have hv := congrArg ZMod.val hh
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hL),
        Nat.mod_eq_of_lt (hi.trans_le hL)] using hv
    simp only [hit, if_neg hneq]
  · exact fun h => (h (mem_range.mpr hi)).elim

private theorem hits_short {q : ℕ} [NeZero q] (A L : ℕ) (hL : L ≤ q) (u : ZMod q) :
    0 ≤ hits A L u ∧ hits A L u ≤ 1 := by
  by_cases h : ∃ i < L, ((A + i : ℕ) : ZMod q) = u
  · obtain ⟨i, hi, he⟩ := h
    simp [hits_eq_one hL hi he]
  · have hz : hits A L u = 0 := by
      apply sum_eq_zero
      intro i hi
      have hne : ((A + i : ℕ) : ZMod q) ≠ u := fun he => h ⟨i, mem_range.mp hi, he⟩
      simp only [hit, if_neg hne]
    simp [hz]

private theorem hits_full {q : ℕ} [NeZero q] (A : ℕ) (u : ZMod q) : hits A q u = 1 := by
  let i := (u - (A : ZMod q)).val
  apply hits_eq_one le_rfl (ZMod.val_lt _ : i < q)
  rw [Nat.cast_add, ZMod.natCast_zmod_val]
  ring

private theorem prefix_eq {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (A L : ℕ) :
    (∑ i ∈ range L, pointError a (A + i)) = hits A L (a : ZMod q) -
      (∑ u : (ZMod q)ˣ, hits A L (u : ZMod q)) / Fintype.card (ZMod q)ˣ := by
  simp only [pointError, sum_sub_distrib, hits, ← sum_div]
  rw [sum_comm]

private theorem prefix_full {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (A : ℕ) :
    (∑ i ∈ range q, pointError a (A + i)) = 0 := by
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prefix_eq]
  simp only [hits_full, sum_const, card_univ, nsmul_eq_mul, mul_one, div_self hcard, sub_self]

private theorem prefix_short {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (A L : ℕ) (hL : L ≤ q) :
    |∑ i ∈ range L, pointError a (A + i)| ≤ 1 := by
  rw [prefix_eq]
  have hcard : (0 : ℝ) < Fintype.card (ZMod q)ˣ := by exact_mod_cast Fintype.card_pos
  have hlo : 0 ≤ ∑ u : (ZMod q)ˣ, hits A L (u : ZMod q) :=
    sum_nonneg fun u _ => (hits_short A L hL (u : ZMod q)).1
  have hhi : ∑ u : (ZMod q)ˣ, hits A L (u : ZMod q) ≤ Fintype.card (ZMod q)ˣ := by
    calc
      _ ≤ ∑ _u : (ZMod q)ˣ, (1 : ℝ) := sum_le_sum fun u _ => (hits_short A L hL (u : ZMod q)).2
      _ = _ := by simp
  have hmean₀ := div_nonneg hlo hcard.le
  have hmean₁ : (∑ u : (ZMod q)ˣ, hits A L (u : ZMod q)) / Fintype.card (ZMod q)ˣ ≤ 1 :=
    (div_le_iff₀ hcard).mpr (by simpa only [one_mul] using hhi)
  obtain ⟨h₁, h₂⟩ := hits_short A L hL (a : ZMod q)
  exact abs_le.mpr ⟨by linarith only [h₁, hmean₁], by linarith only [h₂, hmean₀]⟩

/-- Complete blocks have zero discrepancy and the last block costs at most one. -/
theorem prefix_abs_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (A L : ℕ) :
    |∑ i ∈ range L, pointError a (A + i)| ≤ 1 := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hL : L ≤ q
    · exact prefix_short a A L hL
    · have hq := NeZero.pos q
      have hlen : q + (L - q) = L := by omega
      rw [← hlen, sum_range_add, prefix_full, zero_add]
      have hper (i : ℕ) : pointError a (A + (q + i)) = pointError a (A + i) := by
        have he : (((A + (q + i)) : ℕ) : ZMod q) = ((A + i : ℕ) : ZMod q) := by simp
        simp only [pointError, hit, he]
      simp_rw [hper]
      exact ih (L - q) (by omega)

/-- A nonnegative monotone weight, including the logarithmic interval
weight in §3.10, costs at most twice its exterior endpoint. -/
theorem weighted_interval_abs_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (A L : ℕ)
    {w : ℕ → ℝ} (hw : Monotone w) (hw₀ : 0 ≤ w 0) :
    |∑ i ∈ range L, w i * pointError a (A + i)| ≤ 2 * w L := by
  simpa only [mul_one] using RectangleSummation.weighted_prefix_abs_le w
    (fun i => pointError a (A + i)) L zero_le_one hw hw₀ (fun k _ => prefix_abs_le a A k)

end Goldbach1745928.OneLongVariable
