import Goldbach1745928.TwoCompletedIntervals

open Finset
open scoped Classical

namespace Goldbach1745928.FourierCompletion

private theorem unit_row_eq {q : ℕ} (a u : (ZMod q)ˣ) (v : ZMod q) :
    (u : ZMod q) * v = (a : ZMod q) ↔ v = (↑(a * u⁻¹) : ZMod q) := by
  constructor
  · intro h
    calc
      v = (↑(u⁻¹) : ZMod q) * ((u : ZMod q) * v) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [h, Units.val_mul, mul_comm]
  · intro h
    rw [h, Units.val_mul, ← mul_assoc, mul_comm (u : ZMod q), mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mul_one]

private theorem row_by_units {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x : ZMod q)
    {ι : Type*} (J : Finset ι) (v : ι → ZMod q) :
    (∑ u : (ZMod q)ˣ, if x = (u : ZMod q) then
      (J.filter (fun j => v j = (↑(a * u⁻¹) : ZMod q))).card else 0) =
    (J.filter (fun j => x * v j = a)).card := by
  by_cases hx : IsUnit x
  · obtain ⟨t, rfl⟩ := hx
    rw [sum_eq_single t]
    · have hset :
          J.filter (fun j => (t : ZMod q) * v j = a) =
            J.filter (fun j => v j = (↑(a * t⁻¹) : ZMod q)) := by
          ext j
          simp only [mem_filter, unit_row_eq]
      rw [hset, if_pos rfl]
    · intro u _ hu
      exact if_neg (fun h => hu (Units.ext h.symm))
    · simp
  · have hzero : J.filter (fun j => x * v j = a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have he := (mem_filter.mp hj).2
      exact hx (isUnit_of_mul_isUnit_left (he.symm ▸ a.isUnit))
    rw [hzero, card_empty]
    exact sum_eq_zero fun u _ => if_neg (fun (h : x = (u : ZMod q)) => hx (h.symm ▸ u.isUnit))

/-- Counting congruence pairs by the residue of the first variable. -/
theorem pairs_counted_by_units {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    {ι κ : Type*} (I : Finset ι) (J : Finset κ) (u : ι → ZMod q) (v : κ → ZMod q) :
    (∑ t : (ZMod q)ˣ, (I.filter (fun i => u i = (t : ZMod q))).card *
      (J.filter (fun j => v j = (↑(a * t⁻¹) : ZMod q))).card) =
    ((I ×ˢ J).filter (fun ij => u ij.1 * v ij.2 = (a : ZMod q))).card := by
  let row (t : (ZMod q)ˣ) := (J.filter (fun j => v j = (↑(a * t⁻¹) : ZMod q))).card
  calc
    _ = ∑ t : (ZMod q)ˣ, ∑ i ∈ I, if u i = (t : ZMod q) then row t else 0 := by
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]
      simp [row]
    _ = ∑ i ∈ I, (J.filter (fun j => u i * v j = a)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => row_by_units a (u i) J v
    _ = _ := by
      simp only [Finset.card_eq_sum_ones]
      simp only [Finset.sum_filter, Finset.sum_product]

theorem units_marginal_count {q : ℕ} [NeZero q] {ι : Type*}
    (I : Finset ι) (u : ι → ZMod q) :
    (∑ t : (ZMod q)ˣ, (I.filter (fun i => u i = (t : ZMod q))).card) =
      (I.filter (fun i => IsUnit (u i))).card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : IsUnit (u i)
  · obtain ⟨t, ht⟩ := he
    rw [if_pos (show IsUnit (u i) from ⟨t, ht⟩), sum_eq_single t]
    · exact if_pos ht.symm
    · intro s _ hs
      exact if_neg (fun h => hs (Units.ext (h.symm.trans ht.symm)))
    · simp
  · rw [if_neg he]
    exact sum_eq_zero fun t _ => if_neg (fun (ht : u i = (t : ZMod q)) => he (ht.symm ▸ t.isUnit))

/-- Integer interval counts, expressed using the modular ring. -/
theorem intervalDiscrepancy_eq_count {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (A B : ℤ) (L M : ℕ) :
    let u : ℕ → ZMod q := fun i => (A : ZMod q) + (i : ZMod q)
    let v : ℕ → ZMod q := fun j => (B : ZMod q) + (j : ZMod q)
    intervalDiscrepancy q a A B L M =
      (((range L ×ˢ range M).filter (fun ij => u ij.1 * v ij.2 = (a : ZMod q))).card : ℂ) -
        (((range L).filter (fun i => IsUnit (u i))).card : ℂ) *
          (((range M).filter (fun j => IsUnit (v j))).card : ℂ) / (q.totient : ℂ) := by
  dsimp only
  unfold intervalDiscrepancy intervalResidueMultiplicity
  dsimp only
  simp only [← Nat.cast_mul, ← Nat.cast_sum]
  rw [pairs_counted_by_units, units_marginal_count, units_marginal_count]

end Goldbach1745928.FourierCompletion
