import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset Filter Real
open scoped Classical

namespace Goldbach1745928.HeathBrown

noncomputable def longSlots {ι : Type*} (slots : Finset ι) (u : ι → ℝ) (δ : ℝ) : Finset ι :=
  slots.filter (fun i => 1 / 3 + δ / 4 < u i)

/-- The twelve-slot argument in the absence-of-a-medium-slot lemma.
The product scale permits a fixed factor, absorbed here as a small
exponent tolerance on the sum of the slot exponents. -/
theorem short_and_long_slots {ι : Type*} (slots : Finset ι) (u : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hsize : slots.card ≤ 12)
    (hpos : ∀ i ∈ slots, 0 ≤ u i)
    (hbelow : 1 - δ / 4 ≤ ∑ i ∈ slots, u i)
    (habove : (∑ i ∈ slots, u i) ≤ 1 + δ / 4)
    (hno : ∀ i ∈ slots, u i < 3 * δ ∨ 1 / 3 + δ / 4 < u i) :
    (longSlots slots u δ).Nonempty ∧ (longSlots slots u δ).card ≤ 2 ∧
      (∑ i ∈ slots \ longSlots slots u δ, u i) ≤ 36 * δ := by
  let big := longSlots slots u δ
  let small := slots \ big
  have hbig : big ⊆ slots := filter_subset ..
  have hsmall : small ⊆ slots := sdiff_subset
  have hsmall_each : ∀ i ∈ small, u i ≤ 3 * δ := by
    intro i hi
    obtain ⟨his, hin⟩ := mem_sdiff.mp hi
    rcases hno i his with hs | hb
    · exact hs.le
    · exact (hin (mem_filter.mpr ⟨his, hb⟩)).elim
  have hsmall_sum : (∑ i ∈ small, u i) ≤ 36 * δ := by
    calc
      _ ≤ ∑ _i ∈ small, 3 * δ := sum_le_sum hsmall_each
      _ = (small.card : ℝ) * (3 * δ) := by simp
      _ ≤ (12 : ℝ) * (3 * δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast (card_le_card hsmall).trans hsize
      _ = _ := by ring
  have hnonempty : big.Nonempty := by
    by_contra! he
    have hempty : big = ∅ := by simpa using he
    have hsum : (∑ i ∈ slots, u i) ≤ 36 * δ := by
      simpa [small, hempty] using hsmall_sum
    linarith only [hbelow, hsum, hδmax]
  have hbig_sum : (big.card : ℝ) * (1 / 3 + δ / 4) ≤ ∑ i ∈ slots, u i := by
    calc
      _ = ∑ _i ∈ big, (1 / 3 + δ / 4) := by simp [mul_add]
      _ ≤ ∑ i ∈ big, u i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbig (fun i hi _ => hpos i hi)
  have hbig_size : big.card ≤ 2 := by
    by_contra! hbad
    have hcast : (3 : ℝ) ≤ big.card := by exact_mod_cast (show 3 ≤ big.card by omega)
    have hterm := mul_le_mul_of_nonneg_right hcast (by linarith : 0 ≤ 1 / 3 + δ / 4)
    linarith only [hδ, hterm, hbig_sum, habove]
  exact ⟨hnonempty, hbig_size, hsmall_sum⟩

theorem no_medium_power_budgets {δ : ℝ} (hδ : δ ≤ 1 / 100000) :
    3 / 5 + 36 * δ < 1 ∧ 9 / 10 + 36 * δ < 1 := by
  constructor <;> linarith

/-- Any fixed logarithmic losses are paid by a strictly sublinear power.
This is the final limit arithmetic for the two no-medium regimes. -/
theorem sublinear_pays_log_saving {β : ℝ} (hβ : β < 1) (A B : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ β * log x ^ B ≤ x / log x ^ A := by
  have hgap : 0 < 1 - β := sub_pos.mpr hβ
  have hmain := (isLittleO_log_rpow_rpow_atTop (A + B) hgap).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hmain, eventually_gt_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx₁
  rw [Real.norm_of_nonneg (rpow_nonneg hl.le _),
    Real.norm_of_nonneg (rpow_nonneg hx₀.le _), one_mul] at hx
  rw [Real.rpow_add hl] at hx
  apply (le_div_iff₀ (rpow_pos_of_pos hl _)).mpr
  calc
    _ = x ^ β * (log x ^ A * log x ^ B) := by ring
    _ ≤ x ^ β * x ^ (1 - β) := mul_le_mul_of_nonneg_left hx (rpow_nonneg hx₀.le _)
    _ = x := by rw [← rpow_add hx₀, show β + (1 - β) = 1 by ring, rpow_one]

end Goldbach1745928.HeathBrown
