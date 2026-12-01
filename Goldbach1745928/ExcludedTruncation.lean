import Goldbach1745928.RefinedBound
import Goldbach1745928.Truncation

open Finset Filter
open scoped Classical Topology

namespace Goldbach1745928

noncomputable def excludedProductCutoff (N B : ℕ) : ℝ :=
  N / Real.log (N : ℝ) ^ B

noncomputable def smallExcludedTriples (b : ℝ) (B N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (excludedTriples b N).filter fun x => (x.2.1 : ℝ) * x.2.2 < excludedProductCutoff N B

noncomputable def largeExcludedTriples (b : ℝ) (B N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (excludedTriples b N).filter fun x => excludedProductCutoff N B ≤ (x.2.1 : ℝ) * x.2.2

private theorem smallExcluded_card_le (b : ℝ) (B N : ℕ) :
    (smallExcludedTriples b B N).card ≤ ⌊excludedProductCutoff N B⌋₊ := by
  have hm : (smallExcludedTriples b B N : Set (ℕ × ℕ × ℕ)).MapsTo
      (fun x => x.2.1 * x.2.2) (Icc 1 ⌊excludedProductCutoff N B⌋₊ : Finset ℕ) := by
    rintro ⟨p, r, q⟩ hx
    obtain ⟨htri, hsmall⟩ := mem_filter.mp hx
    simp only [excludedTriples, mem_filter] at htri
    obtain ⟨_, _, hr, hq, _⟩ := htri
    exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hq.pos,
      Nat.le_floor (by simpa only [Nat.cast_mul] using hsmall.le)⟩
  have hi : (smallExcludedTriples b B N : Set (ℕ × ℕ × ℕ)).InjOn
      (fun x => x.2.1 * x.2.2) :=
    (excludedTriples_inj_product b N).mono (by intro x hx; exact (mem_filter.mp hx).1)
  simpa using card_le_card_of_injOn _ hm hi

theorem smallExcluded_normalized_tendsto_zero (b : ℝ) {B : ℕ} (hB : 3 ≤ B) :
    Tendsto (fun N : ℕ => ((smallExcludedTriples b B N).card : ℝ) / H N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => 1 / (universalFactor * Real.log (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlog.const_mul_atTop universalFactor_pos)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (H_pos hN).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 1] with N hN hl
    have hnonneg : 0 ≤ excludedProductCutoff N B := by
      unfold excludedProductCutoff
      positivity
    have hcard : ((smallExcludedTriples b B N).card : ℝ) ≤ excludedProductCutoff N B :=
      (Nat.cast_le.mpr (smallExcluded_card_le b B N)).trans (Nat.floor_le hnonneg)
    exact (div_le_div_of_nonneg_right hcard (H_pos hN).le).trans
      (Truncation.cutoff_div_H_le hN hl hB)

theorem excludedUpper_of_largeExcluded {a b : ℝ} {B : ℕ} (hB : 3 ≤ B)
    (h : AsymptoticUpper (fun N => ((largeExcludedTriples b B N).card : ℝ) / H N) a) :
    AsymptoticUpper (excludedNormalizedAt b) a := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have hsmall := (smallExcluded_normalized_tendsto_zero b hB).mono_left
    (show evenAtTop ≤ atTop from inf_le_left)
  have hfinal : ∀ᶠ N in evenAtTop, excludedNormalizedAt b N ≤ a + ε := by
    filter_upwards [(h _ hδ).eventually, (tendsto_order.mp hsmall).2 _ hδ] with N hbig htail
    have hsum : (largeExcludedTriples b B N).card + (smallExcludedTriples b B N).card =
        (excludedTriples b N).card := by
      simpa only [largeExcludedTriples, smallExcludedTriples, not_le] using
        (excludedTriples b N).card_filter_add_card_filter_not
          (fun x => excludedProductCutoff N B ≤ (x.2.1 : ℝ) * x.2.2)
    rw [excludedNormalizedAt, ← hsum, Nat.cast_add, add_div]
    linarith only [hbig, htail]
  rw [evenAtTop, eventually_inf_principal] at hfinal
  exact eventually_atTop.mp hfinal

private theorem excluded_log_factor_ge {b : ℝ} (hb : 0 < b) {r q : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hbad : (q : ℝ) ^ b < (r : ℝ)) :
    b / (1 + b) * Real.log (r * (q : ℝ)) ≤ Real.log (r : ℝ) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have h := Real.log_lt_log (Real.rpow_pos_of_pos hq₀ b) hbad
  rw [Real.log_rpow hq₀, Real.log_mul hr₀.ne' hq₀.ne', div_mul_eq_mul_div] at *
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [h]

/-- Above the product cutoff, the lower bound on the smaller factor gives
the fixed positive exponent cutoff used in the excluded-region estimate. -/
theorem largeExcluded_rough_eventually {b κ : ℝ} (hb : 0 < b) (hκ : κ < b / (1 + b)) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ largeExcludedTriples b B N,
      (N : ℝ) ^ κ ≤ (x.2.1 : ℝ) ∧ (N : ℝ) ^ κ ≤ (x.2.2 : ℝ) := by
  let γ := b / (1 + b)
  have hγ : 0 < γ := div_pos hb (by linarith)
  have hδ : 0 < 1 - κ / γ := sub_pos.mpr ((div_lt_one₀ hγ).mpr hκ)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (B : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog).const_mul (B : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_order.mp ht).2 _ hδ] with N hN htN
  rintro ⟨p, r, q⟩ hx
  obtain ⟨htri, hbig⟩ := mem_filter.mp hx
  simp only [excludedTriples, mem_filter] at htri
  obtain ⟨_, _, hr, hq, _, hbad, hrq⟩ := htri
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn₀ : (0 : ℝ) < N := by linarith
  have hl := Real.log_pos hn
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hcut : 0 < excludedProductCutoff N B := div_pos hn₀ (pow_pos hl B)
  have hlogs := Real.log_le_log hcut hbig
  rw [excludedProductCutoff, Real.log_div hn₀.ne' (pow_ne_zero _ hl.ne'), Real.log_pow] at hlogs
  have hscaled := (div_lt_iff₀ hl).mp htN
  have hsmall : (κ / γ) * Real.log (N : ℝ) ≤
      Real.log (N : ℝ) - (B : ℝ) * Real.log (Real.log (N : ℝ)) := by linarith only [hscaled]
  have hκlog := (mul_le_mul_of_nonneg_left (hsmall.trans hlogs) hγ.le).trans
    (excluded_log_factor_ge hb hr hq hbad)
  have halg : γ * (κ / γ * Real.log (N : ℝ)) = κ * Real.log (N : ℝ) := by field_simp
  rw [halg, ← Real.log_rpow hn₀] at hκlog
  have hlow := (Real.log_le_log_iff (Real.rpow_pos_of_pos hn₀ κ) hr₀).mp hκlog
  exact ⟨hlow, hlow.trans (Nat.cast_le.mpr hrq)⟩

end Goldbach1745928
