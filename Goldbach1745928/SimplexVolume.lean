import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Filter Finset Set MeasureTheory
open scoped ENNReal Topology

namespace Goldbach1745928.CorrectionGeometry

/-- The nonnegative coordinate simplex; the upper face is included. -/
def positiveSimplex (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ r}

theorem measurable_positiveSimplex (n : ℕ) (r : ℝ) : MeasurableSet (positiveSimplex n r) := by
  have h₁ : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    rw [show {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin n, {x | 0 ≤ x i} by ext x; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h₂ : MeasurableSet {x : Fin n → ℝ | (∑ i, x i) ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter h₂

/-- The elementary simplex volume, proved by slicing in the first
coordinate and integrating the induction formula. -/
theorem volume_positiveSimplex (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    volume (positiveSimplex n r) = ENNReal.ofReal (r ^ n / (n.factorial : ℝ)) := by
  induction n generalizing r with
  | zero =>
    have hset : positiveSimplex 0 r = univ := by ext x; simp [positiveSimplex, hr]
    rw [hset]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = _
    simp [Measure.pi_empty_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp : MeasurePreserving e.symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let P := e.symm ⁻¹' positiveSimplex (n + 1) r
    have hP : MeasurableSet P := e.symm.measurable (measurable_positiveSimplex _ _)
    have hsection (t : ℝ) :
        Prod.mk t ⁻¹' P = if t ∈ Icc 0 r then positiveSimplex n (r - t) else ∅ := by
      have hm (y : Fin n → ℝ) : (t, y) ∈ P ↔
          (0 ≤ t ∧ ∀ i, 0 ≤ y i) ∧ t + (∑ i, y i) ≤ r := by
        simp only [P, Set.mem_preimage, e, positiveSimplex, Set.mem_ofPred_eq,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply,
          Fin.sum_univ_succ, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
      by_cases ht : t ∈ Icc 0 r
      · rw [if_pos ht]
        ext y
        change (t, y) ∈ P ↔ y ∈ positiveSimplex n (r - t)
        rw [hm]
        constructor
        · rintro ⟨⟨_, hy⟩, hs⟩
          exact ⟨hy, by linarith⟩
        · rintro ⟨hy, hs⟩
          exact ⟨⟨ht.1, hy⟩, by linarith⟩
      · rw [if_neg ht]
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨⟨ht₀, hy₀⟩, hs⟩ := (hm y).mp hy
        have hsum : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => hy₀ i
        exact ht ⟨ht₀, by linarith⟩
    let f (t : ℝ) := (r - t) ^ n / (n.factorial : ℝ)
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hfint : IntervalIntegrable f volume 0 r := hf.intervalIntegrable ..
    have hf₀ : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnonneg : 0 ≤ r - t := sub_nonneg.mpr ht.2
      dsimp [f]
      positivity
    calc
      _ = ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) P :=
        (hp.measure_preimage (measurable_positiveSimplex _ _).nullMeasurableSet).symm
      _ = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' P) := Measure.prod_apply hP
      _ = ∫⁻ t in Icc 0 r, ENNReal.ofReal (f t) := by
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro t
        rw [hsection]
        by_cases ht : t ∈ Icc 0 r
        · rw [if_pos ht, indicator_of_mem ht, ih (r - t) (sub_nonneg.mpr ht.2)]
        · rw [if_neg ht, measure_empty, indicator_of_notMem ht]
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..r, f t) := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← ofReal_integral_eq_lintegral_ofReal hfint.1 hf₀, ← intervalIntegral.integral_of_le hr]
      _ = _ := by
        congr 1
        unfold f
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun t => t ^ n),
          sub_self, sub_zero, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        rw [div_div]

end Goldbach1745928.CorrectionGeometry
