import Goldbach1745928.SimplexVolume
import Goldbach1745928.EulerianVolumeArithmetic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Powerset

open Finset Set MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.CorrectionGeometry

def cubeCumulative (n : ℕ) (j : ℕ) : Set (Fin n → ℝ) :=
  positiveSimplex n (j : ℝ) ∩ {x | ∀ i, x i < 1}

private def violatedFaces {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i ∈ s, 1 ≤ x i}

private noncomputable def faceTranslation {n : ℕ} (s : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ s then -1 else 0

private theorem faceTranslation_sum {n : ℕ} (s : Finset (Fin n)) :
    (∑ i, faceTranslation s i) = -(s.card : ℝ) := by
  unfold faceTranslation
  rw [← Finset.sum_filter]
  simp

private theorem face_preimage {n : ℕ} (j : ℝ) (s : Finset (Fin n)) :
    positiveSimplex n j ∩ violatedFaces s =
      (fun x => faceTranslation s + x) ⁻¹' positiveSimplex n (j - (s.card : ℝ)) := by
  ext x
  have hs : (∑ i, (faceTranslation s + x) i) = (∑ i, x i) - (s.card : ℝ) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, faceTranslation_sum]
    ring
  change ((∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ j) ∧ (∀ i ∈ s, 1 ≤ x i) ↔
    (∀ i, 0 ≤ (faceTranslation s + x) i) ∧ (∑ i, (faceTranslation s + x) i) ≤ j - (s.card : ℝ)
  rw [hs]
  constructor
  · rintro ⟨⟨hx, hsum⟩, hs⟩
    refine ⟨?_, sub_le_sub_right hsum _⟩
    intro i
    by_cases hi : i ∈ s
    · simp only [Pi.add_apply, faceTranslation, if_pos hi]
      linarith only [hs i hi]
    · simpa [faceTranslation, hi] using hx i
  · rintro ⟨hx, hsum⟩
    refine ⟨⟨?_, by linarith only [hsum]⟩, ?_⟩
    · intro i
      have h := hx i
      by_cases hi : i ∈ s
      · simp only [Pi.add_apply, faceTranslation, if_pos hi] at h
        linarith
      · simpa [faceTranslation, hi] using h
    · intro i hi
      have h := hx i
      simp only [Pi.add_apply, faceTranslation, if_pos hi] at h
      linarith

private theorem face_volume_real {n : ℕ} (hn : 0 < n) (j : ℕ) (s : Finset (Fin n)) :
    volume.real (positiveSimplex n (j : ℝ) ∩ violatedFaces s) =
      (((j - s.card : ℕ) : ℝ) ^ n) / (n.factorial : ℝ) := by
  unfold Measure.real
  rw [face_preimage, measure_preimage_add]
  by_cases h : s.card ≤ j
  · have hcast : (s.card : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    rw [volume_positiveSimplex _ _ (sub_nonneg.mpr hcast),
      ENNReal.toReal_ofReal (by positivity), Nat.cast_sub h]
  · have hneg : (j : ℝ) - (s.card : ℝ) < 0 := by
      exact sub_neg.mpr (by exact_mod_cast lt_of_not_ge h)
    have hset : positiveSimplex n ((j : ℝ) - (s.card : ℝ)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hsum : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx.1 i
      exact (not_le_of_gt hneg) (hsum.trans hx.2)
    rw [hset, measure_empty, ENNReal.toReal_zero, Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge h))]
    simp [zero_pow hn.ne']

/-- Inclusion-exclusion for the positive simplex cut by the unit cube. -/
theorem cubeCumulative_volume_real {n : ℕ} (hn : 0 < n) (j : ℕ) :
    volume.real (cubeCumulative n j) = (cubeCumulativeNumerator n j : ℝ) / (n.factorial : ℝ) := by
  let B := positiveSimplex n (j : ℝ)
  let face (i : Fin n) := B ∩ {x : Fin n → ℝ | 1 ≤ x i}
  let U := ⋃ i ∈ (Finset.univ : Finset (Fin n)), face i
  let S := (Finset.univ : Finset (Fin n)).powerset
  let g (s : Finset (Fin n)) : ℝ :=
    (-1 : ℝ) ^ s.card * volume.real (B ∩ violatedFaces s)
  have hB : volume B ≠ ∞ := by
    dsimp [B]
    rw [volume_positiveSimplex _ _ (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hface (i : Fin n) : MeasurableSet (face i) :=
    (measurable_positiveSimplex _ _).inter (measurableSet_le measurable_const (measurable_pi_apply i))
  have hU : MeasurableSet U := by
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hface i
  have hsub : U ⊆ B := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, hi'⟩ := Set.mem_iUnion.mp hi
    exact hi'.1
  have hcube : B \ U = cubeCumulative n j := by
    ext x
    simp only [U, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_univ, exists_const,
      cubeCumulative, Set.mem_inter_iff, Set.mem_ofPred_eq, face]
    constructor
    · exact fun h => ⟨h.1, fun i => lt_of_not_ge (fun hi => h.2 ⟨i, h.1, hi⟩)⟩
    · rintro ⟨h, hi⟩
      exact ⟨h, fun ⟨i, _, hi'⟩ => (not_le_of_gt (hi i)) hi'⟩
  have htotal : volume.real (cubeCumulative n j) + volume.real U = volume.real B := by
    have h := measureReal_sdiff_add_inter (μ := volume) (s := B) hU hB
    rw [hcube, Set.inter_eq_right.mpr hsub] at h
    exact h
  have hinter (s : Finset (Fin n)) (hs : s.Nonempty) : (⋂ i ∈ s, face i) = B ∩ violatedFaces s := by
    ext x
    simp only [Set.mem_iInter, face, Set.mem_inter_iff, Set.mem_ofPred_eq, violatedFaces]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hs
      exact ⟨(h i hi).1, fun j hj => (h j hj).2⟩
    · exact fun ⟨hB, hv⟩ i hi => ⟨hB, hv i hi⟩
  have hU' : volume.real U = -(∑ s ∈ S with s.Nonempty, g s) := by
    rw [measureReal_biUnion_eq_sum_powerset (μ := volume)
      (fun i _ => hface i) (fun _ _ => measure_ne_top_of_subset Set.inter_subset_left hB)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [hinter s (mem_filter.mp hs).2, pow_succ]
    dsimp [g]
    ring
  have hempty : (∅ : Finset (Fin n)) ∈ S := by simp [S]
  have hfilter : S.filter Finset.Nonempty = S.erase ∅ := by
    ext s
    simp only [mem_filter, mem_erase, Finset.nonempty_iff_ne_empty, and_comm]
  have hsum : (∑ s ∈ S, g s) = volume.real (cubeCumulative n j) := by
    have he := sum_erase_add S g hempty
    have hz : g ∅ = volume.real B := by simp [g, violatedFaces]
    rw [hz] at he
    rw [hfilter] at hU'
    linarith only [he, hU', htotal]
  rw [← hsum]
  have hcl (s : Finset (Fin n)) :
      g s = (-1 : ℝ) ^ s.card * (((j - s.card : ℕ) : ℝ) ^ n) / (n.factorial : ℝ) := by
    dsimp [g, B]
    rw [face_volume_real hn]
    ring
  simp_rw [hcl]
  have hmap : ∀ s ∈ S, s.card ∈ range (n + 1) := by
    intro s _
    apply Finset.mem_range.mpr
    simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (card_le_univ s)
  rw [← sum_fiberwise_of_maps_to' hmap
    (fun i : ℕ => (-1 : ℝ) ^ i * (((j - i : ℕ) : ℝ) ^ n) / (n.factorial : ℝ))]
  unfold cubeCumulativeNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change (∑ s ∈ S.filter (fun s => s.card = i),
    (-1 : ℝ) ^ i * (((j - i : ℕ) : ℝ) ^ n) * (n.factorial : ℝ)⁻¹) = _
  rw [← powersetCard_eq_filter, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  ring

end Goldbach1745928.CorrectionGeometry
