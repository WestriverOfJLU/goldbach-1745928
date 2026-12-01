import Goldbach1745928.ExactGridOccupations
import Mathlib.Data.Rat.Cast.CharZero

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

open DirectedConvolution

noncomputable def weightedOccupationIntegral (rank : ℕ) (v : List ℕ) : ℝ :=
  ((occupationWeight v).toNat : ℝ) / (7 * (occupationFactorials v : ℝ)) *
    occupationRegionMass rank v

private theorem term_value_cast (rank w m f : ℕ) :
    ((mesh * w * m : ℕ) : ℝ) / ((7 * scale ^ rank * (rank - 1).factorial * f : ℕ) : ℝ) =
      ((w : ℝ) / (7 * (f : ℝ))) *
        (((mesh : ℝ) / (((rank - 1).factorial : ℝ) * (scale : ℝ) ^ rank)) * (m : ℝ)) := by
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A successful exact product computation bounds the actual weighted
integral. The digit bound protects all of the needed coefficients. -/
theorem exactGridTerm_sound {rank : ℕ} {v : List ℕ} {r : ℚ}
    (hlo : 3 ≤ rank) (hhi : rank ≤ 11) (hv : v ∈ compositions rank 5)
    (h : exactGridTerm rank v = some r) :
    weightedOccupationIntegral rank v ≤ (r : ℝ) := by
  let slots := classSlots v
  let w := occupationWeight v
  let numerator := mesh * w.toNat * exactGridNumerator rank (slotOffset slots)
    (packedTruncatedProduct slots (mesh - slotOffset slots))
  let denominator := 7 * scale ^ rank * (rank - 1).factorial * occupationFactorials v
  change (if mesh ≤ slotOffset slots ∨ w ≤ 0 then some 0
    else if ¬ (slots.map bandMass).prod < base then none
    else some ((numerator : ℚ) / (denominator : ℚ))) = some r at h
  have hweight : (0 : ℝ) ≤ ((occupationWeight v).toNat : ℝ) / (7 * (occupationFactorials v : ℝ)) :=
    by positivity
  by_cases hskip : mesh ≤ slotOffset slots ∨ w ≤ 0
  · have hr : (0 : ℚ) = r := by
      simpa only [if_pos hskip, Option.some.injEq] using h
    subst r
    rw [Rat.cast_zero]
    rcases hskip with hoff | hw
    · exact mul_nonpos_of_nonneg_of_nonpos hweight (occupationRegionMass_le_zero_of_offset hlo hhi hv hoff)
    · unfold weightedOccupationIntegral
      rw [show occupationWeight v = w from rfl, Int.toNat_of_nonpos hw]
      simp
  · have hbudget : (slots.map bandMass).prod < base := by
      by_contra hbad
      simp only [if_neg hskip, if_pos hbad, reduceCtorEq] at h
    have hr : (numerator : ℚ) / (denominator : ℚ) = r := by
      simpa only [if_neg hskip, if_neg (not_not.mpr hbudget), Option.some.injEq] using h
    have hrReal := congrArg (fun q : ℚ => (q : ℝ)) hr
    simp only [Rat.cast_div, Rat.cast_natCast] at hrReal
    have hcast := term_value_cast rank w.toNat
      (exactGridNumerator rank (slotOffset slots) (packedTruncatedProduct slots (mesh - slotOffset slots)))
      (occupationFactorials v)
    change (numerator : ℝ) / (denominator : ℝ) = _ at hcast
    rw [← hrReal, hcast]
    exact mul_le_mul_of_nonneg_left (occupationRegionMass_le_numerator hlo hhi hv hbudget) hweight

private def ValidCase (c : ℕ × List ℕ) : Prop :=
  3 ≤ c.1 ∧ c.1 ≤ 11 ∧ c.2 ∈ compositions c.1 5

private theorem correctionGridCases_valid (c : ℕ × List ℕ) (hc : c ∈ correctionGridCases) :
    ValidCase c := by
  obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  have hip := List.mem_range.mp hi
  exact ⟨by omega, by omega, hv⟩

noncomputable def correctionIntegral : ℝ :=
  (correctionGridCases.map (fun c => weightedOccupationIntegral c.1 c.2)).sum

private theorem correctionGridFold_sound {cases : List (ℕ × List ℕ)}
    {initial out : ℚ} (hcases : ∀ c ∈ cases, ValidCase c)
    (h : cases.foldlM (fun value c => do
      let t ← exactGridTerm c.1 c.2
      return value + t) initial = some out) :
    (initial : ℝ) + (cases.map (fun c => weightedOccupationIntegral c.1 c.2)).sum ≤ (out : ℝ) := by
  induction cases generalizing initial out with
  | nil =>
    have he : initial = out := by simpa using h
    subst out
    simp
  | cons c rest ih =>
    have hvalid := hcases c (List.mem_cons_self ..)
    have hrest : ∀ t ∈ rest, ValidCase t := fun t ht => hcases t (List.mem_cons_of_mem _ ht)
    cases hterm : exactGridTerm c.1 c.2 with
    | none => simp [List.foldlM_cons, hterm] at h
    | some r =>
      have hs : rest.foldlM (fun value c => do
        let t ← exactGridTerm c.1 c.2
        return value + t) (initial + r) = some out := by
        simpa [List.foldlM_cons, hterm] using h
      have hcost := exactGridTerm_sound hvalid.1 hvalid.2.1 hvalid.2.2 hterm
      have hsub := ih hrest hs
      rw [Rat.cast_add] at hsub
      simp only [List.map_cons, List.sum_cons]
      linarith only [hcost, hsub]

/-- Evaluating the exact integer convolution gives a certified upper
bound on the sum of simplex integrals appearing in the correction. -/
theorem exactGridTotal_sound {r : ℚ} (h : exactGridTotal = some r) :
    correctionIntegral ≤ (r : ℝ) := by
  simpa [correctionIntegral] using correctionGridFold_sound correctionGridCases_valid h

end Goldbach1745928.CorrectionGeometry.ExactGrid
