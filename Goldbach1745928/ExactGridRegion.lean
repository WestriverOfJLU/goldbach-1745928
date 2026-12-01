import Goldbach1745928.ExactGridPacking
import Goldbach1745928.CorrectionPolynomialBound

open Finset Polynomial MeasureTheory
open scoped Classical

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

open DirectedConvolution

def slotOffset (slots : List ℕ) : ℕ := (slots.map lo).sum

noncomputable def globalProduct (slots : List ℕ) : ℝ[X] :=
  (slots.map (fun g => bandPolynomial (Ico (lo g) (hi g)))).prod

private theorem globalProduct_shift (slots : List ℕ) :
    globalProduct slots = Polynomial.monomial (slotOffset slots) 1 * realProduct slots := by
  induction slots with
  | nil => simp [globalProduct, slotOffset, realProduct]
  | cons g gs ih =>
    change bandPolynomial (Ico (lo g) (hi g)) * globalProduct gs =
      Polynomial.monomial (lo g + slotOffset gs) 1 * (realBand g * realProduct gs)
    rw [realBand_shift, ih]
    calc
      _ = (Polynomial.monomial (lo g) 1 * Polynomial.monomial (slotOffset gs) 1) *
          (realBand g * realProduct gs) := by ring
      _ = _ := by rw [Polynomial.monomial_mul_monomial, one_mul]

private theorem shifted_coeff (p : ℝ[X]) (o k : ℕ) :
    (Polynomial.monomial o 1 * p).coeff k =
      if o ≤ k then p.coeff (k - o) else 0 := by
  split_ifs with h
  · calc
      _ = (Polynomial.monomial o 1 * p).coeff ((k - o) + o) := by rw [Nat.sub_add_cancel h]
      _ = _ := by rw [Polynomial.coeff_monomial_mul, one_mul]
  · rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun i hi => ?_
    have he := Finset.mem_antidiagonal.mp hi
    have hn : i.1 ≠ o := by omega
    simp [Polynomial.coeff_monomial, Ne.symm hn]

private theorem regionPolynomial_eq_globalProduct {d : ℕ} (g : Fin (d + 1) → ℕ) :
    regionPolynomial (fun i : Fin d => lo (g i.castSucc))
        (fun i : Fin d => hi (g i.castSucc)) (lo (g (Fin.last d))) (hi (g (Fin.last d))) =
      globalProduct (List.ofFn g) := by
  unfold globalProduct regionPolynomial
  rw [List.map_ofFn, List.prod_ofFn, Fin.prod_univ_castSucc]
  rfl

noncomputable def regionMass {d : ℕ} (g : Fin (d + 1) → ℕ) : ℝ :=
  ∫ t in bandRegion mesh (fun i : Fin d => lo (g i.castSucc))
    (fun i : Fin d => hi (g i.castSucc)) (lo (g (Fin.last d)))
    (hi (g (Fin.last d))), reciprocalDensity t

private theorem regionMass_le_shifted_sum {d : ℕ} (hd : 0 < d) (hmax : d ≤ 10)
    (g : Fin (d + 1) → ℕ) (hg : ∀ i, g i < 5) :
    regionMass g ≤
      ∑ ell ∈ Icc 1 d, sliceMultiplier d mesh ell *
        (if slotOffset (List.ofFn g) ≤ mesh - ell then
          (realProduct (List.ofFn g)).coeff (mesh - ell - slotOffset (List.ofFn g)) else 0) := by
  have hM : 0 < mesh := by decide
  have hdM : d ≤ mesh := hmax.trans (by decide)
  simpa only [regionMass, regionPolynomial_eq_globalProduct, globalProduct_shift, shifted_coeff]
    using bandIntegral_le_exactPolynomial hd hmax hM hdM
      (fun i : Fin d => lo (g i.castSucc)) (fun i : Fin d => hi (g i.castSucc))
      (lo (g (Fin.last d))) (hi (g (Fin.last d)))
      (fun i => lo_pos (hg i.castSucc)) (lo_pos (hg (Fin.last d)))

theorem regionMass_le_zero_of_offset {d : ℕ} (hd : 0 < d) (hmax : d ≤ 10)
    (g : Fin (d + 1) → ℕ) (hg : ∀ i, g i < 5)
    (hoff : mesh ≤ slotOffset (List.ofFn g)) : regionMass g ≤ 0 := by
  refine (regionMass_le_shifted_sum hd hmax g hg).trans_eq ?_
  refine sum_eq_zero fun ell he => ?_
  have hell : 1 ≤ ell := (mem_Icc.mp he).1
  have hM : 0 < mesh := by decide
  have hn : ¬ slotOffset (List.ofFn g) ≤ mesh - ell := by omega
  rw [if_neg hn, mul_zero]

private theorem sum_list_range_eq (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).sum = ∑ j ∈ Finset.range d, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem exactGridNumerator_sum (d offset encoded : ℕ) :
    exactGridNumerator (d + 1) offset encoded =
      ∑ ell ∈ Finset.Icc 1 d, if offset ≤ mesh - ell then
        eulerian d (ell - 1) * unpackExact encoded (mesh - ell - offset) else 0 := by
  have he : Finset.Icc 1 d = (Finset.range d).image (fun i => i + 1) := by
    ext j
    constructor
    · intro hj
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hj
      exact mem_image.mpr ⟨j - 1, mem_range.mpr (by omega), by omega⟩
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have hi' := mem_range.mp hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [exactGridNumerator, Nat.add_sub_cancel, sum_list_range_eq, he,
    sum_image (fun i _ j _ h => by omega)]
  simp only [Nat.add_sub_cancel]

private theorem rearrange_slice_bound (m e f s c : ℝ) :
    m * (e / f) * (c / s) = (m / (f * s)) * (e * c) := by
  rw [← mul_div_assoc m e f, div_mul_div_comm, div_mul_eq_mul_div₀, mul_assoc]

theorem regionMass_le_grid {d : ℕ} (hd : 0 < d) (hmax : d ≤ 10)
    (g : Fin (d + 1) → ℕ) (hg : ∀ i, g i < 5)
    {slots : List ℕ} (hslots : List.ofFn g = slots)
    (hbudget : (slots.map bandMass).prod < base) :
    regionMass g ≤ ((mesh : ℝ) / ((d.factorial : ℝ) * (scale : ℝ) ^ (d + 1))) *
      (exactGridNumerator (d + 1) (slotOffset slots)
        (packedTruncatedProduct slots (mesh - slotOffset slots)) : ℝ) := by
  have hbase := regionMass_le_shifted_sum hd hmax g hg
  rw [hslots] at hbase
  have hvalid : ∀ b ∈ slots, b < 5 := by
    rw [← hslots]
    intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact hg i
  have hlen : slots.length = d + 1 := by rw [← hslots, List.length_ofFn]
  refine hbase.trans ?_
  rw [exactGridNumerator_sum, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun ell he => ?_
  have hell : 1 ≤ ell := (mem_Icc.mp he).1
  by_cases h : slotOffset slots ≤ mesh - ell
  · have hM : 0 < mesh := by decide
    have hindex : mesh - ell - slotOffset slots < mesh - slotOffset slots := by omega
    have hreal := (realProduct_enclosed slots hvalid (mesh - ell - slotOffset slots)).2
    rw [hlen, ← packedTruncatedProduct_coeff hvalid hbudget hindex] at hreal
    simp only [if_pos h, Nat.cast_mul]
    have hweight : 0 ≤ sliceMultiplier d mesh ell :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    calc
      _ ≤ sliceMultiplier d mesh ell *
          ((unpackExact (packedTruncatedProduct slots (mesh - slotOffset slots))
            (mesh - ell - slotOffset slots) : ℝ) / (scale : ℝ) ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left hreal hweight
      _ = _ := rearrange_slice_bound _ _ _ _ _
  · simp only [if_neg h, Nat.cast_zero, mul_zero, le_refl]

end Goldbach1745928.CorrectionGeometry.ExactGrid
