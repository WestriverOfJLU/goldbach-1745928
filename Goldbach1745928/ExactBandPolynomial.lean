import Goldbach1745928.CorrectionGridNumerics
import Goldbach1745928.GridPolynomialMass

open Finset Polynomial

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

open DirectedConvolution

def lo (g : ℕ) : ℕ := endpoints[g]?.getD 0
def hi (g : ℕ) : ℕ := endpoints[g + 1]?.getD 0

theorem lo_pos {g : ℕ} (hg : g < 5) : 0 < lo g := by
  interval_cases g <;> decide

noncomputable def realBand (g : ℕ) : ℝ[X] :=
  ∑ i ∈ range (hi g - lo g), Polynomial.monomial i (1 / ((lo g + i : ℕ) : ℝ))

noncomputable def integerBand (g : ℕ) : ℕ[X] :=
  Polynomial.ofFn (gridReciprocals g).length (gridReciprocals g).get

theorem realBand_coeff (g i : ℕ) :
    (realBand g).coeff i =
      if i < hi g - lo g then 1 / ((lo g + i : ℕ) : ℝ) else 0 := by
  unfold realBand
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem integerBand_coeff (g i : ℕ) :
    (integerBand g).coeff i =
      if i < hi g - lo g then ceilDiv scale (lo g + i) else 0 := by
  unfold integerBand
  rw [ofFn_coeff_eq_zeroPad]
  by_cases h : i < hi g - lo g
  · have h' : i < (gridReciprocals g).length := by simpa [gridReciprocals, lo, hi] using h
    have h'' : i < endpoints[g + 1]?.getD 0 - endpoints[g]?.getD 0 := h
    simp [zeroPad, gridReciprocals, lo, hi, h'']
  · have h' : ¬ i < (gridReciprocals g).length := by simpa [gridReciprocals, lo, hi] using h
    simp [zeroPad, h, h']

theorem realBand_enclosed (g i : ℕ) (hg : g < 5) :
    0 ≤ (realBand g).coeff i ∧ (realBand g).coeff i ≤ ((integerBand g).coeff i : ℝ) / scale := by
  rw [realBand_coeff, integerBand_coeff]
  split_ifs
  · have hpos : 0 < lo g + i := (lo_pos hg).trans_le (Nat.le_add_right ..)
    have hden : (0 : ℝ) < ((lo g + i : ℕ) : ℝ) := by exact_mod_cast hpos
    have hQ : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
    refine ⟨one_div_nonneg.mpr hden.le, (div_le_div_iff₀ hden hQ).mpr ?_⟩
    rw [one_mul, mul_comm]
    exact_mod_cast le_mul_ceilDiv scale (lo g + i) hpos
  · simp

noncomputable def realProduct (slots : List ℕ) : ℝ[X] := (slots.map realBand).prod
noncomputable def integerProduct (slots : List ℕ) : ℕ[X] := (slots.map integerBand).prod

/-- The product is formed exactly over integer digits. Dividing its
coefficients only at the end gives an upper enclosure of the real product. -/
theorem realProduct_enclosed (slots : List ℕ) (hs : ∀ g ∈ slots, g < 5) (i : ℕ) :
    0 ≤ (realProduct slots).coeff i ∧
      (realProduct slots).coeff i ≤ ((integerProduct slots).coeff i : ℝ) / (scale : ℝ) ^ slots.length := by
  induction slots generalizing i with
  | nil =>
    simp only [realProduct, integerProduct, List.map_nil, List.prod_nil, List.length_nil, pow_zero, div_one]
    by_cases hi : i = 0 <;> simp [Polynomial.coeff_one, hi]
  | cons g gs ih =>
    have hg := hs g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g' < 5 := fun g' h => hs g' (List.mem_cons_of_mem _ h)
    have hQ : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
    change 0 ≤ (realBand g * realProduct gs).coeff i ∧
      (realBand g * realProduct gs).coeff i ≤
        ((integerBand g * integerProduct gs).coeff i : ℝ) / (scale : ℝ) ^ (gs.length + 1)
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine ⟨sum_nonneg (fun x _ => mul_nonneg (realBand_enclosed g x.1 hg).1 (ih hgs x.2).1), ?_⟩
    calc
      _ ≤ ∑ x ∈ Finset.antidiagonal i,
          (((integerBand g).coeff x.1 : ℝ) / scale) *
            (((integerProduct gs).coeff x.2 : ℝ) / (scale : ℝ) ^ gs.length) := by
        refine sum_le_sum fun x _ => ?_
        exact mul_le_mul (realBand_enclosed g x.1 hg).2 (ih hgs x.2).2 (ih hgs x.2).1 (by positivity)
      _ = _ := by
        simp only [Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul, pow_succ]
        exact sum_congr rfl (fun x _ => by field_simp [hQ.ne'])

theorem realBand_shift (g : ℕ) :
    bandPolynomial (Ico (lo g) (hi g)) = Polynomial.monomial (lo g) 1 * realBand g := by
  have hset : Ico (lo g) (hi g) = (range (hi g - lo g)).image (fun i => lo g + i) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hk
      exact mem_image.mpr ⟨k - lo g, mem_range.mpr (by omega), by omega⟩
    · intro hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hi' := mem_range.mp hi
      exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [bandPolynomial, hset, sum_image (fun i _ j _ e => Nat.add_left_cancel e)]
  unfold realBand
  simp only [mul_sum, Polynomial.monomial_mul_monomial, one_mul]

end Goldbach1745928.CorrectionGeometry.ExactGrid
