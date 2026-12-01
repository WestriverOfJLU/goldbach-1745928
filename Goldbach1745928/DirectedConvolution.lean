import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Goldbach1745928.DirectedConvolution

/-- The upward rounding of one nonnegative integer coefficient. -/
def ceilDiv (n q : ℕ) : ℕ := (n + q - 1) / q

theorem le_mul_ceilDiv (n q : ℕ) (hq : 0 < q) : n ≤ q * ceilDiv n q := by
  have hdiv := Nat.mod_add_div (n + q - 1) q
  have hn := Nat.mod_lt (n + q - 1) hq
  unfold ceilDiv
  omega

/-- The coefficient step in the upper version of correction.py.
Each input coefficient is in units of 1/Q, and the product coefficient
is rounded back to those same units. -/
theorem upper_convolution_step {ι : Type*} (S : Finset ι) (A B : ι → ℝ)
    (a b : ι → ℕ) {Q : ℕ} (hQ : 0 < Q)
    (hA : ∀ i ∈ S, 0 ≤ A i ∧ A i ≤ (a i : ℝ) / Q)
    (hB : ∀ i ∈ S, 0 ≤ B i ∧ B i ≤ (b i : ℝ) / Q) :
    (∑ i ∈ S, A i * B i) ≤ ((ceilDiv (∑ i ∈ S, a i * b i) Q : ℕ) : ℝ) / Q := by
  let v := ∑ i ∈ S, a i * b i
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hceil : (v : ℝ) ≤ (Q : ℝ) * (ceilDiv v Q : ℝ) := by
    exact_mod_cast le_mul_ceilDiv v Q hQ
  have hround : (v : ℝ) / Q ≤ (ceilDiv v Q : ℝ) := by
    apply (div_le_iff₀ hQ').mpr
    rwa [mul_comm]
  calc
    _ ≤ ∑ i ∈ S, ((a i : ℝ) / Q) * ((b i : ℝ) / Q) :=
      sum_le_sum fun i hi =>
        mul_le_mul (hA i hi).2 (hB i hi).2 (hB i hi).1 (by positivity)
    _ = (v : ℝ) / Q / Q := by
      unfold v
      simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Nat.cast_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right hround hQ'.le

/-- Convolution coefficient for a polynomial indexed from degree zero. -/
def convolution {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

def scaledConvolution (Q : ℕ) (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ceilDiv (convolution f g n) Q

noncomputable def exactFold : List (ℕ → ℝ) → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | f :: fs => convolution f (exactFold fs)

def upperFold (Q : ℕ) : List (ℕ → ℕ) → ℕ → ℕ
  | [] => fun n => if n = 0 then Q else 0
  | a :: as => scaledConvolution Q a (upperFold Q as)

/-- Rounding upward after every convolution still encloses the exact
polynomial coefficients. This is independent of the number of factors
or the common denominator Q. -/
theorem upper_fold_encloses {Q : ℕ} (hQ : 0 < Q)
    {fs : List (ℕ → ℝ)} {as : List (ℕ → ℕ)}
    (h : List.Forall₂ (fun f a => ∀ n, 0 ≤ f n ∧ f n ≤ (a n : ℝ) / Q) fs as) :
    ∀ n, 0 ≤ exactFold fs n ∧ exactFold fs n ≤ (upperFold Q as n : ℝ) / Q := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  induction h with
  | nil =>
    intro n
    classical
    by_cases hn : n = 0
    · simp [exactFold, upperFold, hn, hQ']
    · simp [exactFold, upperFold, hn]
  | @cons f a fs as hhead _ ih =>
    intro n
    constructor
    · unfold exactFold convolution
      exact sum_nonneg fun i _ => mul_nonneg (hhead i).1 (ih (n - i)).1
    · exact upper_convolution_step (range (n + 1)) f (fun i => exactFold fs (n - i))
        a (fun i => upperFold Q as (n - i)) hQ (fun i _ => hhead i) (fun i _ => ih (n - i))

/-- Removing array entries beyond the largest needed degree has no
effect on any coefficient at or below that degree. -/
theorem convolution_eq_of_agree_through {R : Type*} [Semiring R]
    {f g f' g' : ℕ → R} {K n : ℕ} (hn : n ≤ K)
    (hf : ∀ i ≤ K, f i = f' i) (hg : ∀ i ≤ K, g i = g' i) :
    convolution f g n = convolution f' g' n := by
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n + 1 := mem_range.mp hi
  rw [hf i (by omega), hg (n - i) (by omega)]

/-- The pointwise reciprocal-integrand upper bound on a grid cell.
All lower endpoints are a_i/M with a_i positive. -/
theorem reciprocal_cell_upper {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (a : ι → ℕ) {M : ℕ} (hM : 0 < M)
    (ha : ∀ i ∈ S, 0 < a i) (hx : ∀ i ∈ S, (a i : ℝ) / M ≤ x i) :
    (∏ i ∈ S, 1 / x i) ≤ ∏ i ∈ S, (M : ℝ) / a i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlo (i : ι) (hi : i ∈ S) : (0 : ℝ) < (a i : ℝ) / M :=
    div_pos (by exact_mod_cast ha i hi) hM'
  apply Finset.prod_le_prod
  · exact fun i hi => one_div_nonneg.mpr ((hlo i hi).le.trans (hx i hi))
  · intro i hi
    simpa only [one_div_div] using one_div_le_one_div_of_le (hlo i hi) (hx i hi)

end Goldbach1745928.DirectedConvolution
