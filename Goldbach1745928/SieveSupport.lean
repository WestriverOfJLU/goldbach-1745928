import Goldbach1745928.ModulusFactorization
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace Goldbach1745928.ModulusFactorization

/-- A residual Rosser support tests alternate cubic prefixes.
The Boolean argument says whether the first remaining index is tested. -/
def CubeTests {α : Type*} (weight : α → ℝ) : Bool → ℝ → List α → Prop
  | _, _, [] => True
  | test, cap, x :: xs =>
    (test = true → 3 * weight x ≤ cap) ∧ CubeTests weight (!test) (cap - weight x) xs

/-- At an untested position the preceding cube controls the square,
using the decreasing order of the prime exponents. -/
theorem squareTests_of_cubeTests {α : Type*} (weight : α → ℝ)
    (xs : List α) (cap : ℝ) (test : Bool)
    (hdecr : xs.Pairwise (fun x y => weight y ≤ weight x))
    (hnonneg : ∀ x ∈ xs, 0 ≤ weight x) (hcube : CubeTests weight test cap xs)
    (hfirst : ∀ x tl, xs = x :: tl → test = false → 2 * weight x ≤ cap) :
    SquareTests weight cap xs := by
  induction xs generalizing test cap with
  | nil => trivial
  | cons x xs ih =>
    rcases hcube with ⟨hhere, htail⟩
    rcases List.pairwise_cons.mp hdecr with ⟨hhead, hdecr'⟩
    refine ⟨?_, ih (cap - weight x) (!test) hdecr'
      (fun y hy => hnonneg y (List.mem_cons_of_mem _ hy)) htail ?_⟩
    · cases ht : test with
      | true => linarith only [hhere ht, hnonneg x (by simp)]
      | false => exact hfirst x xs rfl ht
    · intro y ys hy htest
      have ht : test = true := by cases test <;> simp_all
      have hxy : weight y ≤ weight x := hhead y (by simp [hy])
      linarith only [hhere ht, hxy]

theorem squareTests_append {α : Type*} (weight : α → ℝ) (cap : ℝ) (marks residual : List α)
    (hmark : SquareTests weight cap marks)
    (hres : SquareTests weight (cap - (marks.map weight).sum) residual) :
    SquareTests weight cap (marks ++ residual) := by
  induction marks generalizing cap with
  | nil => simpa using hres
  | cons x xs ih =>
    rcases hmark with ⟨hx, hxs⟩
    refine ⟨hx, ih (cap - weight x) hxs ?_⟩
    simpa only [List.map_cons, List.sum_cons, sub_sub] using hres

end Goldbach1745928.ModulusFactorization

namespace Goldbach1745928.Restoration

/-- The sign-aware change made when restoring the small-prime sieve. -/
noncomputable def upperTerm (weight lower upper : ℝ) : ℝ :=
  if 0 ≤ weight then weight * upper else weight * lower

noncomputable def lowerTerm (weight lower upper : ℝ) : ℝ :=
  if 0 ≤ weight then weight * lower else weight * upper

theorem restored_term_bounds {weight lower actual upper : ℝ}
    (hl : lower ≤ actual) (hu : actual ≤ upper) :
    lowerTerm weight lower upper ≤ weight * actual ∧
      weight * actual ≤ upperTerm weight lower upper := by
  unfold lowerTerm upperTerm
  split_ifs with hw
  · exact ⟨mul_le_mul_of_nonneg_left hl hw, mul_le_mul_of_nonneg_left hu hw⟩
  · exact ⟨mul_le_mul_of_nonpos_left hu (le_of_not_ge hw),
      mul_le_mul_of_nonpos_left hl (le_of_not_ge hw)⟩

/-- The finite pointwise sandwich in V6's restoration lemma, allowing
terms with different signs and different small-prime bounds. -/
theorem restored_sum_bounds {α : Type*} (s : Finset α) (weight lower actual upper : α → ℝ)
    (hl : ∀ x ∈ s, lower x ≤ actual x) (hu : ∀ x ∈ s, actual x ≤ upper x) :
    (∑ x ∈ s, lowerTerm (weight x) (lower x) (upper x)) ≤
      (∑ x ∈ s, weight x * actual x) ∧
    (∑ x ∈ s, weight x * actual x) ≤ (∑ x ∈ s, upperTerm (weight x) (lower x) (upper x)) := by
  exact ⟨sum_le_sum fun x hx => (restored_term_bounds (hl x hx) (hu x hx)).1,
    sum_le_sum fun x hx => (restored_term_bounds (hl x hx) (hu x hx)).2⟩

end Goldbach1745928.Restoration
