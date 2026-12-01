import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open Finset Polynomial
open scoped Classical

namespace Goldbach1745928.CorrectionGeometry

/-- A band polynomial with one monomial for each allowed grid index. -/
noncomputable def bandPolynomial (S : Finset ℕ) : ℝ[X] :=
  ∑ i ∈ S, Polynomial.monomial i (1 / (i : ℝ))

private theorem prod_monomial_mass {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (w : ι → ℝ) :
    (∏ i ∈ s, Polynomial.monomial (a i) (w i)) =
      Polynomial.monomial (∑ i ∈ s, a i) (∏ i ∈ s, w i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, Polynomial.monomial_mul_monomial]

/-- A coefficient of the band-polynomial product sums exactly the
reciprocal-index weights of labelled cell assignments of that degree. -/
theorem band_product_coefficient {ι : Type*} [Fintype ι] (S : ι → Finset ℕ) (k : ℕ) :
    (∏ i, bandPolynomial (S i)).coeff k =
      ∑ a ∈ (Fintype.piFinset S).filter (fun a => (∑ i, a i) = k),
        ∏ i, (1 / (a i : ℝ)) := by
  classical
  unfold bandPolynomial
  rw [Finset.prod_univ_sum, Finset.sum_filter, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_monomial_mass, Polynomial.coeff_monomial]

def assignmentDegree {ι : Type*} [Fintype ι] (ab : (ι → ℕ) × ℕ) : ℕ :=
  (∑ i, ab.1 i) + ab.2

noncomputable def assignmentReciprocals {ι : Type*} [Fintype ι] (ab : (ι → ℕ) × ℕ) : ℝ :=
  (∏ i, 1 / (ab.1 i : ℝ)) * (1 / (ab.2 : ℝ))

/-- Including the dependent last coordinate amounts to multiplying
the product of independent-coordinate polynomials by one more band. -/
theorem band_product_with_last_coefficient {ι : Type*} [Fintype ι]
    (S : ι → Finset ℕ) (T : Finset ℕ) (k : ℕ) :
    ((∏ i, bandPolynomial (S i)) * bandPolynomial T).coeff k =
      ∑ ab ∈ Fintype.piFinset S ×ˢ T,
        if assignmentDegree ab = k then assignmentReciprocals ab else 0 := by
  classical
  have he :
      (∏ i, bandPolynomial (S i)) =
        ∑ a ∈ Fintype.piFinset S,
          Polynomial.monomial (∑ i, a i) (∏ i, (1 / (a i : ℝ))) := by
    unfold bandPolynomial
    rw [Finset.prod_univ_sum]
    exact sum_congr rfl fun _ _ => prod_monomial_mass .. 
  rw [he, bandPolynomial, sum_mul]
  simp only [Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_monomial, Finset.sum_product, assignmentDegree, assignmentReciprocals]

end Goldbach1745928.CorrectionGeometry
