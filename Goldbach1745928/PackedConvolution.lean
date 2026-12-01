import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
import Goldbach1745928.DirectedConvolution

open Finset Polynomial

namespace Goldbach1745928.DirectedConvolution

/-- Little-endian packing into a single natural number. -/
def pack {n : ℕ} (base : ℕ) (a : Fin n → ℕ) : ℕ := Nat.ofDigits base (List.ofFn a)

def unpackDigit (base x i : ℕ) : ℕ := x / base ^ i % base

private theorem ofDigits_ofFn {n : ℕ} (base : ℕ) (a : Fin n → ℕ) :
    Nat.ofDigits base (List.ofFn a) = ∑ i : Fin n, a i * base ^ (i : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

theorem pack_eq_eval {n : ℕ} (base : ℕ) (a : Fin n → ℕ) :
    pack base a = (Polynomial.ofFn n a).eval base := by
  rw [pack, ofDigits_ofFn, Polynomial.ofFn_eq_sum_monomial]
  change (∑ i : Fin n, a i * base ^ (i : ℕ)) =
    (Polynomial.evalRingHom base) (∑ i : Fin n, Polynomial.monomial i (a i))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp)

private theorem eval_eq_ofDigits_coeff {p : ℕ[X]} {N : ℕ} (hdeg : p.natDegree < N) (base : ℕ) :
    p.eval base = Nat.ofDigits base (List.ofFn (fun i : Fin N => p.coeff i)) := by
  rw [ofDigits_ofFn, Polynomial.eval_eq_sum_range' hdeg]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * base ^ i) N).symm

private theorem unpack_ofDigits {base : ℕ} (hb : 0 < base)
    (digits : List ℕ) (hsmall : ∀ x ∈ digits, x < base) {i : ℕ} (hi : i < digits.length) :
    unpackDigit base (Nat.ofDigits base digits) i = digits[i] := by
  unfold unpackDigit
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i hb digits hsmall,
    List.drop_eq_getElem_cons hi, Nat.ofDigits, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]
  change digits[i] % base = digits[i]
  exact Nat.mod_eq_of_lt (hsmall _ (List.getElem_mem hi))

theorem coefficient_le_evaluation_one (p : ℕ[X]) (i : ℕ) :
    p.coeff i ≤ p.eval 1 := by
  let N := max p.natDegree i + 1
  have hdeg : p.natDegree < N := Nat.lt_succ_of_le (le_max_left ..)
  have hi : i < N := Nat.lt_succ_of_le (le_max_right ..)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp only [one_pow, mul_one]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (p.coeff j)) (mem_range.mpr hi)

/-- Decode a coefficient of any nonnegative-coefficient polynomial,
using its total coefficient mass as a certificate against carries. -/
theorem unpack_evaluated_polynomial {base : ℕ} (p : ℕ[X]) (hbase : p.eval 1 < base) (i : ℕ) :
    unpackDigit base (p.eval base) i = p.coeff i := by
  let N := max p.natDegree i + 1
  let digits := List.ofFn (fun j : Fin N => p.coeff j)
  have hdeg : p.natDegree < N := Nat.lt_succ_of_le (le_max_left ..)
  have hi : i < N := Nat.lt_succ_of_le (le_max_right ..)
  have hi' : i < digits.length := List.length_ofFn.symm ▸ hi
  have hsmall : ∀ d ∈ digits, d < base := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact (coefficient_le_evaluation_one p j).trans_lt hbase
  have hb : 0 < base := (Nat.zero_le _).trans_lt hbase
  calc
    _ = unpackDigit base (Nat.ofDigits base digits) i := by rw [eval_eq_ofDigits_coeff hdeg]
    _ = digits[i] := unpack_ofDigits hb digits hsmall hi'
    _ = p.coeff i := by simp only [digits, List.getElem_ofFn]

/-- A conservative no-carry budget for all coefficients of a product.
The proof uses the positive coefficient sum, which is evaluation at one. -/
theorem product_coefficient_le_total {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → ℕ) (b : Fin m → ℕ) (i : ℕ) :
    ((Polynomial.ofFn n a) * (Polynomial.ofFn m b)).coeff i ≤
      (∑ k : Fin n, a k) * (∑ k : Fin m, b k) := by
  let p := (Polynomial.ofFn n a) * (Polynomial.ofFn m b)
  have hdeg : p.natDegree < n + m := by
    have ha := Polynomial.ofFn_natDegree_lt hn a
    have hb := Polynomial.ofFn_natDegree_lt hm b
    have hab : p.natDegree ≤ (Polynomial.ofFn n a).natDegree + (Polynomial.ofFn m b).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have ht : p.eval 1 = (∑ k : Fin n, a k) * (∑ k : Fin m, b k) := by
    dsimp [p]
    rw [Polynomial.eval_mul, ← pack_eq_eval, ← pack_eq_eval]
    simp [pack, ofDigits_ofFn]
  by_cases hi : i < n + m
  · rw [← ht, Polynomial.eval_eq_sum_range' hdeg]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (p.coeff k)) (mem_range.mpr hi)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (le_of_not_gt hi))]
    exact Nat.zero_le _

/-- Kronecker substitution without carries. One kernel-computable
integer multiplication gives the exact convolution coefficients.
The checked budget works for all output indices at once. -/
theorem packed_product_coefficient {n m base : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (hbase : (∑ k : Fin n, a k) * (∑ k : Fin m, b k) < base)
    {i : ℕ} (hi : i < n + m) :
    unpackDigit base (pack base a * pack base b) i =
      ((Polynomial.ofFn n a) * (Polynomial.ofFn m b)).coeff i := by
  let p := (Polynomial.ofFn n a) * (Polynomial.ofFn m b)
  let digits := List.ofFn (fun j : Fin (n + m) => p.coeff j)
  have hdeg : p.natDegree < n + m := by
    have ha := Polynomial.ofFn_natDegree_lt hn a
    have hb := Polynomial.ofFn_natDegree_lt hm b
    have hab : p.natDegree ≤ (Polynomial.ofFn n a).natDegree + (Polynomial.ofFn m b).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hsmall : ∀ d ∈ digits, d < base := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact (product_coefficient_le_total hn hm a b j).trans_lt hbase
  have heval : pack base a * pack base b = Nat.ofDigits base digits := by
    rw [pack_eq_eval, pack_eq_eval, ← Polynomial.eval_mul]
    exact eval_eq_ofDigits_coeff hdeg _
  rw [heval]
  have hi' : i < digits.length := List.length_ofFn.symm ▸ hi
  have hb : 0 < base := (Nat.zero_le _).trans_lt hbase
  rw [unpack_ofDigits hb digits hsmall hi']
  simp [digits, p]

/-- Decode a prefix by one division per digit rather than a new
division by a large power for every coefficient. -/
def unpackPrefix (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => x % base :: unpackPrefix base n (x / base)

theorem unpackPrefix_get {base n x i : ℕ} (hi : i < n) :
    (unpackPrefix base n x)[i]? = some (unpackDigit base x i) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unpackPrefix, unpackDigit]
    | succ i =>
      simp only [unpackPrefix, List.getElem?_cons_succ, ih (Nat.lt_of_succ_lt_succ hi)]
      simp only [unpackDigit, Nat.div_div_eq_div_mul, Nat.pow_succ']

def zeroPad {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n then a ⟨i, hi⟩ else 0

theorem ofFn_coeff_eq_zeroPad {n i : ℕ} (a : Fin n → ℕ) :
    (Polynomial.ofFn n a).coeff i = zeroPad a i := by
  by_cases hi : i < n
  · simp [zeroPad, hi]
  · simpa [zeroPad, hi] using Polynomial.ofFn_coeff_eq_zero_of_ge a (le_of_not_gt hi)

/-- The executable packed multiplication computes the same convolution
as the finite sum used in the directed-enclosure proof. -/
theorem packed_prefix_get_convolution {n m base count i : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → ℕ) (b : Fin m → ℕ)
    (hbase : (∑ k : Fin n, a k) * (∑ k : Fin m, b k) < base)
    (hi : i < count) (hdegree : i < n + m) :
    (unpackPrefix base count (pack base a * pack base b))[i]? =
      some (convolution (zeroPad a) (zeroPad b) i) := by
  rw [unpackPrefix_get hi, packed_product_coefficient hn hm a b hbase hdegree,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ofFn_coeff_eq_zeroPad, convolution]

end Goldbach1745928.DirectedConvolution
