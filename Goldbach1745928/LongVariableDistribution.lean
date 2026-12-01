import Goldbach1745928.TwoIntervalCounting
import Goldbach1745928.RectangleSummation

open Finset
open scoped Classical

namespace Goldbach1745928.FourierCompletion

/-- The congruence-minus-coprime-mean summand for two integer variables. -/
noncomputable def pairError (q a x y : ℕ) : ℝ :=
  (if x * y ≡ a [MOD q] then 1 else 0) -
    (if (x * y).Coprime q then 1 / (q.totient : ℝ) else 0)

/-- The completed Fourier discrepancy on interval multiplicities is
the actual unweighted signed sum over the two integer intervals. -/
theorem interval_pairError_eq {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (A B L M : ℕ) :
    ((∑ i ∈ range L, ∑ j ∈ range M, pairError q a (A + i) (B + j) : ℝ) : ℂ) =
      intervalDiscrepancy q (ZMod.unitOfCoprime a ha) A B L M := by
  let P := (range L ×ˢ range M).filter (fun ij => (A + ij.1) * (B + ij.2) ≡ a [MOD q])
  let X := (range L).filter (fun i => (A + i).Coprime q)
  let Y := (range M).filter (fun j => (B + j).Coprime q)
  have hP : (∑ i ∈ range L, ∑ j ∈ range M,
      (if (A + i) * (B + j) ≡ a [MOD q] then (1 : ℝ) else 0)) = (P.card : ℝ) := by
    calc
      _ = ∑ ij ∈ range L ×ˢ range M,
          if (A + ij.1) * (B + ij.2) ≡ a [MOD q] then (1 : ℝ) else 0 := by
        rw [sum_product]
      _ = _ := by rw [← sum_filter]; simp [P]
  have hset :
      (range L ×ˢ range M).filter (fun ij => ((A + ij.1) * (B + ij.2)).Coprime q) =
        X ×ˢ Y := by
    ext ij
    simp only [X, Y, mem_filter, mem_product, Nat.coprime_mul_iff_left]
    tauto
  have hmean : (∑ i ∈ range L, ∑ j ∈ range M,
      (if ((A + i) * (B + j)).Coprime q then 1 / (q.totient : ℝ) else 0)) =
        (X.card : ℝ) * (Y.card : ℝ) / q.totient := by
    calc
      _ = ∑ ij ∈ range L ×ˢ range M,
          if ((A + ij.1) * (B + ij.2)).Coprime q then 1 / (q.totient : ℝ) else 0 := by
        rw [sum_product]
      _ = _ := by rw [← sum_filter, hset]; simp [div_eq_mul_inv, mul_assoc]
  have hcount := intervalDiscrepancy_eq_count (ZMod.unitOfCoprime a ha) (A : ℤ) (B : ℤ) L M
  dsimp only at hcount
  simp only [Int.cast_natCast, ← Nat.cast_add, ← Nat.cast_mul, ZMod.coe_unitOfCoprime,
    ZMod.natCast_eq_natCast_iff, ZMod.isUnit_iff_coprime] at hcount
  simp only [pairError, Finset.sum_sub_distrib, hP, hmean, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  simpa only [P, X, Y, Nat.cast_mul] using hcount.symm

/-- Uniform square-root bound for the two actual integer intervals. -/
theorem unweighted_long_intervals {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q a A B L M : ℕ), 0 < q → a.Coprime q →
      |∑ i ∈ range L, ∑ j ∈ range M, pairError q a (A + i) (B + j)| ≤
        C * (q : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, h⟩ := intervalDiscrepancy_sqroot_bound hε
  refine ⟨C, hC, ?_⟩
  intro q a A B L M hq ha
  have : NeZero q := ⟨hq.ne'⟩
  have hh := h q inferInstance (ZMod.unitOfCoprime a ha) (A : ℤ) (B : ℤ) L M
  rw [← interval_pairError_eq ha A B L M, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

/-- The same bound with nonnegative monotone weights in the two slots.
Setting either weight to one or to the logarithm gives the cases used
in V6's no-medium slot argument. -/
theorem weighted_long_intervals {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q a A B L M : ℕ), 0 < q → a.Coprime q →
      ∀ w v : ℕ → ℝ, Monotone w → Monotone v → 0 ≤ w 0 → 0 ≤ v 0 →
        |∑ i ∈ range L, ∑ j ∈ range M, w i * (v j * pairError q a (A + i) (B + j))| ≤
          C * (q : ℝ) ^ (1 / 2 + ε) * w L * v M := by
  obtain ⟨C, hC, h⟩ := unweighted_long_intervals hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro q a A B L M hq ha w v hw hv hw₀ hv₀
  have hp : 0 ≤ C * (q : ℝ) ^ (1 / 2 + ε) := by positivity
  calc
    _ ≤ 4 * (C * (q : ℝ) ^ (1 / 2 + ε)) * w L * v M :=
      RectangleSummation.weighted_rectangle_abs_le
        (fun i j => pairError q a (A + i) (B + j)) w v L M hp hw hv hw₀ hv₀
        (fun k _ l _ => h q a A B k l hq ha)
    _ = _ := by ring

/-- Summing the completed interval estimate across bounded moduli.
The primitive residue may be chosen separately at each modulus. -/
theorem weighted_long_modulus_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (D A B L M : ℕ), 0 < D →
      ∀ (Q : Finset ℕ), Q ⊆ Icc 1 D → ∀ (c : ℕ → ℝ) (a : ℕ → ℕ),
        (∀ q ∈ Q, |c q| ≤ 1) → (∀ q ∈ Q, (a q).Coprime q) →
        ∀ w v : ℕ → ℝ, Monotone w → Monotone v → 0 ≤ w 0 → 0 ≤ v 0 →
          |∑ q ∈ Q, c q *
            (∑ i ∈ range L, ∑ j ∈ range M, w i * (v j * pairError q (a q) (A + i) (B + j)))| ≤
          C * (D : ℝ) ^ (3 / 2 + ε) * w L * v M := by
  obtain ⟨C, hC, h⟩ := weighted_long_intervals hε
  refine ⟨C, hC, ?_⟩
  intro D A B L M hD Q hQ c a hc ha w v hw hv hw₀ hv₀
  let row (q : ℕ) : ℝ :=
    ∑ i ∈ range L, ∑ j ∈ range M, w i * (v j * pairError q (a q) (A + i) (B + j))
  have hwL : 0 ≤ w L := hw₀.trans (hw (Nat.zero_le _))
  have hvM : 0 ≤ v M := hv₀.trans (hv (Nat.zero_le _))
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hcard : (Q.card : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (card_le_card hQ).trans_eq (by simp : (Icc 1 D).card = D)
  change |∑ q ∈ Q, c q * row q| ≤ C * (D : ℝ) ^ (3 / 2 + ε) * w L * v M
  calc
    _ ≤ ∑ q ∈ Q, |c q * row q| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _q ∈ Q, C * (D : ℝ) ^ (1 / 2 + ε) * w L * v M := by
      refine sum_le_sum fun q hq => ?_
      have hq' := mem_Icc.mp (hQ hq)
      have hqp : 0 < q := hq'.1
      rw [abs_mul]
      calc
        _ ≤ |row q| := mul_le_of_le_one_left (abs_nonneg _) (hc q hq)
        _ ≤ C * (q : ℝ) ^ (1 / 2 + ε) * w L * v M :=
          h q (a q) A B L M hqp (ha q hq) w v hw hv hw₀ hv₀
        _ ≤ _ := by
          have hqD : (q : ℝ) ≤ D := by exact_mod_cast hq'.2
          have hp := Real.rpow_le_rpow (Nat.cast_nonneg q) hqD (by positivity : 0 ≤ 1 / 2 + ε)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hwL) hvM
    _ = (Q.card : ℝ) * (C * (D : ℝ) ^ (1 / 2 + ε) * w L * v M) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * (C * (D : ℝ) ^ (1 / 2 + ε) * w L * v M) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      have he : (D : ℝ) * (D : ℝ) ^ (1 / 2 + ε) = (D : ℝ) ^ (3 / 2 + ε) := by
        calc
          _ = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (1 / 2 + ε) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hD', show (1 : ℝ) + (1 / 2 + ε) = 3 / 2 + ε by ring]
      rw [show (D : ℝ) * (C * (D : ℝ) ^ (1 / 2 + ε) * w L * v M) =
        C * ((D : ℝ) * (D : ℝ) ^ (1 / 2 + ε)) * w L * v M by ring, he]

end Goldbach1745928.FourierCompletion
