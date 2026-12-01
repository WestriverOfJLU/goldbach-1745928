import Goldbach1745928.FourierCompletion

open Finset
open scoped Classical

namespace Goldbach1745928.FourierCompletion

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private noncomputable def unitsAsSubtype (q : ℕ) : (ZMod q)ˣ ≃ {u : ZMod q // IsUnit u} where
  toFun u := ⟨u, u.isUnit⟩
  invFun u := u.2.unit
  left_inv u := Units.ext u.isUnit.unit_spec
  right_inv u := Subtype.ext u.2.unit_spec

private theorem sum_units_eq_ite {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, F u) = ∑ u : ZMod q, if IsUnit u then F u else 0 := by
  calc
    _ = ∑ u : {u : ZMod q // IsUnit u}, F u := Fintype.sum_equiv (unitsAsSubtype q) _ _ fun _ => rfl
    _ = _ := by
      have hu : (univ : Finset {u : ZMod q // IsUnit u}) =
          (univ : Finset (ZMod q)).subtype IsUnit := by ext u; simp
      rw [hu, Finset.sum_subtype_eq_sum_filter, sum_filter]

/-- The character kernel used in the completed discrepancy is exactly
the complete Kloosterman sum to which the imported Weil bound applies. -/
theorem unitKernel_eq_complete {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (j k : ZMod q) :
    unitKernel q a j k = completeKloosterman q j
      (↑((a : ZMod q).val * k.val) : ℤ) := by
  rw [completeKloosterman_eq, ← sum_units_eq_ite]
  unfold unitKernel
  have hcast : ((↑((a : ZMod q).val * k.val) : ℤ) : ZMod q) = (a : ZMod q) * k := by
    simp [Int.cast_mul, Nat.cast_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [hcast, Units.val_mul, ZMod.inv_coe_unit]
  congr 1
  ring

theorem unitKernel_norm_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (j k : ZMod q) :
    ‖unitKernel q a j k‖ ≤ (q.divisors.card : ℝ) *
      Real.sqrt (q.gcd (j.val.gcd k.val)) * Real.sqrt q := by
  rw [unitKernel_eq_complete]
  have ha : (a : ZMod q).val.Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [ZMod.natCast_zmod_val] using a.isUnit
  exact shifted_weil j (a : ZMod q).val k.val ha

theorem ramanujan_norm_le {q : ℕ} [NeZero q] (j : ZMod q) :
    ‖ramanujan q j‖ ≤ (q.divisors.card : ℝ) * Real.sqrt (q.gcd j.val) * Real.sqrt q := by
  simpa only [unitKernel_right_zero, ZMod.val_zero, Nat.gcd_zero_right] using
    unitKernel_norm_le (1 : (ZMod q)ˣ) j 0

private theorem sqrt_gcd_pair_le {q : ℕ} (hq : 0 < q) (j k : ℕ) :
    Real.sqrt (q.gcd (j.gcd k)) ≤ Real.sqrt (q.gcd j) * Real.sqrt (q.gcd k) := by
  have hd : q.gcd (j.gcd k) ∣ q.gcd j :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left j hq) hd
  have hle' : q.gcd (j.gcd k) ≤ q.gcd j * q.gcd k :=
    hle.trans (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left k hq))
  have hs : Real.sqrt (q.gcd (j.gcd k)) ≤ Real.sqrt ((q.gcd j : ℝ) * q.gcd k) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hle')
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _)] using hs

/-- The completed kernel after coprime-mean subtraction. Both terms are
dominated by a coefficient times the same separate gcd weights. -/
theorem centeredKernel_norm_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (j k : ZMod q) :
    ‖unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ)‖ ≤
      ((q.divisors.card : ℝ) * Real.sqrt q +
        (q.divisors.card : ℝ) ^ 2 * q / q.totient) *
      Real.sqrt (q.gcd j.val) * Real.sqrt (q.gcd k.val) := by
  let τ : ℝ := q.divisors.card
  let J := Real.sqrt (q.gcd j.val : ℝ)
  let K := Real.sqrt (q.gcd k.val : ℝ)
  let Q := Real.sqrt (q : ℝ)
  let E := (q.totient : ℝ)
  have hkbound : ‖unitKernel q a j k‖ ≤ (τ * Q) * J * K := by
    calc
      _ ≤ τ * Real.sqrt (q.gcd (j.val.gcd k.val)) * Q := unitKernel_norm_le a j k
      _ ≤ τ * (J * K) * Q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sqrt_gcd_pair_le (NeZero.pos q) j.val k.val) (by positivity))
          (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hmbound : ‖ramanujan q j * ramanujan q k / (q.totient : ℂ)‖ ≤
      (τ ^ 2 * (q : ℝ) / E) * J * K := by
    rw [norm_div, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((τ * J * Q) * (τ * K * Q)) / E :=
        div_le_div_of_nonneg_right
          (mul_le_mul (ramanujan_norm_le j) (ramanujan_norm_le k)
            (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
      _ = (τ ^ 2 * (Q * Q) / E) * J * K := by ring
      _ = _ := by rw [show Q * Q = (q : ℝ) from Real.mul_self_sqrt (Nat.cast_nonneg q)]
  calc
    _ ≤ ‖unitKernel q a j k‖ + ‖ramanujan q j * ramanujan q k / (q.totient : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ (τ * Q) * J * K + (τ ^ 2 * (q : ℝ) / E) * J * K := add_le_add hkbound hmbound
    _ = _ := by dsimp [τ, Q, E, J, K]; ring

/-- The coprime-mean subtraction exactly erases both zero axes before
any absolute values are taken. -/
theorem completed_discrepancy_nonzero {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (f g : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f (u : ZMod q) * g (↑(a * u⁻¹) : ZMod q)) -
      (∑ u : (ZMod q)ˣ, f (u : ZMod q)) * (∑ u : (ZMod q)ˣ, g (u : ZMod q)) / (q.totient : ℂ) =
    ∑ j ∈ (univ : Finset (ZMod q)).erase 0, ∑ k ∈ (univ : Finset (ZMod q)).erase 0,
      fourierCoeff q f j * fourierCoeff q g k *
        (unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ)) := by
  rw [completed_discrepancy]
  let G (j k : ZMod q) := fourierCoeff q f j * fourierCoeff q g k *
    (unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ))
  let F : Finset (ZMod q) := univ.erase 0
  change (∑ j, ∑ k, G j k) = ∑ j ∈ F, ∑ k ∈ F, G j k
  have hsub : F ⊆ univ := erase_subset ..
  have hzero (j : ZMod q) (hj : j ∉ F) : j = 0 := by simpa [F] using hj
  calc
    _ = ∑ j ∈ F, ∑ k, G j k := by
      symm
      refine sum_subset hsub fun j _ hj => ?_
      have hz := hzero j hj
      subst j
      simp only [G, axes_cancel a 0 _ (Or.inl rfl), mul_zero, sum_const_zero]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      symm
      refine sum_subset hsub fun k _ hk => ?_
      have hz := hzero k hk
      subst k
      simp only [G, axes_cancel a _ 0 (Or.inr rfl), mul_zero]

/-- An L1 bound for the completed discrepancy in terms of its two
normalized Fourier spectra, keeping exactly the gcd weights. -/
theorem completed_discrepancy_norm_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ)
    (f g : ZMod q → ℂ) :
    ‖(∑ u : (ZMod q)ˣ, f (u : ZMod q) * g (↑(a * u⁻¹) : ZMod q)) -
      (∑ u : (ZMod q)ˣ, f (u : ZMod q)) * (∑ u : (ZMod q)ˣ, g (u : ZMod q)) / (q.totient : ℂ)‖ ≤
    ((q.divisors.card : ℝ) * Real.sqrt q + (q.divisors.card : ℝ) ^ 2 * q / q.totient) *
      (∑ j ∈ (univ : Finset (ZMod q)).erase 0, ‖fourierCoeff q f j‖ * Real.sqrt (q.gcd j.val)) *
        (∑ k ∈ (univ : Finset (ZMod q)).erase 0, ‖fourierCoeff q g k‖ * Real.sqrt (q.gcd k.val)) := by
  rw [completed_discrepancy_nonzero]
  let C : ℝ := (q.divisors.card : ℝ) * Real.sqrt q + (q.divisors.card : ℝ) ^ 2 * q / q.totient
  let F : Finset (ZMod q) := univ.erase 0
  let w (h : ZMod q → ℂ) (k : ZMod q) := ‖fourierCoeff q h k‖ * Real.sqrt (q.gcd k.val)
  let P (j k : ZMod q) := fourierCoeff q f j * fourierCoeff q g k *
    (unitKernel q a j k - ramanujan q j * ramanujan q k / (q.totient : ℂ))
  change ‖∑ j ∈ F, ∑ k ∈ F, P j k‖ ≤ C * (∑ j ∈ F, w f j) * ∑ k ∈ F, w g k
  calc
    _ ≤ ∑ j ∈ F, ‖∑ k ∈ F, P j k‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ F, ∑ k ∈ F, C * w f j * w g k := by
      refine sum_le_sum fun j _ => (norm_sum_le ..).trans (sum_le_sum fun k _ => ?_)
      calc
        _ ≤ (‖fourierCoeff q f j‖ * ‖fourierCoeff q g k‖) *
              (C * Real.sqrt (q.gcd j.val) * Real.sqrt (q.gcd k.val)) := by
          dsimp [P]
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (centeredKernel_norm_le a j k) (by positivity)
        _ = _ := by dsimp [w]; ring
    _ = _ := by
      simp only [← mul_sum]
      rw [← sum_mul, ← mul_sum]

end Goldbach1745928.FourierCompletion
