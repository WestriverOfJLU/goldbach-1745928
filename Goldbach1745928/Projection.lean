import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Goldbach1745928

namespace Projection

/-- Descend through an ordered list of choices, testing each selected prefix.
`accept` is the test when the most recent factor is included. -/
noncomputable def admittedMass (accept : List ℕ → Bool) (g : ℕ → ℝ) (selected : List ℕ) :
    List ℕ → ℝ
  | [] => if accept selected then 1 else 0
  | p :: ps => if accept selected then
      admittedMass accept g selected ps - g p * admittedMass accept g (selected ++ [p]) ps
    else 0

noncomputable def fullMass (g : ℕ → ℝ) (choices : List ℕ) : ℝ :=
  (choices.map (fun p => 1 - g p)).prod

/-- Once a selected prefix fails, sum its unrestricted suffix and stop descending
that branch. The coefficient of each included prime is `-g p`. -/
noncomputable def excludedMass (accept : List ℕ → Bool) (g : ℕ → ℝ) (selected : List ℕ) :
    List ℕ → ℝ
  | [] => if accept selected then 0 else 1
  | p :: ps => if accept selected then
      excludedMass accept g selected ps - g p * excludedMass accept g (selected ++ [p]) ps
    else fullMass g (p :: ps)

theorem first_excluded_identity (accept : List ℕ → Bool) (g : ℕ → ℝ) (selected choices : List ℕ) :
    admittedMass accept g selected choices + excludedMass accept g selected choices = fullMass g choices := by
  induction choices generalizing selected with
  | nil => simp [admittedMass, excludedMass, fullMass]; split <;> simp
  | cons p ps ih =>
    simp only [admittedMass, excludedMass]
    split_ifs
    · rw [show fullMass g (p :: ps) = (1 - g p) * fullMass g ps by simp [fullMass]]
      calc _ = (admittedMass accept g selected ps + excludedMass accept g selected ps) -
            g p * (admittedMass accept g (selected ++ [p]) ps + excludedMass accept g (selected ++ [p]) ps) := by ring
        _ = _ := by rw [ih selected, ih (selected ++ [p])]; ring
    · simp

private theorem fullMass_nonneg {g : ℕ → ℝ} (hg : ∀ p, g p ≤ 1) (ps : List ℕ) :
    0 ≤ fullMass g ps := by
  induction ps with
  | nil => simp [fullMass]
  | cons p ps ih =>
    simpa [fullMass] using mul_nonneg (sub_nonneg.mpr (hg p)) ih

private theorem fullMass_append (g : ℕ → ℝ) (hi lo : List ℕ) :
    fullMass g (hi ++ lo) = fullMass g hi * fullMass g lo := by
  simp [fullMass]

private theorem excludedMass_signed_nonpos {accept : List ℕ → Bool} {g : ℕ → ℝ} {sign : ℝ}
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hfail : ∀ selected, accept selected = false → sign * (-1) ^ selected.length ≤ 0)
    (selected choices : List ℕ) :
    (sign * (-1) ^ selected.length) * excludedMass accept g selected choices ≤ 0 := by
  induction choices generalizing selected with
  | nil =>
    cases h : accept selected with
    | false => simpa [excludedMass, h] using hfail selected h
    | true => simp [excludedMass, h]
  | cons p ps ih =>
    cases h : accept selected with
    | false =>
      simpa [excludedMass, h] using mul_nonpos_of_nonpos_of_nonneg
        (hfail selected h) (fullMass_nonneg (fun p => (hg p).2) (p :: ps))
    | true =>
      have hnext := ih (selected ++ [p])
      simp [pow_succ] at hnext
      have hs := mul_nonneg (hg p).1 hnext
      simp [excludedMass, h]
      nlinarith only [ih selected, hs]

private theorem excludedMass_append_signed {accept : List ℕ → Bool} {g : ℕ → ℝ} {sign : ℝ}
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hfail : ∀ selected, accept selected = false → sign * (-1) ^ selected.length ≤ 0)
    (selected hi lo : List ℕ) :
    (sign * (-1) ^ selected.length) * (excludedMass accept g selected (hi ++ lo) -
      fullMass g lo * excludedMass accept g selected hi) ≤ 0 := by
  induction hi generalizing selected with
  | nil =>
    cases h : accept selected with
    | false =>
      cases lo <;> simp [excludedMass, h, fullMass]
    | true =>
      simpa [excludedMass, h] using excludedMass_signed_nonpos hg hfail selected lo
  | cons p ps ih =>
    cases h : accept selected with
    | false =>
      simp only [List.cons_append, excludedMass, h, Bool.false_eq_true, if_false]
      rw [← List.cons_append, fullMass_append, mul_comm (fullMass g lo), sub_self, mul_zero]
    | true =>
      have hnext := ih (selected ++ [p])
      simp [pow_succ] at hnext
      have hs := mul_nonneg (hg p).1 hnext
      simp [excludedMass, h]
      nlinarith only [ih selected, hs]

/-- V6 (P3) in signed form. Place retained primes in `hi` and deleted primes
in the trailing list `lo`, in decreasing order within each list. For the
upper weight, `sign = 1` and failed prefixes are odd. For the lower weight,
`sign = -1` and failed prefixes are even. -/
theorem project_suffix {accept : List ℕ → Bool} {g : ℕ → ℝ} {sign : ℝ}
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hfail : ∀ selected, accept selected = false → sign * (-1) ^ selected.length ≤ 0)
    (hi lo : List ℕ) :
    sign * (fullMass g lo * admittedMass accept g [] hi - admittedMass accept g [] (hi ++ lo)) ≤ 0 := by
  have h := excludedMass_append_signed hg hfail [] hi lo
  simp only [List.length_nil, pow_zero, mul_one] at h
  have h₁ := first_excluded_identity accept g [] hi
  have h₂ := first_excluded_identity accept g [] (hi ++ lo)
  rw [fullMass_append] at h₂
  have h₃ := congrArg (fun x : ℝ => sign * fullMass g lo * x) h₁
  have h₄ := congrArg (fun x : ℝ => sign * x) h₂
  nlinarith only [h, h₃, h₄]

/-- Test `Pᵢ pᵢ² < D` at a nonempty selected list of the designated parity.
The lower support's first square condition is automatic when `D > z²`. -/
noncomputable def cubicAccept (D : ℝ) (parity : ℕ) (selected : List ℕ) : Bool :=
  if selected ≠ [] ∧ selected.length % 2 = parity then
    decide ((selected.prod : ℝ) * (selected.getLastD 1 : ℝ) ^ 2 < D)
  else true

private theorem cubic_reject_parity {D : ℝ} {parity : ℕ} {selected : List ℕ}
    (h : cubicAccept D parity selected = false) : selected.length % 2 = parity := by
  unfold cubicAccept at h
  split at h
  · rename_i htest
    exact htest.2
  · contradiction

private theorem upper_rejection_sign {D : ℝ} {selected : List ℕ}
    (h : cubicAccept D 1 selected = false) : (1 : ℝ) * (-1) ^ selected.length ≤ 0 := by
  rw [neg_one_pow_eq_pow_mod_two, cubic_reject_parity h]
  norm_num

private theorem lower_rejection_sign {D : ℝ} {selected : List ℕ}
    (h : cubicAccept D 0 selected = false) : (-1 : ℝ) * (-1) ^ selected.length ≤ 0 := by
  rw [neg_one_pow_eq_pow_mod_two, cubic_reject_parity h]
  norm_num

theorem cubic_projection (D : ℝ) {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (hi lo : List ℕ) :
    fullMass g lo * admittedMass (cubicAccept D 1) g [] hi ≤
      admittedMass (cubicAccept D 1) g [] (hi ++ lo) ∧
    admittedMass (cubicAccept D 0) g [] (hi ++ lo) ≤
      fullMass g lo * admittedMass (cubicAccept D 0) g [] hi := by
  exact ⟨sub_nonpos.mp (by simpa using project_suffix hg (fun _ => upper_rejection_sign) hi lo),
    sub_nonneg.mp (by simpa using project_suffix hg (fun _ => lower_rejection_sign) hi lo)⟩

theorem cubic_mass_bounds (D : ℝ) {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1)
    (primes : List ℕ) :
    admittedMass (cubicAccept D 0) g [] primes ≤ fullMass g primes ∧
      fullMass g primes ≤ admittedMass (cubicAccept D 1) g [] primes := by
  have hl := excludedMass_signed_nonpos hg (fun _ => lower_rejection_sign (D := D)) [] primes
  have hu := excludedMass_signed_nonpos hg (fun _ => upper_rejection_sign (D := D)) [] primes
  simp only [List.length_nil, pow_zero, mul_one, neg_one_mul, neg_nonpos] at hl hu
  constructor
  · linarith only [hl, first_excluded_identity (cubicAccept D 0) g [] primes]
  · linarith only [hu, first_excluded_identity (cubicAccept D 1) g [] primes]

noncomputable def divisibilityDensity (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- The pointwise form in §3 substitutes divisibility indicators into the
same finite identity. It also applies to the retained list alone. -/
theorem cubic_pointwise_bounds (D : ℝ) (n : ℕ) (primes : List ℕ) :
    admittedMass (cubicAccept D 0) (divisibilityDensity n) [] primes ≤
      (if ∃ p ∈ primes, p ∣ n then 0 else 1 : ℝ) ∧
    (if ∃ p ∈ primes, p ∣ n then 0 else 1 : ℝ) ≤
      admittedMass (cubicAccept D 1) (divisibilityDensity n) [] primes := by
  have hg : ∀ p, 0 ≤ divisibilityDensity n p ∧ divisibilityDensity n p ≤ 1 := by
    intro p
    unfold divisibilityDensity
    split <;> norm_num
  have hmass : fullMass (divisibilityDensity n) primes =
      (if ∃ p ∈ primes, p ∣ n then 0 else 1 : ℝ) := by
    induction primes with
    | nil => simp [fullMass]
    | cons p ps ih =>
      rw [show fullMass (divisibilityDensity n) (p :: ps) =
        (1 - divisibilityDensity n p) * fullMass (divisibilityDensity n) ps by simp [fullMass], ih]
      by_cases hp : p ∣ n <;> simp [divisibilityDensity, hp]
  rw [← hmass]
  exact cubic_mass_bounds D hg primes

end Projection

end Goldbach1745928
