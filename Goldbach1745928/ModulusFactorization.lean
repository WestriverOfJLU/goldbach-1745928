import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Goldbach1745928.ModulusFactorization

noncomputable def theta : ℝ := 7 / 32

/-- Lichtman (6.3) in logarithmic coordinates. The reduced first scale is u₀. -/
structure FactorBounds (δ aR u₀ a b c : ℝ) : Prop where
  first : a ≤ u₀
  second : 2 * u₀ + b + 2 * c ≤ 1 - 3 * δ
  third : aR * theta + u₀ + a + 5 * b + 2 * c ≤ 2 - 3 * δ
  fourth : (1 + 2 * theta) * u₀ + a + (5 - 2 * theta) * b +
    (2 + 2 * theta) * c ≤ 2 - 2 * δ

/-- Proposition 5.2's level conditions, with aExp the residue exponent. -/
structure DistributionBounds (ε aExp u q₁ q₂ q₃ : ℝ) : Prop where
  first : q₁ < u - ε
  second : 2 * u + q₂ + 2 * q₃ < 1 - 8 * ε
  third : aExp * theta + u + q₁ + 5 * q₂ + 2 * q₃ < 2 - 15 * ε
  fourth : (1 + 2 * theta) * u + q₁ + (5 - 2 * theta) * q₂ +
    (2 + 2 * theta) * q₃ < 2 - 15 * ε

/-- V6's stability lemma. The budget w includes group-cell enlargement
and dyadic rounding. The budget e is attached only to the third group. -/
theorem distribution_of_factorBounds {δ aR u₀ a b c ε aExp q₁ q₂ q₃ w e : ℝ}
    (h : FactorBounds δ aR u₀ a b c) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hRes : aExp ≤ aR)
    (h₁ : q₁ ≤ a + w) (h₂ : q₂ ≤ b + w) (h₃ : q₃ ≤ c + w + e)
    (hbudget : 8 * w + (39 / 16 : ℝ) * e + 15 * ε < (9 / 16 : ℝ) * δ) :
    DistributionBounds ε aExp (u₀ + δ) q₁ q₂ q₃ := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := h
  constructor <;> dsimp [theta] at * <;> linarith

/-- The single-subsum cap, including the perturbation of the residue exponent. -/
noncomputable def oneCap (aR t : ℝ) : ℝ :=
  min ((1 + t) / 2) (min ((1 - (3 / 2 - 2 * theta) * t) / (1 + theta))
    (1 - (aR * theta + 3 * t) / 2))

/-- The critical interval in Lichtman Lemma 6.3 in affine form. -/
structure CriticalInterval (aR T t : ℝ) : Prop where
  low : 2 * T - 1 ≤ t
  high₁ : (2 + 2 * theta) * T + (3 - 4 * theta) * t ≤ 2
  high₂ : aR * theta + 2 * T + 3 * t ≤ 2

theorem criticalInterval_iff_cap (aR T t : ℝ) :
    CriticalInterval aR T t ↔ T ≤ oneCap aR t := by
  simp only [oneCap, le_min_iff]
  constructor
  · rintro ⟨hl, hu₁, hu₂⟩
    refine ⟨by linarith, (le_div_iff₀ (by norm_num [theta])).mpr ?_, ?_⟩
    all_goals dsimp [theta] at *; linarith
  · rintro ⟨hl, hu₁, hu₂⟩
    have hh := (le_div_iff₀ (by norm_num [theta] : 0 < 1 + theta)).mp hu₁
    constructor <;> dsimp [theta] at * <;> linarith

theorem oneCap_at_one (t : ℝ) :
    oneCap 1 t = min ((1 + t) / 2) (min ((32 - 34 * t) / 39) (57 / 64 - 3 * t / 2)) := by
  unfold oneCap theta
  congr 2 <;> ring

noncomputable def rho : ℝ := 19 / 96

/-- The endpoint inequalities used for the first two marks and for the
positive residual level in the four-mark tail. -/
theorem product_cap_bounds {t : ℝ} (h₀ : 0 ≤ t) (hρ : t ≤ rho) :
    1 / 2 ≤ oneCap 1 t ∧ 3 * t ≤ oneCap 1 t ∧ rho ≤ oneCap 1 t - 2 * t := by
  rw [oneCap_at_one]
  have hthird : rho + 2 * t ≤ min ((1 + t) / 2)
      (min ((32 - 34 * t) / 39) (57 / 64 - 3 * t / 2)) := by
    simp only [le_min_iff]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [rho] at * <;> linarith
  refine ⟨?_, ?_, by linarith only [hthird]⟩
  · simp only [le_min_iff]
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [rho] at * <;> linarith
  · linarith only [hthird, hρ]

/-- Explicit below-two-slot cases from V6 §3. A bound of delta on the
scale drift and eps ≤ delta/64 suffice for these low-rank margins. -/
theorem low_rank_product_bounds {δ ε aExp u t₁ t₂ : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (_hε : 0 ≤ ε) (hεmax : ε ≤ δ / 64)
    (hRes : aExp ≤ 1 + δ) (hu₀ : 3 * δ ≤ u) (hu₁ : u ≤ 1 / 3 + δ / 4)
    (_ht₂ : 0 ≤ t₂) (ht₁ : t₂ ≤ t₁) (htmax : t₁ ≤ rho + δ) :
    if t₂ ≤ u - δ then DistributionBounds ε aExp u t₂ t₁ 0
    else DistributionBounds ε aExp u 0 t₁ t₂ := by
  split_ifs with ht
  · constructor <;> dsimp [theta, rho] at * <;> linarith
  · constructor <;> dsimp [theta, rho] at * <;> linarith

/-- Each slot satisfies its complete-square test with the remaining
combined capacity. Keeping the slots themselves retains factor labels. -/
def SquareTests {α : Type*} (weight : α → ℝ) : ℝ → List α → Prop
  | _, [] => True
  | cap, x :: xs => 2 * weight x ≤ cap ∧ SquareTests weight (cap - weight x) xs

theorem greedy_two_bins {α : Type*} (weight : α → ℝ) (xs : List α) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (h : SquareTests weight (A + C) xs) :
    ∃ left right : List α, xs.Perm (left ++ right) ∧
      (left.map weight).sum ≤ A ∧ (right.map weight).sum ≤ C := by
  induction xs generalizing A C with
  | nil => exact ⟨[], [], List.Perm.nil, by simpa, by simpa⟩
  | cons x xs ih =>
    rcases h with ⟨hsq, htail⟩
    by_cases hx : weight x ≤ A
    · have ht : SquareTests weight ((A - weight x) + C) xs := by
        rwa [show A - weight x + C = A + C - weight x by ring]
      obtain ⟨l, r, hp, hl, hr⟩ := ih (A - weight x) C (sub_nonneg.mpr hx) hC ht
      exact ⟨x :: l, r, hp.cons x, by simp; linarith, hr⟩
    · have hxC : weight x ≤ C := by linarith
      have ht : SquareTests weight (A + (C - weight x)) xs := by
        rwa [show A + (C - weight x) = A + C - weight x by ring]
      obtain ⟨l, r, hp, hl, hr⟩ := ih A (C - weight x) hA (sub_nonneg.mpr hxC) ht
      have hperm : (x :: (l ++ r)).Perm (l ++ (x :: r)) :=
        (List.perm_middle : (l ++ x :: r).Perm (x :: (l ++ r))).symm
      exact ⟨l, x :: r, (hp.cons x).trans hperm, hl, by simp; linarith⟩

/-- The three-bin step used by Lichtman Lemma 6.4. When all three bins
reject the next slot, enlarge the middle bin just enough to take it
and finish the rest using the two-bin square tests. -/
theorem greedy_three_bins {α : Type*} (weight : α → ℝ) (xs : List α)
    (A B C width : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : ∀ x ∈ xs, weight x ≤ width)
    (hsquares : SquareTests weight (A + B + C) xs) :
    ∃ left mid right : List α, xs.Perm (left ++ mid ++ right) ∧
      (left.map weight).sum ≤ A ∧
      (((mid.map weight).sum ≤ B ∧ (right.map weight).sum ≤ C) ∨
        (B < (mid.map weight).sum ∧ (mid.map weight).sum ≤ B + width ∧
          (mid.map weight).sum + (right.map weight).sum ≤ B + C)) := by
  induction xs generalizing A B C with
  | nil =>
    exact ⟨[], [], [], List.Perm.nil, by simpa, Or.inl ⟨by simpa, by simpa⟩⟩
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := hsquares
    have hs : ∀ y ∈ xs, weight y ≤ width :=
      fun y hy => hsmall y (List.mem_cons_of_mem _ hy)
    have hwidth : weight x ≤ width := hsmall x (by simp)
    by_cases hfitA : weight x ≤ A
    · have ht : SquareTests weight (A - weight x + B + C) xs := by
        rwa [show A - weight x + B + C = A + B + C - weight x by ring]
      obtain ⟨l, m, r, hp, hl, hr⟩ := ih (A - weight x) B C
        (sub_nonneg.mpr hfitA) hB hC hs ht
      exact ⟨x :: l, m, r, hp.cons x, by simp; linarith, hr⟩
    · by_cases hfitB : weight x ≤ B
      · have ht : SquareTests weight (A + (B - weight x) + C) xs := by
          rwa [show A + (B - weight x) + C = A + B + C - weight x by ring]
        obtain ⟨l, m, r, hp, hl, hr⟩ := ih A (B - weight x) C
          hA (sub_nonneg.mpr hfitB) hC hs ht
        have hp' : (x :: (l ++ m ++ r)).Perm (l ++ (x :: m) ++ r) := by
          simpa only [List.append_assoc, List.cons_append] using
            (List.perm_middle : (l ++ x :: (m ++ r)).Perm (x :: (l ++ (m ++ r)))).symm
        refine ⟨l, x :: m, r, (hp.cons x).trans hp', hl, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        rcases hr with ⟨hm, hr⟩ | ⟨hm, hw, hr⟩
        · exact Or.inl ⟨by linarith, hr⟩
        · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
      · by_cases hfitC : weight x ≤ C
        · have ht : SquareTests weight (A + B + (C - weight x)) xs := by
            rwa [show A + B + (C - weight x) = A + B + C - weight x by ring]
          obtain ⟨l, m, r, hp, hl, hr⟩ := ih A B (C - weight x)
            hA hB (sub_nonneg.mpr hfitC) hs ht
          have hp' : (x :: (l ++ m ++ r)).Perm (l ++ m ++ (x :: r)) :=
            (List.perm_middle : ((l ++ m) ++ x :: r).Perm (x :: ((l ++ m) ++ r))).symm
          refine ⟨l, m, x :: r, (hp.cons x).trans hp', hl, ?_⟩
          simp only [List.map_cons, List.sum_cons]
          rcases hr with ⟨hm, hr⟩ | ⟨hm, hw, hr⟩
          · exact Or.inl ⟨hm, by linarith⟩
          · exact Or.inr ⟨hm, hw, by linarith⟩
        · have hc' : 0 ≤ B + C - weight x := by linarith
          have ht : SquareTests weight (A + (B + C - weight x)) xs := by
            rwa [show A + (B + C - weight x) = A + B + C - weight x by ring]
          obtain ⟨l, r, hp, hl, hr⟩ := greedy_two_bins weight xs A _ hA hc' ht
          have hp' : (x :: (l ++ r)).Perm (l ++ [x] ++ r) := by
            simpa only [List.append_assoc, List.singleton_append] using
              (List.perm_middle : (l ++ x :: r).Perm (x :: (l ++ r))).symm
          refine ⟨l, [x], r, (hp.cons x).trans hp', hl, Or.inr ?_⟩
          simp only [List.map_singleton, List.sum_singleton]
          exact ⟨lt_of_not_ge hfitB, by linarith, by linarith⟩

/-- The prescribed subset branch of V6 §3, including the case in which
the second residual bin has negative capacity. -/
theorem selected_factorization {α : Type*} (weight : α → ℝ)
    (all chosen rest : List α) (hslots : all.Perm (chosen ++ rest))
    {δ aR T u₀ : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 100000) (_hT : T ≤ 3 / 5)
    (hA : 0 ≤ u₀) (hAmax : u₀ ≤ 1 / 3 - δ / 2)
    (hAlevel : u₀ ≤ T - 2 * δ)
    (hcrit : CriticalInterval aR T (chosen.map weight).sum)
    (hfull : SquareTests weight (T - 2 * δ) all)
    (hcomplement : SquareTests weight (T - 2 * δ - (chosen.map weight).sum) rest) :
    ∃ left mid right : List α, all.Perm (left ++ mid ++ right) ∧
      FactorBounds δ aR u₀ (left.map weight).sum (mid.map weight).sum (right.map weight).sum := by
  let D := T - 2 * δ
  let B := (chosen.map weight).sum
  obtain ⟨hlo, huv, hua⟩ := hcrit
  by_cases hbin : 0 ≤ D - u₀ - B
  · have hst : SquareTests weight (u₀ + (D - u₀ - B)) rest := by
      rw [show u₀ + (D - u₀ - B) = D - B by ring]
      exact hcomplement
    obtain ⟨left, right, hp, hl, hr⟩ :=
      greedy_two_bins weight rest u₀ (D - u₀ - B) hA hbin hst
    have hperm : all.Perm (left ++ chosen ++ right) :=
      hslots.trans ((hp.append_left chosen).trans (by
        rw [← List.append_assoc]
        exact (List.perm_append_comm : (chosen ++ left).Perm (left ++ chosen)).append_right right))
    refine ⟨left, chosen, right, hperm, hl, ?_, ?_, ?_⟩
    all_goals dsimp only [D, B, theta] at *; linarith
  · have hroom : 0 ≤ D - u₀ := sub_nonneg.mpr hAlevel
    have ht : SquareTests weight (u₀ + (D - u₀)) all := by
      rw [show u₀ + (D - u₀) = D by ring]
      exact hfull
    obtain ⟨left, mid, hp, hl, hm⟩ := greedy_two_bins weight all u₀ (D - u₀) hA hroom ht
    refine ⟨left, mid, [], by simpa using hp, hl, ?_, ?_, ?_⟩
    all_goals simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
    all_goals dsimp only [D, B, theta] at *; linarith

end Goldbach1745928.ModulusFactorization
