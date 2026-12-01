import Goldbach1745928.ModulusFactorization
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic.Abel

namespace Goldbach1745928.ModulusFactorization

/-- The exponent-level three-bin argument of Lichtman Lemma 6.4. The
leading factors are put into the indicated initial bins. The remaining
factors are bounded by the width of the critical interval. -/
theorem three_bin_prefilled_factorization {α : Type*} (weight : α → ℝ)
    (all left₀ mid₀ right₀ rest : List α)
    (hp₀ : all.Perm (left₀ ++ mid₀ ++ right₀ ++ rest))
    {δ aR T A width : ℝ} (hδ : 0 ≤ δ)
    (hT₁ : aR * theta + 8 * T ≤ 5)
    (hT₂ : (8 - 6 * theta) * T ≤ 5 - 4 * theta)
    (hwidth : CriticalInterval aR T (2 * T - 1 + width))
    (hl₀ : (left₀.map weight).sum ≤ A)
    (hm₀ : (mid₀.map weight).sum ≤ 2 * T - 1)
    (hr₀ : (right₀.map weight).sum ≤ (T - 2 * δ) - A - (2 * T - 1))
    (hsmall : ∀ x ∈ rest, weight x ≤ width)
    (hsquares : SquareTests weight
      (T - 2 * δ - ((left₀ ++ mid₀ ++ right₀).map weight).sum) rest) :
    ∃ left mid right : List α, all.Perm (left ++ mid ++ right) ∧
      FactorBounds δ aR A (left.map weight).sum (mid.map weight).sum (right.map weight).sum := by
  let B := 2 * T - 1
  let C := T - 2 * δ - A - B
  let l₀ := (left₀.map weight).sum
  let m₀ := (mid₀.map weight).sum
  let r₀ := (right₀.map weight).sum
  have hrest : SquareTests weight (A - l₀ + (B - m₀) + (C - r₀)) rest := by
    rw [show A - l₀ + (B - m₀) + (C - r₀) =
      T - 2 * δ - ((left₀ ++ mid₀ ++ right₀).map weight).sum by
        simp only [C, l₀, m₀, r₀, List.map_append, List.sum_append]; ring]
    exact hsquares
  obtain ⟨l, m, r, hp, hl, hs⟩ := greedy_three_bins weight rest (A - l₀) (B - m₀) (C - r₀) width
    (sub_nonneg.mpr hl₀) (sub_nonneg.mpr hm₀) (sub_nonneg.mpr hr₀) hsmall hrest
  have hp' : all.Perm ((left₀ ++ l) ++ (mid₀ ++ m) ++ (right₀ ++ r)) := by
    refine hp₀.trans ?_
    apply Multiset.coe_eq_coe.mp
    have hr : (rest : Multiset α) = ↑(l ++ m ++ r) := Multiset.coe_eq_coe.mpr hp
    simp only [← Multiset.coe_add]
    rw [hr]
    simp only [← Multiset.coe_add]
    abel
  refine ⟨left₀ ++ l, mid₀ ++ m, right₀ ++ r, hp', ?_⟩
  simp only [List.map_append, List.sum_append]
  change FactorBounds δ aR A (l₀ + (l.map weight).sum) (m₀ + (m.map weight).sum)
    (r₀ + (r.map weight).sum)
  have hla : l₀ + (l.map weight).sum ≤ A := by linarith only [hl]
  rcases hs with ⟨hm, hr⟩ | ⟨hm, hu, hr⟩
  · have hmb : m₀ + (m.map weight).sum ≤ B := by linarith only [hm]
    have hrc : r₀ + (r.map weight).sum ≤ C := by linarith only [hr]
    constructor
    · exact hla
    all_goals dsimp only [B, C, theta] at *; linarith only [hδ, hT₁, hT₂, hla, hmb, hrc]
  · have hmb : B ≤ m₀ + (m.map weight).sum := by linarith only [hm]
    have hmu : m₀ + (m.map weight).sum ≤ B + width := by linarith only [hu]
    have hrc : m₀ + (m.map weight).sum + (r₀ + (r.map weight).sum) ≤ B + C := by
      linarith only [hr]
    obtain ⟨_, hc₁, hc₂⟩ := hwidth
    constructor
    · exact hla
    all_goals dsimp only [B, C, theta] at *; linarith only [hδ, hla, hmb, hmu, hrc, hc₁, hc₂]

/-- How the two head slots enter the three-bin argument. The selected
middle slot fits in B. The other satisfies the combined square test
for the two outer bins. The third slot starts the greedy continuation. -/
theorem three_bin_first_two {α : Type*} (weight : α → ℝ) (all rest : List α) (m x : α)
    (hp : all.Perm (m :: x :: rest))
    {δ aR T A width : ℝ} (hδ : 0 ≤ δ)
    (hT₁ : aR * theta + 8 * T ≤ 5)
    (hT₂ : (8 - 6 * theta) * T ≤ 5 - 4 * theta)
    (hwidth : CriticalInterval aR T (2 * T - 1 + width))
    (hA : 0 ≤ A) (hC : 0 ≤ T - 2 * δ - A - (2 * T - 1))
    (hm : weight m ≤ 2 * T - 1)
    (hx : 2 * weight x ≤ T - 2 * δ - (2 * T - 1))
    (hsmall : ∀ q ∈ rest, weight q ≤ width)
    (hsquares : SquareTests weight (T - 2 * δ - (weight m + weight x)) rest) :
    ∃ left mid right : List α, all.Perm (left ++ mid ++ right) ∧
      FactorBounds δ aR A (left.map weight).sum (mid.map weight).sum (right.map weight).sum := by
  by_cases hfit : weight x ≤ A
  · apply three_bin_prefilled_factorization weight all [x] [m] [] rest
      (hp.trans (List.Perm.swap _ _ _)) hδ hT₁ hT₂ hwidth
    · simpa using hfit
    · simpa using hm
    · simpa using hC
    · exact hsmall
    · simpa [add_comm] using hsquares
  · apply three_bin_prefilled_factorization weight all [] [m] [x] rest hp hδ hT₁ hT₂ hwidth
    · simpa using hA
    · simpa using hm
    · simpa using (show weight x ≤ T - 2 * δ - A - (2 * T - 1) by linarith)
    · exact hsmall
    · simpa using hsquares

noncomputable def activation (cap floor : ℝ) : ℝ := if floor ≤ cap then cap else 0

/-- The three-variable branch w(t₁,t₂,t₃), with the residue
exponent aR and all three entries of the minimum. -/
noncomputable def threeW (aR x y z : ℝ) : ℝ :=
  activation (min ((66 - 34 * z) / 107)
    (min ((5 - aR * theta - 3 * z) / 8) (1 - 2 * y))) ((1 + x) / 2)

theorem oneCap_small {aR t : ℝ} (haR : 1 ≤ aR) (h : 4 * t + aR * theta ≤ 1) :
    oneCap aR t = (1 + t) / 2 := by
  unfold oneCap
  apply min_eq_left
  apply le_min
  · apply (le_div_iff₀ (by norm_num [theta])).mpr
    dsimp [theta] at *
    linarith
  · dsimp [theta] at *
    linarith

/-- The two affine constraints on w's third exponent are exactly what
places the endpoint B+z of the possible overrun inside the critical interval. -/
theorem critical_interval_for_threeW {aR T z : ℝ}
    (hz : 0 ≤ z)
    (ha : T ≤ (66 - 34 * z) / 107)
    (hb : T ≤ (5 - aR * theta - 3 * z) / 8) :
    CriticalInterval aR T (2 * T - 1 + z) := by
  constructor <;> dsimp [theta] at * <;> linarith

/-- Apply the literal w-branch with a positive physical complete-square
margin at the head. The residue exponent, the middle slot, and the
largest remaining slot are the inputs of the paper's cap. -/
theorem threeW_factorization {α : Type*} (weight : α → ℝ) (all rest : List α) (m x : α)
    (hp : all.Perm (m :: x :: rest))
    {δ aR T A z : ℝ}
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1 / 100000)
    (hT : 1 / 2 ≤ T) (hTmax : T ≤ 3 / 5)
    (hA : 0 ≤ A) (hAmax : A ≤ 1 / 3 - δ / 2)
    (hz : 0 ≤ z) (hw : T ≤ threeW aR (weight m) (weight x) z)
    (hm : weight m ≤ 2 * T - 1)
    (hsq : 2 * weight x ≤ 1 - T - 2 * δ)
    (hsmall : ∀ q ∈ rest, weight q ≤ z)
    (hrest : SquareTests weight (T - 2 * δ - (weight m + weight x)) rest) :
    ∃ left mid right : List α, all.Perm (left ++ mid ++ right) ∧
      FactorBounds δ aR A (left.map weight).sum (mid.map weight).sum (right.map weight).sum := by
  have hcap : T ≤ min ((66 - 34 * z) / 107)
      (min ((5 - aR * theta - 3 * z) / 8) (1 - 2 * weight x)) := by
    unfold threeW activation at hw
    split at hw
    · exact hw
    · linarith
  obtain ⟨hv, hrem⟩ := le_min_iff.mp hcap
  obtain ⟨hu, _⟩ := le_min_iff.mp hrem
  have hwidth := critical_interval_for_threeW hz hv hu
  apply three_bin_first_two weight all rest m x hp hδ _ _ hwidth hA _ hm _ hsmall hrest
  · linarith
  · dsimp [theta] at *; linarith
  · linarith
  · linarith

end Goldbach1745928.ModulusFactorization
