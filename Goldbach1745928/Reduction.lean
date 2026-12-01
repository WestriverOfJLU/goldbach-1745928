import Goldbach1745928.WeightedSum
import Goldbach1745928.Normalization
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

namespace Goldbach1745928

open Filter

noncomputable def ordinaryNormalized (N : ℕ) : ℝ := (chenPrimes N).card / H N
noncomputable def restrictedNormalizedAt (b : ℝ) (N : ℕ) : ℝ :=
  (restrictedPrimes b N).card / H N

noncomputable def excludedNormalizedAt (b : ℝ) (N : ℕ) : ℝ :=
  (excludedTriples b N).card / H N

noncomputable def restrictedNormalized : ℕ → ℝ := restrictedNormalizedAt boundExponent
noncomputable def excludedNormalized : ℕ → ℝ := excludedNormalizedAt boundExponent
noncomputable def weightedNormalized (N : ℕ) : ℝ := (weightedSum N : ℝ) / H N / 7
noncomputable def correctionNormalized (N : ℕ) : ℝ := (correctionSum N : ℝ) / H N / 7

def EventuallyEven (P : ℕ → Prop) : Prop := ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → P N

def evenAtTop : Filter ℕ := atTop ⊓ 𝓟 {n | Even n}

theorem evenAtTop_neBot : evenAtTop.NeBot := by
  rw [evenAtTop, inf_principal_neBot_iff]
  intro U hU
  have h : ∀ᶠ n in (atTop : Filter ℕ), n ∈ U := hU
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact ⟨2 * n, hn _ (by omega), ⟨n, by omega⟩⟩

theorem EventuallyEven.eventually {P : ℕ → Prop} (h : EventuallyEven P) : ∀ᶠ n in evenAtTop, P n := by
  obtain ⟨n₀, hn₀⟩ := h
  have h₁ : ∀ᶠ n in evenAtTop, n₀ ≤ n := (eventually_ge_atTop n₀).filter_mono inf_le_left
  have h₂ : ∀ᶠ n in evenAtTop, Even n :=
    (eventually_principal.mpr (fun _ h => h) : ∀ᶠ n in 𝓟 {n | Even n}, Even n).filter_mono inf_le_right
  filter_upwards [h₁, h₂] with n hge he
  exact hn₀ n hge he

def AsymptoticLower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, EventuallyEven fun N => a - ε ≤ f N

def AsymptoticUpper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, EventuallyEven fun N => f N ≤ a + ε

theorem weighted_normalized_le_ordinary {N : ℕ} (hN : 2 ≤ N) :
    weightedNormalized N - correctionNormalized N ≤ ordinaryNormalized N := by
  have h : (weightedSum N : ℝ) - (correctionSum N : ℝ) ≤ 7 * ((chenPrimes N).card : ℝ) := by
    exact_mod_cast weightedSum_sub_correctionSum_le N
  have hdiv := div_le_div_of_nonneg_right h (H_pos hN).le
  rw [sub_div, mul_div_assoc] at hdiv
  unfold weightedNormalized correctionNormalized ordinaryNormalized
  linarith only [hdiv]

theorem ordinary_eq_restricted_add_excluded_at {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (N : ℕ) :
    ordinaryNormalized N = restrictedNormalizedAt b N + excludedNormalizedAt b N := by
  have h : ((chenPrimes N).card : ℝ) =
      ((restrictedPrimes b N).card : ℝ) + ((excludedTriples b N).card : ℝ) := by
    exact_mod_cast counting_partition hb₀ hb₁ N
  unfold ordinaryNormalized restrictedNormalizedAt excludedNormalizedAt
  rw [h, add_div]

theorem ordinary_eq_restricted_add_excluded (N : ℕ) :
    ordinaryNormalized N = restrictedNormalized N + excludedNormalized N :=
  ordinary_eq_restricted_add_excluded_at (by norm_num [boundExponent])
    (by norm_num [boundExponent]) N

/-- V6's counting reduction for any fixed factor exponent in [0, 1]. -/
theorem countingReductionAt {b L C B : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hl : AsymptoticLower weightedNormalized L)
    (hc : AsymptoticUpper correctionNormalized C)
    (hb : AsymptoticUpper (excludedNormalizedAt b) B) :
    AsymptoticLower ordinaryNormalized (L - C) ∧
      AsymptoticLower (restrictedNormalizedAt b) (L - C - B) := by
  constructor
  · intro ε hε
    obtain ⟨nL, hL⟩ := hl (ε / 2) (by linarith)
    obtain ⟨nC, hC⟩ := hc (ε / 2) (by linarith)
    refine ⟨max 2 (max nL nC), ?_⟩
    intro N hN he
    have hnL : nL ≤ N := by omega
    have hnC : nC ≤ N := by omega
    have hn₂ : 2 ≤ N := by omega
    linarith only [hL N hnL he, hC N hnC he, weighted_normalized_le_ordinary hn₂]
  · intro ε hε
    obtain ⟨nL, hL⟩ := hl (ε / 3) (by linarith)
    obtain ⟨nC, hC⟩ := hc (ε / 3) (by linarith)
    obtain ⟨nB, hB⟩ := hb (ε / 3) (by linarith)
    refine ⟨max 2 (max nL (max nC nB)), ?_⟩
    intro N hN he
    have hnL : nL ≤ N := by omega
    have hnC : nC ≤ N := by omega
    have hnB : nB ≤ N := by omega
    have hn₂ : 2 ≤ N := by omega
    linarith only [hL N hnL he, hC N hnC he, hB N hnB he,
      weighted_normalized_le_ordinary hn₂, ordinary_eq_restricted_add_excluded_at hb₀ hb₁ N]

theorem countingReduction {L C B : ℝ}
    (hl : AsymptoticLower weightedNormalized L)
    (hc : AsymptoticUpper correctionNormalized C)
    (hb : AsymptoticUpper excludedNormalized B) :
    AsymptoticLower ordinaryNormalized (L - C) ∧
      AsymptoticLower restrictedNormalized (L - C - B) :=
  countingReductionAt (by norm_num [boundExponent]) (by norm_num [boundExponent]) hl hc hb

/-- The analytic estimates still to be proved from V6 §§3–7. These are
theorem hypotheses about the defined counts and do not add axioms to Lean. -/
structure AnalyticBounds : Prop where
  signedWeight : AsymptoticLower weightedNormalized L₀
  highRankCorrection : AsymptoticUpper correctionNormalized (K₀ * J₀)
  excludedSemiprimes : AsymptoticUpper excludedNormalized (K₀ * Real.log (1 / boundExponent))

private theorem below_midpoint {x a : ℝ} (h : x < a) : x < a - (a - x) / 2 := by
  linarith only [h]

/-- Two lower coefficients strictly above the reported thresholds. The
existence of a strictly larger eventual lower coefficient expresses the
strict lower-limit inequalities without a finiteness premise on the limit. -/
theorem quantitative_of_analyticBounds (h : AnalyticBounds) :
    ∃ c₁ > (198805 / 100000 : ℝ), ∃ c₂ > (3 / 5000 : ℝ),
      EventuallyEven fun N => c₁ ≤ ordinaryNormalized N ∧ c₂ ≤ restrictedNormalized N := by
  obtain ⟨ho, hr⟩ := countingReduction h.signedWeight h.highRankCorrection h.excludedSemiprimes
  let a := L₀ - K₀ * J₀
  let b := a - K₀ * Real.log (1 / boundExponent)
  let x : ℝ := 198805 / 100000
  let y : ℝ := 3 / 5000
  have hxa : x < a := ordinary_margin
  have hyb : y < b := restricted_margin
  obtain ⟨n₁, h₁⟩ := ho ((a - x) / 2) (div_pos (sub_pos.mpr hxa) (by norm_num))
  obtain ⟨n₂, h₂⟩ := hr ((b - y) / 2) (div_pos (sub_pos.mpr hyb) (by norm_num))
  refine ⟨a - (a - x) / 2, below_midpoint hxa, b - (b - y) / 2, below_midpoint hyb, max n₁ n₂, ?_⟩
  intro N hN he
  exact ⟨h₁ N (by omega) he, h₂ N (by omega) he⟩

theorem liminf_of_analyticBounds (h : AnalyticBounds) :
    ((198805 / 100000 : ℝ) : EReal) <
      liminf (fun N => (ordinaryNormalized N : EReal)) evenAtTop ∧
    ((3 / 5000 : ℝ) : EReal) <
      liminf (fun N => (restrictedNormalized N : EReal)) evenAtTop := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hN⟩ := quantitative_of_analyticBounds h
  have : evenAtTop.NeBot := evenAtTop_neBot
  have h₁ : ∀ᶠ N in evenAtTop, (c₁ : EReal) ≤ (ordinaryNormalized N : EReal) :=
    hN.eventually.mono fun _ h => EReal.coe_le_coe h.1
  have h₂ : ∀ᶠ N in evenAtTop, (c₂ : EReal) ≤ (restrictedNormalized N : EReal) :=
    hN.eventually.mono fun _ h => EReal.coe_le_coe h.2
  exact ⟨(EReal.coe_lt_coe_iff.mpr hc₁).trans_le (le_liminf_of_le (by isBoundedDefault) h₁),
    (EReal.coe_lt_coe_iff.mpr hc₂).trans_le (le_liminf_of_le (by isBoundedDefault) h₂)⟩

theorem representation_of_positive_restricted {b : ℝ}
    (h : EventuallyEven fun N => 0 < restrictedNormalizedAt b N) :
    EventuallyEven fun N => ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b := by
  classical
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨max 2 N₀, ?_⟩
  intro N hN he
  have hn : 0 < H N := H_pos (by omega)
  have hcount := hN₀ N (by omega) he
  unfold restrictedNormalizedAt at hcount
  have hpos := (lt_div_iff₀ hn).mp hcount
  rw [zero_mul] at hpos
  have hcard : 0 < (restrictedPrimes b N).card := by exact_mod_cast hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  obtain ⟨hpN, hp, r, q, hr, hq, heq, hsize⟩ := Finset.mem_filter.mp hp
  have hpN' := Finset.mem_range.mp hpN
  exact ⟨p, r, q, hp, hr, hq, by omega, hsize⟩

theorem representation_of_analyticBounds (h : AnalyticBounds) :
    EventuallyEven fun N => ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ r ^ 50000 ≤ q ^ 37301 := by
  obtain ⟨_, _, c, hc, N₀, hN₀⟩ := quantitative_of_analyticBounds h
  have hc₀ : 0 < c := by linarith
  have hpositive : EventuallyEven fun N => 0 < restrictedNormalizedAt boundExponent N :=
    ⟨N₀, fun N hN he => hc₀.trans_le (hN₀ N hN he).2⟩
  obtain ⟨N₁, hN₁⟩ := representation_of_positive_restricted hpositive
  refine ⟨N₁, fun N hN he => ?_⟩
  obtain ⟨p, r, q, hp, hr, hq, hsum, hpow⟩ := hN₁ N hN he
  exact ⟨p, r, q, hp, hr, hq, hsum, (exponent_as_nat_powers r q).mp hpow⟩

theorem representation_real_of_analyticBounds (h : AnalyticBounds) :
    EventuallyEven fun N => ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ boundExponent := by
  obtain ⟨threshold, hN⟩ := representation_of_analyticBounds h
  refine ⟨threshold, ?_⟩
  intro N hge he
  obtain ⟨p, r, q, hp, hr, hq, hsum, hpow⟩ := hN N hge he
  exact ⟨p, r, q, hp, hr, hq, hsum, (exponent_as_nat_powers r q).mpr hpow⟩

end Goldbach1745928
