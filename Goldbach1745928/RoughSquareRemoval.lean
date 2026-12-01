import Goldbach1745928.MarkedCounts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

open Finset Filter
open scoped Classical Topology

namespace Goldbach1745928

/-- The prime summands with a rough remainder that has a repeated factor. -/
noncomputable def roughRepeatedPrimes (N : ℕ) : Finset ℕ :=
  (primeInputs N).filter fun p => ¬ Squarefree (N - p) ∧
    ∀ q ∈ (N - p).primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)

private theorem card_roughRepeatedPrimes_le_sum (N : ℕ) :
    (roughRepeatedPrimes N).card ≤
      ∑ q ∈ Icc ⌈(N : ℝ) ^ (9 / 100 : ℝ)⌉₊ N, N / (q * q) := by
  let u := Icc ⌈(N : ℝ) ^ (9 / 100 : ℝ)⌉₊ N
  let multiples (q : ℕ) := (Icc 1 (N / (q * q))).image fun k => (q * q) * k
  have hm : (roughRepeatedPrimes N : Set ℕ).MapsTo (fun p => N - p) ↑(u.biUnion multiples) := by
    intro p hp
    obtain ⟨hpIn, hbad, hrough⟩ := Finset.mem_filter.mp hp
    have hplt : p < N := mem_range.mp (mem_filter.mp hpIn).1
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨q, hq, hqd⟩ := hbad
    have hqmem := (Nat.mem_primeFactorsList_iff_dvd (by omega : N - p ≠ 0) hq).mpr
      (dvd_of_mul_right_dvd hqd)
    have hqhi := (Nat.le_of_mem_primeFactorsList hqmem).trans (Nat.sub_le ..)
    have hqlo := Nat.ceil_le.mpr (hrough q hqmem)
    obtain ⟨k, hk⟩ := hqd
    have hk₁ : 1 ≤ k := by
      by_contra! h; have : k = 0 := by omega
      simp [this] at hk
      omega
    have hkN : k ≤ N / (q * q) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hq.pos hq.pos)).mpr (by
        rw [mul_comm, ← hk]
        exact Nat.sub_le ..)
    exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hqlo, hqhi⟩,
      mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk₁, hkN⟩, hk.symm⟩⟩
  calc
    _ ≤ (u.biUnion multiples).card := card_le_card_of_injOn (fun p => N - p) hm (by
      intro p hp q hq hpq
      have hpN : p < N := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have hqN : q < N := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
      dsimp at hpq
      omega)
    _ ≤ ∑ q ∈ u, (multiples q).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun q _ => (card_image_le).trans_eq (by simp)

private theorem reciprocalSquare_tail_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ q ∈ Icc a b, 1 / (q : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  by_cases hab : a ≤ b
  · calc
      _ ≤ ∑ q ∈ Icc a b, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
        apply sum_le_sum
        intro q hq
        have hq' : (1 : ℝ) < q := by
          exact_mod_cast (show 1 < q from (show 1 < a by omega).trans_le (mem_Icc.mp hq).1)
        have hq₀ : (0 : ℝ) < q := by linarith
        have hqm : (0 : ℝ) < q - 1 := by linarith
        have he : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * q) := by
          field_simp [hqm.ne', hq₀.ne']
          ring
        rw [he]
        exact one_div_le_one_div_of_le (mul_pos hqm hq₀) (by nlinarith only [hq₀])
      _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
        induction b with
        | zero => omega
        | succ b ih =>
          rcases lt_or_eq_of_le hab with hlt | rfl
          · rw [Finset.sum_Icc_succ_top (by omega : a ≤ b + 1), ih (by omega), Nat.cast_succ]
            ring
          · simp
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty]
    exact div_nonneg zero_le_one (by linarith)

theorem card_roughRepeatedPrimes_le {N : ℕ}
    (hx : 2 ≤ (N : ℝ) ^ (9 / 100 : ℝ)) :
    ((roughRepeatedPrimes N).card : ℝ) ≤ 2 * (N : ℝ) / (N : ℝ) ^ (9 / 100 : ℝ) := by
  let a := ⌈(N : ℝ) ^ (9 / 100 : ℝ)⌉₊
  have hax : (N : ℝ) ^ (9 / 100 : ℝ) ≤ a := Nat.le_ceil _
  have ha : 2 ≤ a := by exact_mod_cast hx.trans hax
  have ha' : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hc : ((roughRepeatedPrimes N).card : ℝ) ≤
      ∑ q ∈ Icc a N, ((N / (q * q) : ℕ) : ℝ) := by
    exact_mod_cast card_roughRepeatedPrimes_le_sum N
  calc
    _ ≤ ∑ q ∈ Icc a N, (N : ℝ) * (1 / (q : ℝ) ^ 2) := hc.trans (sum_le_sum fun q hq => by
      have hq₂ := ha.trans (mem_Icc.mp hq).1
      have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hqp), pow_two]
      exact_mod_cast (show N / (q * q) * (q * q) ≤ N from Nat.div_mul_le_self ..))
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (reciprocalSquare_tail_le ha) (Nat.cast_nonneg N)).trans ?_
      calc
        _ = (N : ℝ) / ((a : ℝ) - 1) := mul_one_div ..
        _ ≤ 2 * (N : ℝ) / (N : ℝ) ^ (9 / 100 : ℝ) := by
          apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < a - 1) (by linarith :
            0 < (N : ℝ) ^ (9 / 100 : ℝ))).mpr
          have hmul := mul_le_mul_of_nonneg_left
            (show (N : ℝ) ^ (9 / 100 : ℝ) ≤ 2 * ((a : ℝ) - 1) by linarith)
            (Nat.cast_nonneg (α := ℝ) N)
          linarith only [hmul]

/-- Removing nonsquarefree remainders above the fixed rough cutoff costs
o(H_N), including when the discarded remainders have bounded multiplicities. -/
theorem roughRepeatedPrimes_normalized_tendsto_zero :
    Tendsto (fun N : ℕ => ((roughRepeatedPrimes N).card : ℝ) / H N) atTop (𝓝 0) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).comp hcast
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 200)).tendsto_div_nhds_zero
  have hupper : Tendsto (fun N : ℕ => 2 / universalFactor *
      (Real.log (N : ℝ) / (N : ℝ) ^ (9 / 200 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      ((hlog.comp hcast).pow 2).const_mul
      (2 / universalFactor)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (H_pos hN).le
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop 2] with N hN hx
    have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hn₀ : (0 : ℝ) < N := by linarith
    have hl := Real.log_pos hn
    have hp : ((N : ℝ) ^ (9 / 200 : ℝ)) ^ 2 = (N : ℝ) ^ (9 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
      norm_num
    have hbase : 0 < universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2) :=
      mul_pos universalFactor_pos (div_pos hn₀ (sq_pos_of_pos hl))
    calc
      _ ≤ (2 * (N : ℝ) / (N : ℝ) ^ (9 / 100 : ℝ)) / H N :=
        div_le_div_of_nonneg_right (card_roughRepeatedPrimes_le hx) (H_pos hN).le
      _ ≤ (2 * (N : ℝ) / (N : ℝ) ^ (9 / 100 : ℝ)) /
          (universalFactor * ((N : ℝ) / Real.log (N : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) hbase (normalized_base_le N)
      _ = _ := by
        rw [div_pow, hp]
        field_simp [hn₀.ne', hl.ne', universalFactor_pos.ne', (Real.rpow_pos_of_pos hn₀ _).ne']

private theorem remainderMarks_bounded (N m : ℕ) (i : Fin 11) (hm : omegaCount m ≤ 11) :
    0 ≤ (remainderMarks N m).component i ∧ (remainderMarks N m).component i ≤ 121 := by
  have hs (a b : ℝ) : (intervalMarks N m a b).card ≤ 11 :=
    (card_filter_le ..).trans ((List.toFinset_card_le (l := m.primeFactorsList)).trans hm)
  have hp (a b c d : ℝ) : ((intervalMarks N m a b) ×ˢ (intervalMarks N m c d)).card ≤ 121 := by
    rw [card_product]
    exact Nat.mul_le_mul (hs a b) (hs c d)
  have hq (a b : ℝ) : ((intervalMarks N m a b).powersetCard 2).card ≤ 121 := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hs a b) 2)
  fin_cases i <;> simp only [MarkedCounts.component, remainderMarks]
  all_goals first
    | (norm_num; done)
    | split <;> norm_num
    | exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((hs _ _).trans (by decide : 11 ≤ 121))⟩
    | exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hp _ _ _ _)⟩
    | exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hq _ _)⟩

private noncomputable def discardedInputs (N : ℕ) : Finset ℕ :=
  insert (N - 1) (roughRepeatedPrimes N)

private theorem markDifference_le {N p : ℕ} (hN : 2 ≤ N) (he : Even N) (i : Fin 11) :
    let d := (sieveMarksAt N p).component i - (marksAt N p).component i
    0 ≤ d ∧ d ≤ (if p ∈ discardedInputs N then 121 else 0 : ℝ) := by
  dsimp
  by_cases hw : weightApplies N p
  · by_cases hp : p < N
    · have hi : p ∈ primeInputs N := mem_filter.mpr ⟨mem_range.mpr hp, hw.1, hw.2.1⟩
      have hraw : p ∈ primeInputs N ∧
          Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p) :=
        ⟨hi, (survives_iff_factor_rough he hi _).mpr hw.2.2.2.2⟩
      simp only [sieveMarksAt, marksAt, if_pos hraw, if_pos hw, sub_self, le_refl, true_and]
      split <;> norm_num
    · have hm : 2 ≤ N - p := hw.2.2.1
      omega
  · by_cases hraw : p ∈ primeInputs N ∧
      Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p)
    · have hp : p < N := mem_range.mp (mem_filter.mp hraw.1).1
      have hrough := (survives_iff_factor_rough he hraw.1 _).mp hraw.2
      have hr : omegaCount (N - p) ≤ 11 := by
        by_cases hm : 2 ≤ N - p
        · exact rough_rank_le_eleven hN hm (Nat.sub_le ..) hrough
        · rw [show N - p = 1 by omega, omegaCount, Nat.primeFactorsList_one]; decide
      have hdiscarded : p ∈ discardedInputs N := by
        by_cases hm : 2 ≤ N - p
        · have hs : ¬ Squarefree (N - p) := fun hs =>
            hw ⟨(mem_filter.mp hraw.1).2.1, (mem_filter.mp hraw.1).2.2, hm, hs, hrough⟩
          exact mem_insert_of_mem (mem_filter.mpr ⟨hraw.1, hs, hrough⟩)
        · exact mem_insert.mpr (Or.inl (by omega))
      simpa only [sieveMarksAt, marksAt, if_pos hraw, if_neg hw, if_pos hdiscarded,
        MarkedCounts.zero_component, sub_zero] using remainderMarks_bounded N (N - p) i hr
    · simp only [sieveMarksAt, marksAt, if_neg hraw, if_neg hw, sub_self, le_refl, true_and]
      split <;> norm_num

noncomputable def sieveNormalizedMark (i : Fin 11) (N : ℕ) : ℝ :=
  (∑ p ∈ range N, (sieveMarksAt N p).component i) / H N

/-- The eleven exact squarefree counts and the corresponding sieve counts
have the same normalized asymptotic bounds. -/
theorem sieveNormalizedMark_sub_tendsto_zero (i : Fin 11) :
    Tendsto (fun N => sieveNormalizedMark i N - (normalizedMarks N).component i) evenAtTop (𝓝 0) := by
  have hupper : Tendsto (fun N : ℕ => 121 *
      (((roughRepeatedPrimes N).card : ℝ) / H N + 1 / H N)) evenAtTop (𝓝 0) := by
    have h₁ : Tendsto (fun N : ℕ => (1 : ℝ) / H N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop H_tendsto_atTop
    simpa only [evenAtTop, add_zero, mul_zero] using
      ((roughRepeatedPrimes_normalized_tendsto_zero.add h₁).const_mul (121 : ℝ)).mono_left inf_le_left
  have h₂ : ∀ᶠ N in evenAtTop, 2 ≤ N := EventuallyEven.eventually ⟨2, fun _ hN _ => hN⟩
  have he : ∀ᶠ N in evenAtTop, Even N := by
    exact (eventually_principal.mpr (fun _ hN => hN) : ∀ᶠ N in 𝓟 {n | Even n}, Even N).filter_mono inf_le_right
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [h₂, he] with N hN hEven
    rw [sieveNormalizedMark, normalizedMarks_component, ← sub_div, ← sum_sub_distrib]
    exact div_nonneg (sum_nonneg fun p _ => (markDifference_le hN hEven (p := p) i).1) (H_pos hN).le
  · filter_upwards [h₂, he] with N hN hEven
    rw [sieveNormalizedMark, normalizedMarks_component, ← sub_div, ← sum_sub_distrib]
    have hsum := sum_le_sum (s := range N) fun p _ => (markDifference_le hN hEven (p := p) i).2
    rw [← sum_filter] at hsum
    simp only [sum_const, nsmul_eq_mul] at hsum
    have hsize : ((range N).filter (· ∈ discardedInputs N)).card ≤ (roughRepeatedPrimes N).card + 1 :=
      (card_le_card fun _ hp => (mem_filter.mp hp).2).trans (card_insert_le ..)
    have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize :
      ((range N).filter (· ∈ discardedInputs N)).card ≤ (roughRepeatedPrimes N).card + (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 121)
    refine (div_le_div_of_nonneg_right (hsum.trans hh) (H_pos hN).le).trans_eq ?_
    ring

theorem trimmedLower_of_sieveLower {a : ℝ} (i : Fin 11)
    (h : AsymptoticLower (sieveNormalizedMark i) a) :
    AsymptoticLower (fun N => (normalizedMarks N).component i) a := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have h₁ := (h _ hδ).eventually
  have h₂ := (tendsto_order.mp (sieveNormalizedMark_sub_tendsto_zero i)).2 _ hδ
  have hfinal : ∀ᶠ N in evenAtTop, a - ε ≤ (normalizedMarks N).component i := by
    filter_upwards [h₁, h₂] with N hN herror
    linarith only [hN, herror]
  rw [evenAtTop, eventually_inf_principal] at hfinal
  exact eventually_atTop.mp hfinal

theorem trimmedUpper_of_sieveUpper {a : ℝ} (i : Fin 11)
    (h : AsymptoticUpper (sieveNormalizedMark i) a) :
    AsymptoticUpper (fun N => (normalizedMarks N).component i) a := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  have h₁ := (h _ hδ).eventually
  have h₂ := (tendsto_order.mp (sieveNormalizedMark_sub_tendsto_zero i)).1 (-ε / 2) (by linarith)
  have hfinal : ∀ᶠ N in evenAtTop, (normalizedMarks N).component i ≤ a + ε := by
    filter_upwards [h₁, h₂] with N hN herror
    linarith only [hN, herror]
  rw [evenAtTop, eventually_inf_principal] at hfinal
  exact eventually_atTop.mp hfinal

/-- The directed estimates on the original sifted counts imply the lower bound
for the weight on squarefree remainders. -/
theorem weightedLower_of_sieveBounds
    (h1 : AsymptoticLower (sieveNormalizedMark 0) transcriptEndpoints.s1)
    (h2 : AsymptoticLower (sieveNormalizedMark 1) transcriptEndpoints.s2)
    (h3 : AsymptoticUpper (sieveNormalizedMark 2) transcriptEndpoints.s3)
    (h4 : AsymptoticUpper (sieveNormalizedMark 3) transcriptEndpoints.s4)
    (h5 : AsymptoticUpper (sieveNormalizedMark 4) transcriptEndpoints.s5)
    (h6 : AsymptoticUpper (sieveNormalizedMark 5) transcriptEndpoints.s6)
    (h7 : AsymptoticUpper (sieveNormalizedMark 6) transcriptEndpoints.s7)
    (h8 : AsymptoticLower (sieveNormalizedMark 7) transcriptEndpoints.s8)
    (h9 : AsymptoticLower (sieveNormalizedMark 8) transcriptEndpoints.s9)
    (h10 : AsymptoticLower (sieveNormalizedMark 9) transcriptEndpoints.s10)
    (hBB : AsymptoticLower (sieveNormalizedMark 10) transcriptEndpoints.sBB) :
    AsymptoticLower weightedNormalized refinedL :=
  weightedLower_of_markedBounds ⟨trimmedLower_of_sieveLower 0 h1, trimmedLower_of_sieveLower 1 h2,
    trimmedUpper_of_sieveUpper 2 h3, trimmedUpper_of_sieveUpper 3 h4, trimmedUpper_of_sieveUpper 4 h5,
    trimmedUpper_of_sieveUpper 5 h6, trimmedUpper_of_sieveUpper 6 h7,
    trimmedLower_of_sieveLower 7 h8, trimmedLower_of_sieveLower 8 h9, trimmedLower_of_sieveLower 9 h10,
    trimmedLower_of_sieveLower 10 hBB⟩

end Goldbach1745928
