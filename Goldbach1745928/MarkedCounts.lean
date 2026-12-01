import Goldbach1745928.RefinedBound
import Goldbach1745928.SieveCarrier
import Mathlib.Data.Finset.Powerset

open Finset
open scoped Classical

namespace Goldbach1745928

/-- Prime marks in the half-open exponent interval of a single sieve count. -/
noncomputable def intervalMarks (N m : ℕ) (a b : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b

private noncomputable def classMarks (N m : ℕ) (g : Fin 5) : Finset ℕ :=
  m.primeFactors.filter fun q => factorClass N q = g

private theorem card_classMarks (N m : ℕ) (g : Fin 5) (hm : Squarefree m) :
    (classMarks N m g).card = (factorClasses N m).count g := by
  let f := fun q => factorClass N q == g
  have hf : classMarks N m g = (m.primeFactorsList.filter f).toFinset := by
    ext q
    simp only [classMarks, Nat.primeFactors, mem_filter, List.mem_toFinset, List.mem_filter,
      f, beq_iff_eq]
  rw [hf, List.toFinset_card_of_nodup (hm.nodup_primeFactorsList.filter f)]
  rw [← List.countP_eq_length_filter, factorClasses, List.count_eq_countP, List.countP_map]
  rfl

private theorem split_intervalMarks {N m : ℕ} (hN : 1 ≤ N) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (intervalMarks N m a b).card + (intervalMarks N m b c).card =
      (intervalMarks N m a c).card := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hab' := Real.rpow_le_rpow_of_exponent_le hx hab
  have hbc' := Real.rpow_le_rpow_of_exponent_le hx hbc
  have hd : Disjoint (intervalMarks N m a b) (intervalMarks N m b c) := by
    rw [Finset.disjoint_left]
    intro q hq hr
    exact (not_lt_of_ge (Finset.mem_filter.mp hr).2.1) (Finset.mem_filter.mp hq).2.2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext q
  simp only [intervalMarks, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hq, hlow, hhigh⟩ | ⟨hq, hlow, hhigh⟩)
    · exact ⟨hq, hlow, hhigh.trans_le hbc'⟩
    · exact ⟨hq, hab'.trans hlow, hhigh⟩
  · rintro ⟨hq, hlow, hhigh⟩
    by_cases h : (q : ℝ) < (N : ℝ) ^ b
    · exact Or.inl ⟨hq, hlow, h⟩
    · exact Or.inr ⟨hq, le_of_not_gt h, hhigh⟩

private theorem intervalMarks_eq_classes {N m : ℕ} (hN : 1 ≤ N)
    (hrough : ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)) :
    intervalMarks N m (9 / 100) (31 / 200) = classMarks N m 0 ∧
    intervalMarks N m (31 / 200) (25 / 128) = classMarks N m 1 ∧
    intervalMarks N m (25 / 128) (29 / 125) = classMarks N m 2 ∧
    intervalMarks N m (29 / 125) (29 / 100) = classMarks N m 3 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (31 / 200 : ℝ) ≤ 25 / 128)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (25 / 128 : ℝ) ≤ 29 / 125)
  have h₃ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (29 / 125 : ℝ) ≤ 29 / 100)
  have hb (q : ℕ) (hq : q ∈ m.primeFactors) :=
    hrough q (List.mem_toFinset.mp (show q ∈ m.primeFactorsList.toFinset from hq))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext q <;>
    simp only [intervalMarks, classMarks, Finset.mem_filter] <;>
    by_cases hq : q ∈ m.primeFactors <;>
    simp only [hq, true_and, false_and] <;>
    have hlow := hb q hq <;>
    unfold factorClass <;> split_ifs <;> (norm_num; grind)

def MarkedCounts.zero : MarkedCounts := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The mark multiplicities for a remainder surviving the first cutoff.
Pair marks in a common band are unordered two-element subsets. -/
noncomputable def remainderMarks (N m : ℕ) : MarkedCounts :=
  let A := intervalMarks N m (9 / 100) (31 / 200)
  let B := intervalMarks N m (31 / 200) (25 / 128)
  let C := intervalMarks N m (25 / 128) (29 / 125)
  ⟨1, if Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (31 / 200 : ℝ)) m then 1 else 0,
    (intervalMarks N m (9 / 100) (25 / 128)).card,
    (intervalMarks N m (25 / 128) (1 / 4)).card,
    (intervalMarks N m (1 / 4) (57 / 224)).card,
    (intervalMarks N m (57 / 224) (29 / 100)).card,
    C.card, (A.powersetCard 2).card, (B ×ˢ A).card, (C ×ˢ A).card, (B.powersetCard 2).card⟩

/-- The marked contributions from one squarefree rough remainder. -/
noncomputable def marksAt (N p : ℕ) : MarkedCounts :=
  if weightApplies N p then remainderMarks N (N - p) else MarkedCounts.zero

noncomputable def sieveMarksAt (N p : ℕ) : MarkedCounts :=
  if p ∈ primeInputs N ∧
      Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p) then
    remainderMarks N (N - p)
  else MarkedCounts.zero

def MarkedCounts.component (s : MarkedCounts) (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => s.s1
  | 1 => s.s2
  | 2 => s.s3
  | 3 => s.s4
  | 4 => s.s5
  | 5 => s.s6
  | 6 => s.s7
  | 7 => s.s8
  | 8 => s.s9
  | 9 => s.s10
  | _ => s.sBB

@[simp] theorem MarkedCounts.zero_component (i : Fin 11) :
    MarkedCounts.zero.component i = 0 := by fin_cases i <;> rfl

private theorem survives_beta_iff {N p : ℕ} (he : Even N) (hp : p ∈ primeInputs N) :
    Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (31 / 200 : ℝ)) (N - p) ↔
      (factorClasses N (N - p)).count 0 = 0 := by
  rw [survives_iff_factor_rough he hp,
    factorClasses, List.count_eq_countP, List.countP_map, List.countP_eq_zero]
  simp only [Function.comp_apply, beq_iff_eq, factorClass]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  split_ifs <;> (norm_num; grind)

/-- Pointwise signed marked expansion of (W) for the actual prime inputs. -/
theorem marksAt_signed {N p : ℕ} (hN : 1 ≤ N) (he : Even N) (hp : p < N) :
    (marksAt N p).signed = (weightAt N p : ℝ) / 7 := by
  by_cases hw : weightApplies N p
  · have hinput : p ∈ primeInputs N :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hw.1, hw.2.1⟩
    have hb := survives_beta_iff he hinput
    obtain ⟨ha, hb', hc, hd⟩ := intervalMarks_eq_classes hN hw.2.2.2.2
    have h3 := split_intervalMarks (m := N - p) hN (by norm_num : (9 / 100 : ℝ) ≤ 31 / 200)
      (by norm_num : (31 / 200 : ℝ) ≤ 25 / 128)
    have h45 := split_intervalMarks (m := N - p) hN (by norm_num : (25 / 128 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 57 / 224)
    have h456 := split_intervalMarks (m := N - p) hN (by norm_num : (25 / 128 : ℝ) ≤ 57 / 224)
      (by norm_num : (57 / 224 : ℝ) ≤ 29 / 100)
    have hCD := split_intervalMarks (m := N - p) hN (by norm_num : (25 / 128 : ℝ) ≤ 29 / 125)
      (by norm_num : (29 / 125 : ℝ) ≤ 29 / 100)
    simp only [ha, hb', card_classMarks N (N - p) _ hw.2.2.2.1] at h3
    simp only [hc, hd, card_classMarks N (N - p) _ hw.2.2.2.1] at hCD
    rw [← h456, ← h45] at hCD
    simp only [marksAt, remainderMarks, weightAt, if_pos hw, MarkedCounts.signed, hb,
      card_powersetCard, card_product, ha, hb', hc,
      card_classMarks N (N - p) _ hw.2.2.2.1, ← h3, chenWeight_marked]
    have hCD' := congrArg (fun n : ℕ => (n : ℝ)) hCD
    push_cast at hCD'
    push_cast
    rw [← hCD']
    split_ifs <;> ring
  · simp [marksAt, weightAt, hw, MarkedCounts.signed, MarkedCounts.zero]

/-- The squarefree, nontrivial portion of each of the eleven marked sums,
with the manuscript's normalization. -/
noncomputable def normalizedMarks (N : ℕ) : MarkedCounts :=
  let total (f : MarkedCounts → ℝ) := (∑ p ∈ range N, f (marksAt N p)) / H N
  ⟨total (·.s1), total (·.s2), total (·.s3), total (·.s4), total (·.s5), total (·.s6),
    total (·.s7), total (·.s8), total (·.s9), total (·.s10), total (·.sBB)⟩

theorem normalizedMarks_component (N : ℕ) (i : Fin 11) :
    (normalizedMarks N).component i = (∑ p ∈ range N, (marksAt N p).component i) / H N := by
  fin_cases i <;> rfl

theorem normalizedMarks_signed {N : ℕ} (hN : 1 ≤ N) (he : Even N) :
    (normalizedMarks N).signed = weightedNormalized N := by
  calc
    _ = (∑ p ∈ range N, (marksAt N p).signed) / H N := by
      simp only [normalizedMarks, MarkedCounts.signed]
      rw [← sum_div]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      ring
    _ = (∑ p ∈ range N, (weightAt N p : ℝ) / 7) / H N := by
      congr 1
      exact sum_congr rfl fun p hp => marksAt_signed hN he (mem_range.mp hp)
    _ = _ := by
      rw [weightedNormalized, weightedSum, Int.cast_sum, ← sum_div]
      ring

open Filter

/-- Directed sieve estimates for the individual actual counts in §5. -/
structure MarkedAsymptoticBounds : Prop where
  s1 : AsymptoticLower (fun N => (normalizedMarks N).s1) transcriptEndpoints.s1
  s2 : AsymptoticLower (fun N => (normalizedMarks N).s2) transcriptEndpoints.s2
  s3 : AsymptoticUpper (fun N => (normalizedMarks N).s3) transcriptEndpoints.s3
  s4 : AsymptoticUpper (fun N => (normalizedMarks N).s4) transcriptEndpoints.s4
  s5 : AsymptoticUpper (fun N => (normalizedMarks N).s5) transcriptEndpoints.s5
  s6 : AsymptoticUpper (fun N => (normalizedMarks N).s6) transcriptEndpoints.s6
  s7 : AsymptoticUpper (fun N => (normalizedMarks N).s7) transcriptEndpoints.s7
  s8 : AsymptoticLower (fun N => (normalizedMarks N).s8) transcriptEndpoints.s8
  s9 : AsymptoticLower (fun N => (normalizedMarks N).s9) transcriptEndpoints.s9
  s10 : AsymptoticLower (fun N => (normalizedMarks N).s10) transcriptEndpoints.s10
  sBB : AsymptoticLower (fun N => (normalizedMarks N).sBB) transcriptEndpoints.sBB

theorem weightedLower_of_markedBounds (h : MarkedAsymptoticBounds) :
    AsymptoticLower weightedNormalized refinedL := by
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hn : ∀ᶠ N in evenAtTop, 1 ≤ N := EventuallyEven.eventually ⟨1, fun _ hN _ => hN⟩
  have he : ∀ᶠ N in evenAtTop, Even N := by
    exact (eventually_principal.mpr (fun _ hN => hN) : ∀ᶠ N in 𝓟 {n | Even n}, Even N).filter_mono inf_le_right
  have hh := refinedL_lt_transcript_signed
  have hfinal : ∀ᶠ N in evenAtTop, refinedL - ε ≤ weightedNormalized N := by
    filter_upwards [hn, he, (h.s1 _ hδ).eventually, (h.s2 _ hδ).eventually,
      (h.s3 _ hδ).eventually, (h.s4 _ hδ).eventually, (h.s5 _ hδ).eventually,
      (h.s6 _ hδ).eventually, (h.s7 _ hδ).eventually, (h.s8 _ hδ).eventually,
      (h.s9 _ hδ).eventually, (h.s10 _ hδ).eventually, (h.sBB _ hδ).eventually]
      with N hN hEven h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hBB
    rw [← normalizedMarks_signed hN hEven]
    unfold MarkedCounts.signed at hh ⊢
    linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hBB, hh, hε]
  rw [evenAtTop, eventually_inf_principal] at hfinal
  exact eventually_atTop.mp hfinal

end Goldbach1745928
