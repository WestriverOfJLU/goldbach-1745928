import Goldbach1745928.ExactGridRegion

open Finset MeasureTheory

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

theorem composition_has_length_and_sum {rank width : ℕ} {v : List ℕ}
    (hv : v ∈ compositions rank width) : v.length = width ∧ v.sum = rank := by
  induction width generalizing rank v with
  | zero =>
    by_cases hr : rank = 0
    · simp [compositions, hr] at hv
      simp [hv, hr]
    · simp [compositions, hr] at hv
  | succ width ih =>
    rw [compositions] at hv
    obtain ⟨i, hi, htail⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp htail
    subst v
    obtain ⟨hlen, hsum⟩ := ih hw
    have hir : i ≤ rank := Nat.le_of_lt_succ (List.mem_range.mp hi)
    simp [hlen, hsum, Nat.add_sub_of_le hir]

theorem classSlots_valid (v : List ℕ) : ∀ g ∈ classSlots v, g < 5 := by
  intro g hg
  unfold classSlots at hg
  obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.mp hg
  have he := (List.mem_replicate.mp hgj).2
  rw [he]
  simp at hj
  omega

theorem classSlots_length {v : List ℕ} (hv : v.length = 5) :
    (classSlots v).length = v.sum := by
  match v with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hv
  | [a, b, c, d, e] => simp [classSlots]; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: vs => simp at hv

def occupationSlot (rank : ℕ) (v : List ℕ) (i : Fin ((rank - 1) + 1)) : ℕ :=
  ((classSlots v)[i.val]?).getD 0

theorem occupationSlots_as_list {rank : ℕ} {v : List ℕ} (hrank : 0 < rank)
    (hv : v ∈ compositions rank 5) :
    List.ofFn (occupationSlot rank v) = classSlots v := by
  obtain ⟨hlen, hsum⟩ := composition_has_length_and_sum hv
  have hslots : (classSlots v).length = (rank - 1) + 1 := by
    rw [classSlots_length hlen, hsum]
    omega
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_ofFn]
  by_cases hi : i < (rank - 1) + 1
  · have hj : i < (classSlots v).length := by simpa only [hslots] using hi
    simp only [dif_pos hi, occupationSlot, List.getElem?_eq_getElem hj, Option.getD_some]
  · have hj : (classSlots v).length ≤ i := by simpa only [hslots] using le_of_not_gt hi
    rw [dif_neg hi, List.getElem?_eq_none hj]

theorem occupationSlot_valid {rank : ℕ} {v : List ℕ} (hrank : 0 < rank)
    (hv : v ∈ compositions rank 5) (i : Fin ((rank - 1) + 1)) :
    occupationSlot rank v i < 5 := by
  apply classSlots_valid v
  rw [← occupationSlots_as_list hrank hv]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- The actual simplex integral with labelled coordinates allocated by
the occupation vector. Its final coordinate is determined by the sum. -/
noncomputable def occupationRegionMass (rank : ℕ) (v : List ℕ) : ℝ :=
  regionMass (occupationSlot rank v)

theorem occupationRegionMass_le_numerator {rank : ℕ} {v : List ℕ}
    (hlo : 3 ≤ rank) (hhi : rank ≤ 11) (hv : v ∈ compositions rank 5)
    (hbudget : ((classSlots v).map bandMass).prod < base) :
    occupationRegionMass rank v ≤
      ((mesh : ℝ) / (((rank - 1).factorial : ℝ) * (scale : ℝ) ^ rank)) *
        (exactGridNumerator rank (slotOffset (classSlots v))
          (packedTruncatedProduct (classSlots v) (mesh - slotOffset (classSlots v))) : ℝ) := by
  have hpos : 0 < rank := by omega
  have hrank : (rank - 1) + 1 = rank := by omega
  simpa only [occupationRegionMass, hrank] using
    regionMass_le_grid (by omega) (by omega) (occupationSlot rank v)
      (occupationSlot_valid hpos hv) (occupationSlots_as_list hpos hv) hbudget

theorem occupationRegionMass_le_zero_of_offset {rank : ℕ} {v : List ℕ}
    (hlo : 3 ≤ rank) (hhi : rank ≤ 11) (hv : v ∈ compositions rank 5)
    (hoff : mesh ≤ slotOffset (classSlots v)) : occupationRegionMass rank v ≤ 0 := by
  have hpos : 0 < rank := by omega
  exact regionMass_le_zero_of_offset (by omega) (by omega) (occupationSlot rank v)
    (occupationSlot_valid hpos hv) (by rwa [occupationSlots_as_list hpos hv])

private theorem composition_mem {rank width : ℕ} {v : List ℕ}
    (hlen : v.length = width) (hsum : v.sum = rank) : v ∈ compositions rank width := by
  induction v generalizing width rank with
  | nil =>
    simp only [List.length_nil, List.sum_nil] at hlen hsum
    subst width
    subst rank
    simp [compositions]
  | cons n ns ih =>
    cases width with
    | zero => simp at hlen
    | succ width =>
      rw [compositions]
      refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr ?_, List.mem_map.mpr ?_⟩
      · simp only [List.sum_cons] at hsum
        omega
      · refine ⟨ns, ih (by simpa using hlen) ?_, rfl⟩
        simp only [List.sum_cons] at hsum
        omega

private theorem compositions_nodup (rank width : ℕ) : (compositions rank width).Nodup := by
  induction width generalizing rank with
  | zero => by_cases hr : rank = 0 <;> simp [compositions, hr]
  | succ width ih =>
    rw [compositions, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro n _
      exact (ih (rank - n)).map (by intro a b h; simpa using h)
    · apply List.pairwise_lt_range.imp
      intro a b ha
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro v hv₁ hv₂
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv₁
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hv₂
      exact (ne_of_lt ha) (List.cons.inj hy).1.symm

/-- The table lists exactly the five-part occupations of ranks 3 to 11. -/
theorem correctionGridCases_mem (rank : ℕ) (v : List ℕ) :
    (rank, v) ∈ correctionGridCases ↔
      3 ≤ rank ∧ rank ≤ 11 ∧ v.length = 5 ∧ v.sum = rank := by
  rw [correctionGridCases]
  constructor
  · intro hc
    obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hc
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hd
    have hir := List.mem_range.mp hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by omega, by omega, composition_has_length_and_sum hw⟩
  · rintro ⟨hlo, hhi, hlen, hsum⟩
    refine List.mem_flatMap.mpr ⟨rank - 3, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    have hr : (rank - 3) + 3 = rank := by omega
    rw [hr]
    exact ⟨v, composition_mem hlen hsum, rfl⟩

theorem correctionGridCases_nodup : correctionGridCases.Nodup := by
  rw [correctionGridCases, List.nodup_flatMap]
  refine ⟨fun k _ => (compositions_nodup (k + 3) 5).map ?_, ?_⟩
  · intro a b h
    exact (Prod.mk.inj h).2
  · apply List.pairwise_lt_range.imp
    intro a b hab
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro v ha hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hb
    have he := (Prod.mk.inj hy).1
    omega

end Goldbach1745928.CorrectionGeometry.ExactGrid
