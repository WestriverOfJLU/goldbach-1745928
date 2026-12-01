import Goldbach1745928.ExactGridOccupations

open Finset MeasureTheory Set

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

theorem bandEndpoints {g : ℕ} (hg : g < 5) :
    ((lo g : ℝ) / mesh, (hi g : ℝ) / mesh) =
      match g with
      | 0 => (9 / 100, 31 / 200)
      | 1 => (31 / 200, 25 / 128)
      | 2 => (25 / 128, 29 / 125)
      | 3 => (29 / 125, 29 / 100)
      | _ => (29 / 100, 1) := by
  interval_cases g <;> norm_num [lo, hi, endpoints, mesh]

/-- The five intervals of V6 §6, with the final band closed at one. -/
def manuscriptBand (g : ℕ) : Set ℝ :=
  if g = 4 then Icc ((lo g : ℝ) / mesh) 1
  else Ico ((lo g : ℝ) / mesh) ((hi g : ℝ) / mesh)

def simplexCoordinates {d : ℕ} (t : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc t (1 - ∑ i, t i)

def manuscriptRegion {d : ℕ} (g : Fin (d + 1) → ℕ) : Set (Fin d → ℝ) :=
  {t | ∀ i, simplexCoordinates t i ∈ manuscriptBand (g i)}

/-- In rank at least two, the positive lower endpoints and the simplex
constraint exclude the upper endpoint one in every coordinate. -/
theorem manuscriptRegion_eq_grid {d : ℕ} (hd : 0 < d) (g : Fin (d + 1) → ℕ)
    (hg : ∀ i, g i < 5) :
    manuscriptRegion g = bandRegion mesh (fun i : Fin d => lo (g i.castSucc))
      (fun i : Fin d => hi (g i.castSucc)) (lo (g (Fin.last d))) (hi (g (Fin.last d))) := by
  ext t
  have htop : (hi 4 : ℝ) / mesh = 1 := by norm_num [hi, endpoints, mesh]
  have hIco : (∀ i, simplexCoordinates t i ∈
      Ico ((lo (g i) : ℝ) / mesh) ((hi (g i) : ℝ) / mesh)) ↔
      t ∈ bandRegion mesh (fun i : Fin d => lo (g i.castSucc))
        (fun i : Fin d => hi (g i.castSucc)) (lo (g (Fin.last d))) (hi (g (Fin.last d))) := by
    simp [simplexCoordinates, bandRegion, Fin.forall_fin_succ']
  rw [← hIco]
  change (∀ i, simplexCoordinates t i ∈ manuscriptBand (g i)) ↔ _
  constructor
  · intro ht i
    have hpos : ∀ j, 0 < simplexCoordinates t j := by
      intro j
      have hj := ht j
      have hlo : (0 : ℝ) < (lo (g j) : ℝ) / mesh :=
        div_pos (by exact_mod_cast lo_pos (hg j)) (by norm_num [mesh])
      unfold manuscriptBand at hj
      split at hj <;> exact hlo.trans_le hj.1
    have hsum : ∑ j, simplexCoordinates t j = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [simplexCoordinates, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    let : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    have hone := Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j)
      (hpos j) (fun k _ _ => (hpos k).le)
    rw [hsum] at hone
    have hi := ht i
    by_cases h : g i = 4
    · rw [h, htop]
      rw [manuscriptBand, if_pos h, h] at hi
      exact ⟨hi.1, hone⟩
    · simpa only [manuscriptBand, if_neg h] using hi
  · intro ht i
    have hi := ht i
    by_cases h : g i = 4
    · rw [manuscriptBand, if_pos h, h]
      rw [h, htop] at hi
      exact ⟨hi.1, hi.2.le⟩
    · simpa only [manuscriptBand, if_neg h] using hi

theorem occupationRegionMass_eq_manuscript {rank : ℕ} {v : List ℕ}
    (hrank : 2 ≤ rank) (hv : v ∈ compositions rank 5) :
    occupationRegionMass rank v =
      ∫ t in manuscriptRegion (occupationSlot rank v), reciprocalDensity t := by
  unfold occupationRegionMass regionMass
  rw [manuscriptRegion_eq_grid (by omega) _ (occupationSlot_valid (by omega) hv)]

end Goldbach1745928.CorrectionGeometry.ExactGrid
