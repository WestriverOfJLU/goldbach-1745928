import Goldbach1745928.PackedConvolution

namespace Goldbach1745928.DirectedConvolution

/-- Divide-and-conquer packing bounds the total copying of large
integer prefixes during the fixed-grid computation. -/
def packBalanced (base : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => Nat.ofDigits base l
  | fuel + 1, l =>
    if l.length ≤ 32 then Nat.ofDigits base l
    else
      let k := l.length / 2
      packBalanced base fuel (l.take k) + base ^ k * packBalanced base fuel (l.drop k)

theorem packBalanced_eq {base fuel : ℕ} (l : List ℕ) :
    packBalanced base fuel l = Nat.ofDigits base l := by
  induction fuel generalizing l with
  | zero => rfl
  | succ fuel ih =>
    unfold packBalanced
    split
    · rfl
    · dsimp only
      rw [ih, ih]
      have h := @Nat.ofDigits_append base (l.take (l.length / 2)) (l.drop (l.length / 2))
      rw [List.take_append_drop, List.length_take, min_eq_left (Nat.div_le_self ..)] at h
      exact h.symm

/-- Split a large packed integer at the middle digit rather than
copying almost the whole remaining integer for every single digit. -/
def unpackBalanced (base : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, n, x => unpackPrefix base n x
  | fuel + 1, n, x =>
    if n ≤ 32 then unpackPrefix base n x
    else
      let k := n / 2
      unpackBalanced base fuel k (x % base ^ k) ++
        unpackBalanced base fuel (n - k) (x / base ^ k)

private theorem unpackPrefix_length (base n x : ℕ) : (unpackPrefix base n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpackPrefix, ih]

theorem unpackBalanced_length (base fuel n x : ℕ) : (unpackBalanced base fuel n x).length = n := by
  induction fuel generalizing n x with
  | zero => exact unpackPrefix_length ..
  | succ fuel ih =>
    unfold unpackBalanced
    split
    · exact unpackPrefix_length ..
    · rw [List.length_append, ih, ih]
      omega

theorem unpackDigit_mod (base x k l : ℕ) (hk : k < l) :
    unpackDigit base (x % base ^ l) k = unpackDigit base x k := by
  unfold unpackDigit
  have h : base ∣ base ^ (l - k) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l - k ≠ 0)
    rw [hj, pow_succ']
    exact ⟨_, rfl⟩
  conv_lhs => rw [show l = k + (l - k) by omega, Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h]

private theorem unpack_div (base x k l : ℕ) :
    unpackDigit base (x / base ^ l) k = unpackDigit base x (l + k) := by
  simp only [unpackDigit, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem unpackBalanced_get {base fuel n x i : ℕ} (hi : i < n) :
    (unpackBalanced base fuel n x)[i]? = some (unpackDigit base x i) := by
  induction fuel generalizing n x i with
  | zero => exact unpackPrefix_get hi
  | succ fuel ih =>
    unfold unpackBalanced
    split
    · exact unpackPrefix_get hi
    · by_cases hik : i < n / 2
      · rw [List.getElem?_append_left (by simpa only [unpackBalanced_length] using hik),
          ih hik, unpackDigit_mod _ _ _ _ hik]
      · rw [List.getElem?_append_right (by simpa only [unpackBalanced_length] using le_of_not_gt hik),
          unpackBalanced_length, ih (by omega), unpack_div,
          Nat.add_sub_of_le (le_of_not_gt hik)]

theorem unpackBalanced_eq (base fuel n x : ℕ) :
    unpackBalanced base fuel n x = unpackPrefix base n x := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · rw [unpackBalanced_get hi, unpackPrefix_get hi]
  · have hle := le_of_not_gt hi
    rw [List.getElem?_eq_none (by simpa only [unpackBalanced_length] using hle),
      List.getElem?_eq_none (by simpa only [unpackPrefix_length] using hle)]

end Goldbach1745928.DirectedConvolution
