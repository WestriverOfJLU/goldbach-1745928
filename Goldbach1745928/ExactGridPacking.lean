import Goldbach1745928.ExactBandPolynomial
import Goldbach1745928.ExactGridNumerics

open Polynomial

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

open DirectedConvolution

theorem packedBands_get {g : ℕ} (hg : g < 5) :
    packedBands[g]? = some (packBalanced base 16 (gridReciprocals g), (gridReciprocals g).sum) := by
  simp only [packedBands, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range hg, Option.map_some]

theorem packedBand_eq_eval {g : ℕ} (hg : g < 5) :
    packedBand g = (integerBand g).eval base := by
  rw [packedBand, packedBands_get hg]
  change packBalanced base 16 (gridReciprocals g) = _
  rw [packBalanced_eq, integerBand, ← pack_eq_eval, pack, List.ofFn_get]

theorem bandMass_eq_eval {g : ℕ} (hg : g < 5) :
    bandMass g = (integerBand g).eval 1 := by
  rw [bandMass, packedBands_get hg]
  change (gridReciprocals g).sum = _
  rw [integerBand, ← pack_eq_eval, pack, List.ofFn_get, Nat.ofDigits_one]

theorem integerProduct_eval {slots : List ℕ} {x : ℕ} {digit : ℕ → ℕ}
    (hs : ∀ g ∈ slots, digit g = (integerBand g).eval x) :
    (integerProduct slots).eval x = (slots.map digit).prod := by
  induction slots with
  | nil => simp [integerProduct]
  | cons g gs ih =>
    change (integerBand g * integerProduct gs).eval x = digit g * (gs.map digit).prod
    rw [Polynomial.eval_mul, ← hs g (List.mem_cons_self ..)]
    rw [ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))]

private theorem fold_modular_product (xs : List ℕ) (f : ℕ → ℕ) (m acc : ℕ) :
    xs.foldl (fun x g => (x * (f g % m)) % m) (acc % m) =
      (acc * (xs.map f).prod) % m := by
  induction xs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [← Nat.mul_mod, ih, mul_assoc]

theorem packedTruncatedProduct_eval {slots : List ℕ} (prec : ℕ)
    (hs : ∀ g ∈ slots, g < 5) :
    packedTruncatedProduct slots prec = (integerProduct slots).eval base % base ^ prec := by
  rw [packedTruncatedProduct, fold_modular_product, one_mul]
  rw [integerProduct_eval (fun g hg => packedBand_eq_eval (hs g hg))]

theorem packedTruncatedProduct_coeff {slots : List ℕ} {prec i : ℕ}
    (hs : ∀ g ∈ slots, g < 5) (hbudget : (slots.map bandMass).prod < base) (hi : i < prec) :
    unpackExact (packedTruncatedProduct slots prec) i = (integerProduct slots).coeff i := by
  have hmass : (integerProduct slots).eval 1 < base := by
    rw [integerProduct_eval (fun g hg => bandMass_eq_eval (hs g hg))]
    exact hbudget
  rw [unpackExact_eq, packedTruncatedProduct_eval prec hs, unpackDigit_mod _ _ _ _ hi,
    unpack_evaluated_polynomial _ hmass]

end Goldbach1745928.CorrectionGeometry.ExactGrid
