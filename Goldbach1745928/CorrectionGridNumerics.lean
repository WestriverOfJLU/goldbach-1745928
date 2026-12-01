import Goldbach1745928.BalancedDigits
import Goldbach1745928.EulerianVolumeArithmetic
import Goldbach1745928.Weight
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin

namespace Goldbach1745928.CorrectionGeometry

open DirectedConvolution

def mesh : ℕ := 32000
def scale : ℕ := 10000000000
def packingBase : ℕ := 2 ^ 128

/-- Integer grid endpoints at mesh 32000. -/
def endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]

def gridReciprocals (group : ℕ) : List ℕ :=
  let lo := endpoints[group]?.getD 0
  let hi := endpoints[group + 1]?.getD 0
  (List.range (hi - lo)).map (fun i => ceilDiv scale (lo + i))

/-- Refuses to decode a product unless the no-carry budget has passed.
Only the prefix needed by the correction certificate is produced. -/
def checkedConvolution (a b : List ℕ) (limit : ℕ) : Option (List ℕ) :=
  let left := a.take limit
  let right := b.take limit
  if left.isEmpty || right.isEmpty then some []
  else if left.sum * right.sum < packingBase then
    let size := min limit (left.length + right.length - 1)
    let product := packBalanced packingBase 16 left * packBalanced packingBase 16 right
    some ((unpackBalanced packingBase 16 size product).map (fun v => ceilDiv v scale))
  else none

/-- The optimized convolution returns exactly the upward-rounded
coefficient of the truncated input lists. -/
theorem checkedConvolution_get {a b result : List ℕ} {limit i : ℕ}
    (ha : 0 < (a.take limit).length) (hb : 0 < (b.take limit).length)
    (hbase : (a.take limit).sum * (b.take limit).sum < packingBase)
    (hi : i < min limit ((a.take limit).length + (b.take limit).length - 1))
    (hr : checkedConvolution a b limit = some result) :
    result[i]? = some (ceilDiv
      (convolution (zeroPad (a.take limit).get) (zeroPad (b.take limit).get) i) scale) := by
  let left := a.take limit
  let right := b.take limit
  let n := min limit (left.length + right.length - 1)
  have hleft : left.isEmpty = false := by
    cases h : left with
    | nil =>
      change 0 < left.length at ha
      simp [h] at ha
    | cons x xs => simp
  have hright : right.isEmpty = false := by
    cases h : right with
    | nil =>
      change 0 < right.length at hb
      simp [h] at hb
    | cons x xs => simp
  have hformula : some ((unpackPrefix packingBase n
        (pack packingBase left.get * pack packingBase right.get)).map (fun v => ceilDiv v scale)) =
        some result := by
    simpa only [checkedConvolution, hleft, hright, Bool.or_false, Bool.false_eq_true,
      if_false, if_pos hbase, packBalanced_eq, unpackBalanced_eq, pack, List.ofFn_get,
      left, right, n] using hr
  have hgrade : i < left.length + right.length :=
    ((lt_min_iff.mp hi).2).trans_le (Nat.sub_le _ _)
  have hbudget : (∑ k : Fin left.length, left.get k) *
      (∑ k : Fin right.length, right.get k) < packingBase := by
    simpa only [← List.sum_ofFn, List.ofFn_get] using hbase
  rw [← Option.some.inj hformula, List.getElem?_map,
    packed_prefix_get_convolution ha hb left.get right.get hbudget hi hgrade]
  rfl

structure GridPolynomial where
  offset : ℕ
  coefficients : List ℕ
  deriving Repr

abbrev PolynomialCache := List (List ℕ × GridPolynomial)

def gridPolynomialWithCache : List ℕ → PolynomialCache → Option (GridPolynomial × PolynomialCache)
  | [], cache => some (⟨0, [scale]⟩, cache)
  | g :: gs, cache =>
    match cache.find? (fun row => row.1 == g :: gs) with
    | some row => some (row.2, cache)
    | none => do
      let (prev, updated) ← gridPolynomialWithCache gs cache
      let offset := prev.offset + endpoints[g]?.getD 0
      let coefficients ←
        if offset < mesh then checkedConvolution prev.coefficients (gridReciprocals g) (mesh - offset + 1)
        else some []
      let p : GridPolynomial := ⟨offset, coefficients⟩
      pure (p, (g :: gs, p) :: updated)

def compositions (total : ℕ) : ℕ → List (List ℕ)
  | 0 => if total = 0 then [[]] else []
  | n + 1 => (List.range (total + 1)).flatMap (fun k => (compositions (total - k) n).map (k :: ·))

/-- The order of the layers matches the supplement: smaller classes
are processed first, and rounding occurs after every added factor. -/
def classSlots (v : List ℕ) : List ℕ :=
  ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)

def programNumerator (d : ℕ) (p : GridPolynomial) : ℕ :=
  ((List.range d).map (fun j =>
    if p.offset ≤ mesh - (j + 1) then
      eulerian d j * (p.coefficients[mesh - (j + 1) - p.offset]?.getD 0)
    else 0)).sum

def occupationWeight (v : List ℕ) : ℤ :=
  chenWeight (v[0]?.getD 0) (v[1]?.getD 0) (v[2]?.getD 0) (v[3]?.getD 0)

def occupationFactorials (v : List ℕ) : ℕ := (v.map Nat.factorial).prod

def correctionTermValue (rank : ℕ) (v : List ℕ) (p : GridPolynomial) : ℚ :=
  let numerator := mesh * (occupationWeight v).toNat * programNumerator (rank - 1) p
  let denominator := 7 * scale * (rank - 1).factorial * occupationFactorials v
  (numerator : ℚ) / (denominator : ℚ)

def correctionTerm (rank : ℕ) (v : List ℕ) (cache : PolynomialCache) :
    Option (ℚ × PolynomialCache) := do
  let slots := classSlots v
  let firstOffset := (slots.map (fun g => endpoints[g]?.getD 0)).sum
  let w := occupationWeight v
  if mesh ≤ firstOffset ∨ w ≤ 0 then return (0, cache)
  let (p, updated) ← gridPolynomialWithCache slots cache
  return (correctionTermValue rank v p, updated)

/-- All labelled occupation vectors of ranks three through eleven. -/
def correctionGridCases : List (ℕ × List ℕ) :=
  (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))

def correctionGridFold (cases : List (ℕ × List ℕ)) (initial : ℚ × PolynomialCache) :
    Option (ℚ × PolynomialCache) :=
  cases.foldlM (fun (state : ℚ × PolynomialCache) (data : ℕ × List ℕ) => do
    let (value, cache) ← correctionTerm data.1 data.2 state.2
    return (state.1 + value, cache)) initial

/-- Integer-arithmetic correction computation with a checked convolution
for each step. Geometric soundness is supplied separately. -/
def correctionGridTotal : Option ℚ := do
  let state ← correctionGridFold correctionGridCases (0, [])
  return state.1

end Goldbach1745928.CorrectionGeometry
