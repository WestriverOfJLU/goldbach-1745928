import Goldbach1745928.CorrectionGridNumerics

namespace Goldbach1745928.CorrectionGeometry.ExactGrid

open DirectedConvolution

def digitBits : ℕ := 512
def base : ℕ := 2 ^ digitBits

/-- Cache the five fixed band polynomials as packed integers and their
total coefficient masses. Neither value depends on the occupation. -/
def packedBands : Array (ℕ × ℕ) :=
  (List.range 5).toArray.map (fun g =>
    let a := gridReciprocals g
    (packBalanced base 16 a, a.sum))

def packedBand (g : ℕ) : ℕ := (packedBands[g]?.getD (0, 0)).1
def bandMass (g : ℕ) : ℕ := (packedBands[g]?.getD (0, 0)).2

/-- Trim only high degrees, preserving the exact low-order product. -/
def packedTruncatedProduct (slots : List ℕ) (prec : ℕ) : ℕ :=
  let modulus := base ^ prec
  slots.foldl (fun x g => (x * (packedBand g % modulus)) % modulus) (1 % modulus)

def unpackExact (x i : ℕ) : ℕ := (x >>> (digitBits * i)) % base

theorem unpackExact_eq (x i : ℕ) :
    unpackExact x i = unpackDigit base x i := by
  simp only [unpackExact, unpackDigit, Nat.shiftRight_eq_div_pow, base, ← pow_mul]

def exactGridNumerator (rank offset encoded : ℕ) : ℕ :=
  ((List.range (rank - 1)).map (fun j =>
    if offset ≤ mesh - (j + 1) then eulerian (rank - 1) j * unpackExact encoded (mesh - (j + 1) - offset)
    else 0)).sum

/-- Use the exact product of the original upward-rounded integer band
coefficients. This divides by scale^rank once, instead of introducing
an additional upward rounding after each product. -/
def exactGridTerm (rank : ℕ) (v : List ℕ) : Option ℚ := do
  let slots := classSlots v
  let offset := (slots.map (fun g => endpoints[g]?.getD 0)).sum
  let w := occupationWeight v
  if mesh ≤ offset ∨ w ≤ 0 then return 0
  if ¬ (slots.map bandMass).prod < base then none else
    let encoded := packedTruncatedProduct slots (mesh - offset)
    let numerator := mesh * w.toNat * exactGridNumerator rank offset encoded
    let denominator := 7 * scale ^ rank * (rank - 1).factorial * occupationFactorials v
    return (numerator : ℚ) / (denominator : ℚ)

def exactGridTotal : Option ℚ :=
  correctionGridCases.foldlM (fun value data => do
    let term ← exactGridTerm data.1 data.2
    return value + term) 0

end Goldbach1745928.CorrectionGeometry.ExactGrid
