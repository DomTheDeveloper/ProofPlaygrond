module

public import FormalConjecturesForMathlib.Computability.Complexity

/-!
# Missing digits in binary long multiplication

Source: Tomomi Matsui, *NP-completeness of Arithmetical Restorations*,
Journal of Information Processing 21 (2013), 402–404, p. 403.
https://doi.org/10.2197/ipsjjip.21.402

This proposed statement uses the decision problems and Turing-machine complexity
classes from google-deepmind/formal-conjectures. Each of the two propositions at
the end is a target for a proof.
-/

@[expose] public section
namespace MatsuiBinaryRestoration

open ComplexityTheory

/-- Cells are written least-significant first. A missing digit is `none`. -/
abbrev Row := List (Option Bool)

structure Puzzle where
  multiplicand : Row
  multiplier : Row
  partials : List Row
  product : Row

/-- An ordinary binary numeral matches its width and all its printed digits.
A one-digit 0 is allowed. Longer numerals must start with 1. -/
def Fits (row : Row) (n : Nat) : Prop :=
  0 < row.length ∧ n < 2 ^ row.length ∧
  (1 < row.length → 2 ^ (row.length - 1) ≤ n) ∧
  ∀ i (hi : i < row.length) (b : Bool), row[i] = some b → n.testBit i = b

/-- Partial row i is displayed with a shift of i columns. Its own numeral is
the multiplicand for a multiplier bit of 1 and the single-digit 0 for a bit of 0. -/
def Completion (p : Puzzle) (a b : Nat) : Prop :=
  Fits p.multiplicand a ∧ Fits p.multiplier b ∧ Fits p.product (a * b) ∧
  p.partials.length = p.multiplier.length ∧
  ∀ i (hi : i < p.partials.length), Fits p.partials[i] (if b.testBit i then a else 0)

/-- Each cell and each end-of-row marker occupies exactly two bits.
00 encodes 0, 01 encodes 1, 10 encodes a blank, and 11 ends a row. -/
def encodeCell : Option Bool → List Bool
  | some false => [false, false]
  | some true => [false, true]
  | none => [true, false]

def encodeRow (row : Row) : List Bool := row.flatMap encodeCell ++ [true, true]

def encode (p : Puzzle) : List Bool :=
  ([p.multiplicand, p.multiplier] ++ p.partials ++ [p.product]).flatMap encodeRow

/-- The two variants use the same explicit encoding. Malformed inputs are rejected.
The existential definition specifies membership independently of a choice of algorithm. -/
noncomputable def language (printedMultiplier : Bool) : DecisionProblem := by
  classical
  exact fun bits => decide (∃ p : Puzzle, encode p = bits ∧
    (printedMultiplier = true → ∀ c ∈ p.multiplier, c ≠ none) ∧
    ∃ a b : Nat, Completion p a b)

/-- Completeness under polynomial-time many-one reductions. -/
def NPComplete (L : DecisionProblem) : Prop :=
  L ∈ NP ∧ ∀ A ∈ NP, ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = L (f x)

/-- The binary case identified by Matsui on page 403. -/
def matsuiBinaryRestorationIsNPComplete : Prop := NPComplete (language false)

/-- The stronger restriction studied in the accompanying reduction. -/
def printedMultiplierRestorationIsNPComplete : Prop := NPComplete (language true)

end MatsuiBinaryRestoration
