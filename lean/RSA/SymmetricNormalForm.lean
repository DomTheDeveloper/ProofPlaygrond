import RSA.EquationFamilies

/-!
# Symmetric expressions in two integer coordinates

Equal sums and products identify an unordered pair, so every swap-invariant
function agrees on pairs with those invariants. That semantic statement does
not provide an algorithm evaluating an arbitrary function from the invariants.

For power sums and explicitly represented finite symmetric expressions, this
module additionally gives executable normal forms. The expression language
has diagonal monomials and paired off-diagonal monomials with supplied integer
coefficients. No representation theorem for all bivariate polynomials is
asserted. Algebraic dependence establishes neither an algorithmic speed bound
nor a computational hardness lower bound.
-/

namespace RSA.SymmetricNormalForm

open RSA.EquationFamilies

universe u

/-- A function unchanged by exchanging its two integer coordinates. -/
def SwapInvariant {β : Type u} (f : Int → Int → β) : Prop :=
  ∀ p q : Int, f p q = f q p

/-- Equality of sum and product suffices for every swap-invariant function;
there is no computability hypothesis or computational conclusion here. -/
theorem swap_invariant_eq_of_sum_product {β : Type u} (f : Int → Int → β)
    (symmetric : SwapInvariant f) (p q r s : Int)
    (hsum : p + q = r + s) (hproduct : p * q = r * s) :
    f p q = f r s := by
  rcases pair_eq_or_swap_of_sum_product p q r s hsum hproduct with hp | hp
  · rcases hp with ⟨hp, hq⟩
    rw [hp, hq]
  · rcases hp with ⟨hp, hq⟩
    rw [hp, hq]
    exact symmetric s r

/-- Adjacent recurrence values, computed together from the supplied invariants. -/
def traceState (S N : Int) : Nat → Int × Int
  | 0 => (2, S)
  | k + 1 =>
    let previous := traceState S N k
    (previous.2, S * previous.2 - N * previous.1)

/-- The invariant recurrence Q, with initial values 2 and S. -/
def traceRecurrence (S N : Int) (k : Nat) : Int := (traceState S N k).1

@[simp] theorem traceRecurrence_zero (S N : Int) :
    traceRecurrence S N 0 = 2 := rfl

@[simp] theorem traceRecurrence_one (S N : Int) :
    traceRecurrence S N 1 = S := rfl

theorem traceRecurrence_step (S N : Int) (k : Nat) :
    traceRecurrence S N (k + 2) =
      S * traceRecurrence S N (k + 1) - N * traceRecurrence S N k := rfl

/-- The executable recurrence agrees with the original symmetric power sum. -/
theorem traceRecurrence_eq_powerSum (p q : Int) (k : Nat) :
    traceRecurrence (p + q) (p * q) k = powerSum p q k := by
  have states (j : Nat) :
      traceState (p + q) (p * q) j =
        (powerSum p q j, powerSum p q (j + 1)) := by
    induction j with
    | zero => simp [traceState]
    | succ j ih =>
      simp only [traceState, ih]
      congr 1
      exact (powerSum_recurrence p q j).symm
  exact congrArg Prod.fst (states k)

/-- A paired monomial, including the diagonal case where it counts twice. -/
def symmetricMixedPower (p q : Int) (i j : Nat) : Int :=
  p ^ i * q ^ j + p ^ j * q ^ i

theorem symmetricMixedPower_swap_exponents (p q : Int) (i j : Nat) :
    symmetricMixedPower p q i j = symmetricMixedPower p q j i := by
  unfold symmetricMixedPower
  exact Int.add_comm _ _

/-- Factoring the common diagonal power leaves one ordinary power sum. -/
theorem symmetricMixedPower_offset (p q : Int) (base offset : Nat) :
    symmetricMixedPower p q base (base + offset) =
      (p * q) ^ base * traceRecurrence (p + q) (p * q) offset := by
  rw [traceRecurrence_eq_powerSum]
  simp only [symmetricMixedPower, powerSum, Int.pow_add, Int.mul_pow]
  grind

theorem symmetricMixedPower_of_le (p q : Int) (i j : Nat) (hij : i ≤ j) :
    symmetricMixedPower p q i j =
      (p * q) ^ i * traceRecurrence (p + q) (p * q) (j - i) := by
  have hdecomposition : i + (j - i) = j := by omega
  simpa only [hdecomposition] using symmetricMixedPower_offset p q i (j - i)

/-- The exponent difference is the natural-number absolute difference,
expressed as max minus min, so this formula covers both exponent orders. -/
theorem symmetricMixedPower_normalForm (p q : Int) (i j : Nat) :
    symmetricMixedPower p q i j =
      (p * q) ^ (min i j) *
        traceRecurrence (p + q) (p * q) (max i j - min i j) := by
  by_cases hij : i ≤ j
  · simpa only [Nat.min_eq_left hij, Nat.max_eq_right hij] using
      symmetricMixedPower_of_le p q i j hij
  · have hji : j ≤ i := by omega
    rw [symmetricMixedPower_swap_exponents]
    simpa only [Nat.min_eq_right hji, Nat.max_eq_left hji] using
      symmetricMixedPower_of_le p q j i hji

theorem diagonalPower_normalForm (p q : Int) (degree : Nat) :
    p ^ degree * q ^ degree = (p * q) ^ degree := Int.mul_pow.symm

/-- Unlike a diagonal basis term, a paired diagonal includes two copies. -/
theorem symmetricMixedPower_diagonal (p q : Int) (degree : Nat) :
    symmetricMixedPower p q degree degree = 2 * (p * q) ^ degree := by
  unfold symmetricMixedPower
  rw [diagonalPower_normalForm]
  grind

/-- Explicit symmetric monomial basis. In the off-diagonal constructor,
`offset` represents the strictly positive exponent gap `offset + 1`. -/
inductive SymmetricBasis where
  | diagonal (degree : Nat)
  | offDiagonal (lower offset : Nat)

def evalBasis (p q : Int) : SymmetricBasis → Int
  | .diagonal degree => p ^ degree * q ^ degree
  | .offDiagonal lower offset =>
    symmetricMixedPower p q lower (lower + (offset + 1))

def evalNormalBasis (S N : Int) : SymmetricBasis → Int
  | .diagonal degree => N ^ degree
  | .offDiagonal lower offset => N ^ lower * traceRecurrence S N (offset + 1)

theorem evalBasis_normalForm (p q : Int) (basis : SymmetricBasis) :
    evalBasis p q basis = evalNormalBasis (p + q) (p * q) basis := by
  cases basis with
  | diagonal degree => exact diagonalPower_normalForm p q degree
  | offDiagonal lower offset => exact symmetricMixedPower_offset p q lower (offset + 1)

/-- A finite expression with explicitly supplied integer coefficients. -/
def evalExpression (p q : Int) : List (Int × SymmetricBasis) → Int
  | [] => 0
  | (coefficient, basis) :: terms =>
    coefficient * evalBasis p q basis + evalExpression p q terms

def evalNormalExpression (S N : Int) : List (Int × SymmetricBasis) → Int
  | [] => 0
  | (coefficient, basis) :: terms =>
    coefficient * evalNormalBasis S N basis + evalNormalExpression S N terms

/-- Normalization is complete for the displayed finite expression language;
this does not assert that an arbitrary polynomial has been encoded in it. -/
theorem evalExpression_normalForm (p q : Int) (terms : List (Int × SymmetricBasis)) :
    evalExpression p q terms = evalNormalExpression (p + q) (p * q) terms := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨coefficient, basis⟩
    simp only [evalExpression, evalNormalExpression, evalBasis_normalForm, ih]

theorem evalExpression_eq_of_sum_product (p q r s : Int)
    (hsum : p + q = r + s) (hproduct : p * q = r * s)
    (terms : List (Int × SymmetricBasis)) :
    evalExpression p q terms = evalExpression r s terms := by
  rw [evalExpression_normalForm, evalExpression_normalForm, hsum, hproduct]

theorem evalExpression_swap_invariant (terms : List (Int × SymmetricBasis)) :
    SwapInvariant (fun p q => evalExpression p q terms) := by
  intro p q
  exact evalExpression_eq_of_sum_product p q q p
    (Int.add_comm p q) (Int.mul_comm p q) terms

end RSA.SymmetricNormalForm
