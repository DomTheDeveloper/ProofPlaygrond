import UpperWord

namespace MultiplierQuestions

/-- A strict divisor certifies a nontrivial split, including on a prime square. -/
def StrictDivisor (n d : Nat) : Prop := 1 < d ∧ d < n ∧ d ∣ n

/-- Acceptance requires an exact product check before taking a gcd. -/
def Useful (n m : Nat) : Prop :=
  let (a,b) := UpperWord.decode (m*n)
  a*b = m*n ∧ (StrictDivisor n (Nat.gcd a n) ∨ StrictDivisor n (Nat.gcd b n))

/-- The small-multiplier existence claim proved by CRT in section 7.
The explicit prime predicate keeps this file in the Lean standard library. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def DistinctOddProduct (n : Nat) : Prop :=
  ∃ p q, Prime p ∧ Prime q ∧ p ≠ q ∧ p%2 = 1 ∧ q%2 = 1 ∧ n = p*q

def SmallMultiplierExists : Prop :=
  ∀ n, DistinctOddProduct n → ∃ m, 0 < m ∧ m < 16*n ∧ m%2 = 1 ∧ Useful n m

/-- Open search specification relative to a chosen certified polynomial-bit-time
model for binary input and explicitly encoded output lists. -/
def MultiplierSearch (polytime : (Nat → List Nat) → Prop) : Prop :=
  ∃ gen, polytime gen ∧ ∀ n, DistinctOddProduct n → ∃ m ∈ gen n, Useful n m

/-- Alternative gap-list target. Integer fourth-root accuracy is tested by
raising the absolute error to the fourth power. -/
def GapSearch (polytime : (Nat → List Nat) → Prop) : Prop :=
  ∃ gen, polytime gen ∧ ∀ p q, Prime p → Prime q → q ≤ p →
    ∃ g ∈ gen (p*q), ((g-(p-q)) + ((p-q)-g))^4 ≤ p*q

theorem useful_supplies_divisor {n m : Nat} (h : Useful n m) :
    ∃ d, StrictDivisor n d := by
  unfold Useful at h
  rcases h.2 with hd | hd
  · exact ⟨_, hd⟩
  · exact ⟨_, hd⟩

end MultiplierQuestions
