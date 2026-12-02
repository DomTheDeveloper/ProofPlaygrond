import Std

set_option autoImplicit false

/-!
# Reading the factor sum from common/differing bit labels

Byline: Dom the Developer

These identities explain what information a pair-derived constraint graph
retains. They do not compute that information from N alone.
All bit lists below are least-significant-bit first.
-/

namespace GraphSum

def bitValue (b : Bool) : Nat := if b then 1 else 0

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: rest => bitValue b + 2 * bitsValue rest

/-- Some b identifies a common bit. None identifies a differing coordinate. -/
def commonTag (a b : Bool) : Option Bool :=
  if a = b then some a else none

def commonTags (u v : List Bool) : List (Option Bool) :=
  List.zipWith commonTag u v

def tagWeight : Option Bool → Nat
  | none => 1
  | some b => 2 * bitValue b

def tagsValue : List (Option Bool) → Nat
  | [] => 0
  | t :: rest => tagWeight t + 2 * tagsValue rest

theorem tag_weight_identity (a b : Bool) :
    tagWeight (commonTag a b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

/-- Common bits and the differing mask already determine the full factor sum. -/
theorem tags_determine_sum (u v : List Bool) (hlen : u.length = v.length) :
    tagsValue (commonTags u v) = bitsValue u + bitsValue v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons b vs => simp at hlen
  | cons a us ih =>
      cases v with
      | nil => simp at hlen
      | cons b vs =>
          have htail : us.length = vs.length := by simpa using hlen
          have hrec := ih vs htail
          change tagWeight (commonTag a b) +
              2 * tagsValue (commonTags us vs) =
            bitValue a + 2 * bitsValue us + (bitValue b + 2 * bitsValue vs)
          rw [tag_weight_identity, hrec]
          omega

/-- The quadratic discriminant identity, with ordinary signed subtraction. -/
theorem sum_product_discriminant (p q : Int) :
    (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) := by
  grind

/-- Equal sum and product determine the unordered pair over the integers. -/
theorem sum_product_determine_pair {p q x y : Int}
    (hsum : x + y = p + q) (hprod : x * y = p * q) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  have hz : (x - p) * (x - q) = 0 := by grind
  rcases Int.mul_eq_zero.mp hz with hp | hq
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem sum_product_determine_ordered_pair {p q x y : Int}
    (hpq : p ≥ q) (hxy : x ≥ y)
    (hsum : x + y = p + q) (hprod : x * y = p * q) :
    x = p ∧ y = q := by
  rcases sum_product_determine_pair hsum hprod with h | h
  · exact h
  · omega

/-- Exact root formulas once a nonnegative difference is supplied. -/
theorem recover_from_sum_and_difference (p q : Int) :
    ((p + q) + (p - q)) / 2 = p ∧
    ((p + q) - (p - q)) / 2 = q := by
  omega

theorem sqrt_square (d : Nat) : Nat.sqrt (d * d) = d := by
  have hle := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (d * d))
  have hlt := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (d * d))
  omega

/-- A numeric decoder from N and the exact factor sum. -/
def recoverFromSum (N S : Nat) : Nat × Nat :=
  let D := Nat.sqrt (S * S - 4 * N)
  ((S + D) / 2, (S - D) / 2)

/-- Complete correctness of the sum decoder, with the larger factor first.
No primality assumption is needed for this algebraic identity. -/
theorem recover_from_true_sum (p q : Nat) (hpq : q ≤ p) :
    recoverFromSum (p * q) (p + q) = (p, q) := by
  have hd : q + (p - q) = p := by omega
  have hid : (p + q) * (p + q) =
      4 * (p * q) + (p - q) * (p - q) := by grind
  have hdisc : (p + q) * (p + q) - 4 * (p * q) =
      (p - q) * (p - q) := by omega
  simp only [recoverFromSum, hdisc, sqrt_square]
  apply Prod.ext <;> dsimp <;> omega

/-- The seven-bit words 11 and 7, in least-significant-bit-first order. -/
def elevenBits : List Bool := [true, true, false, true, false, false, false]
def sevenBits : List Bool := [true, true, true, false, false, false, false]

theorem example_values : bitsValue elevenBits = 11 ∧ bitsValue sevenBits = 7 := by
  decide

theorem example_graph_sum : tagsValue (commonTags elevenBits sevenBits) = 18 := by
  decide

theorem example_recovery : recoverFromSum 77 18 = (11, 7) :=
  recover_from_true_sum 11 7 (by decide)

#print axioms tags_determine_sum
#print axioms sum_product_discriminant
#print axioms sum_product_determine_pair
#print axioms recover_from_sum_and_difference
#print axioms recover_from_true_sum

end GraphSum
