import Init

/-!
# A fixed relative word with an undetermined top bit

For any width k+1, both addends may share either top bit and have
complementary low words. Their modular sum and entire XOR are identical.
This file uses only the Lean core library.
-/

namespace BinaryMidpoint

/-- Both top bits can be flipped without changing the XOR. -/
theorem xor_top_flip {k : Nat} (a b : BitVec k) (u v : Bool) :
    BitVec.cons (!u) a ^^^ BitVec.cons (!v) b =
    BitVec.cons u a ^^^ BitVec.cons v b := by
  rw [BitVec.cons_xor_cons, BitVec.cons_xor_cons]
  cases u <;> cases v <;> rfl

/-- Adding a half-period to both entries preserves the modular sum. -/
theorem sum_top_flip (h x y : Nat) :
    ((x+h)+(y+h)) % (2*h) = (x+y) % (2*h) := by
  rw [show (x+h)+(y+h) = (x+y)+2*h by omega, Nat.add_mod_right]

/-- Complementing both low words in the full XOR cancels pointwise. -/
theorem xor_complements {L : Nat} (a b : BitVec L) :
    (~~~a ^^^ ~~~b) = a ^^^ b := by
  rw [← BitVec.not_xor_left, ← BitVec.not_xor_right, BitVec.not_not]

private theorem xor_own_complement {k : Nat} (a : BitVec k) :
    a ^^^ ~~~a = BitVec.allOnes k := by
  rw [← BitVec.not_xor_right, BitVec.xor_self]
  simp

/-- Every low word and both choices of common top bit give the same relative word. -/
theorem same_top_fixed_xor {k : Nat} (a : BitVec k) (u : Bool) :
    BitVec.cons u a ^^^ BitVec.cons u (~~~a) =
    BitVec.cons false (BitVec.allOnes k) := by
  rw [BitVec.cons_xor_cons, xor_own_complement]
  cases u <;> rfl

/-- Their modular sum is H−1 when the half-period is H. -/
theorem same_top_fixed_sum {h x : Nat} (hx : x < h) (u : Bool) :
    ((x + u.toNat*h) + (h-1-x + u.toNat*h)) % (2*h) = h-1 := by
  have hs : x + (h-1-x) = h-1 := by omega
  have hl : h-1 < 2*h := by omega
  cases u
  · simp [hs, Nat.mod_eq_of_lt hl]
  · simp only [Bool.toNat_true, Nat.one_mul]
    rw [sum_top_flip, hs, Nat.mod_eq_of_lt hl]

/-- Concrete witnesses with opposite midpoint answers, with both observables fixed. -/
theorem four_bit_witness :
    (2+5)%16 = 7 ∧ (10+13)%16 = 7 ∧
    (2#4 ^^^ 5#4) = 7#4 ∧ (10#4 ^^^ 13#4) = 7#4 ∧ 5 < 8 ∧ 8 ≤ 13 := by decide

/-- Counts for two words paired under a simultaneous top-bit flip. -/
structure MatchedMass where
  low : Nat
  high : Nat
  guessHigh : Bool

def correct (s : MatchedMass) := if s.guessHigh then s.high else s.low
def total (s : MatchedMass) := s.low + s.high
def gap (s : MatchedMass) := (s.low - s.high) + (s.high - s.low)

private theorem pair_bound (s : MatchedMass) : 2 * correct s ≤ total s + gap s := by
  rcases s with ⟨a,b,u⟩
  cases u <;> simp [correct, total, gap] <;> omega

/-- An invariant prediction can gain at most half the normalized pair imbalance. -/
theorem mass_bound (pairs : List MatchedMass) :
    2 * (pairs.map correct).sum ≤ (pairs.map total).sum + (pairs.map gap).sum := by
  induction pairs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := pair_bound s
    omega

/-- Folding a shift at the next smaller power of two gives one step of the tent map.
Here all quantities are integer distances; probabilities follow by normalization. -/
theorem fold_one_level {h d : Nat} (hd : d < 4*h) :
    min (d % (2*h)) (2*h - d % (2*h)) =
      min (min d (4*h-d)) (2*h - min d (4*h-d)) := by
  by_cases hc : d < 2*h
  · rw [Nat.mod_eq_of_lt hc, Nat.min_eq_left (by omega : d ≤ 4*h-d)]
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h ≤ d),
      Nat.mod_eq_of_lt (by omega : d-2*h < 2*h),
      Nat.min_eq_right (by omega : 4*h-d ≤ d)]
    rw [show 2*h-(d-2*h) = 4*h-d by omega, show 2*h-(4*h-d) = d-2*h by omega]
    exact Nat.min_comm _ _

end BinaryMidpoint
