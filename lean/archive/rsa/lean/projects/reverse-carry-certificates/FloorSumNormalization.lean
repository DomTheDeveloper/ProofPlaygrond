import AffineCount

/-!
# Exact normalization of the published floor-sum specification

By Dom the Developer.

These theorems apply directly to `ReverseRoutes.CompressedCount.floorSum`.
They remove arbitrary signed slope and offset quotients before a Euclidean
transposition. They establish arithmetic equalities, not a machine cost bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.CompressedCount

@[simp] theorem floorSum_zero (M a b : Int) : floorSum 0 M a b = 0 := by
  simp [floorSum]

/-- Appending the last index contributes exactly its quotient. -/
theorem floorSum_succ (n : Nat) (M a b : Int) :
    floorSum (n + 1) M a b = floorSum n M a b + (a * (n : Int) + b) / M := by
  simp [floorSum, List.range_succ, List.map_append, List.sum_append]

/-- An offset shifted by a multiple of the modulus shifts every summand equally. -/
theorem floorSum_offset_multiple (n : Nat) (M a b r : Int) (hM : M ≠ 0) :
    floorSum n M a (b + M * r) = floorSum n M a b + (n : Int) * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [floorSum_succ, floorSum_succ, ih]
    have he : a * (n : Int) + (b + M * r) = (a * (n : Int) + b) + M * r := by
      grind
    rw [he, Int.add_mul_ediv_left _ _ hM]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- Simultaneous slope and offset extraction, with no division by two. -/
theorem floorSum_shift_twice (n : Nat) (M a b q r : Int) (hM : M ≠ 0) :
    2 * (floorSum n M (a + M * q) (b + M * r) - floorSum n M a b) =
      q * (n : Int) * ((n : Int) - 1) + 2 * r * (n : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [floorSum_succ, floorSum_succ]
    have he : (a + M * q) * (n : Int) + (b + M * r) =
        (a * (n : Int) + b) + M * (q * (n : Int) + r) := by grind
    rw [he, Int.add_mul_ediv_left _ _ hM]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- Extracting both signed quotients leaves canonical slope and offset residues. -/
theorem floorSum_normalize_twice (n : Nat) (M a b : Int) (hM : M ≠ 0) :
    2 * floorSum n M a b =
      (a / M) * (n : Int) * ((n : Int) - 1) +
        2 * (b / M) * (n : Int) + 2 * floorSum n M (a % M) (b % M) := by
  have h := floorSum_shift_twice n M (a % M) (b % M) (a / M) (b / M) hM
  rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at h
  omega

/-- Exact quotient extraction in the conventional triangular-number form. -/
theorem floorSum_normalize (n : Nat) (M a b : Int) (hM : M ≠ 0) :
    floorSum n M a b =
      ((a / M) * (n : Int) * ((n : Int) - 1)) / 2 +
        (b / M) * (n : Int) + floorSum n M (a % M) (b % M) := by
  have h := floorSum_normalize_twice n M a b hM
  have he : 2 * (b / M) * (n : Int) = 2 * ((b / M) * (n : Int)) := by grind
  rw [he] at h
  omega

/-- The extracted slope and offset satisfy the hypotheses for reduced descent. -/
theorem floorSum_normalized_bounds (M a b : Int) (hM : 0 < M) :
    0 ≤ a % M ∧ a % M < M ∧ 0 ≤ b % M ∧ b % M < M := by
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hM), Int.emod_lt_of_pos _ hM,
    Int.emod_nonneg _ (Int.ne_of_gt hM), Int.emod_lt_of_pos _ hM⟩

/-- The zero-slope terminal case is a constant sum. -/
theorem floorSum_zero_slope (n : Nat) (M b : Int) :
    floorSum n M 0 b = (n : Int) * (b / M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [floorSum_succ, ih]
    simp only [Int.zero_mul, Int.zero_add, Int.natCast_add, Int.natCast_one]
    grind

/-- In normalized coordinates the zero-slope terminal sum is zero. -/
theorem floorSum_normalized_zero_slope (n : Nat) (M b : Int)
    (hb0 : 0 ≤ b) (hbM : b < M) : floorSum n M 0 b = 0 := by
  rw [floorSum_zero_slope, Int.ediv_eq_zero_of_lt hb0 hbM]
  simp

end ReverseRoutes.CompressedCount
