import FloorSumNormalization

/-!
# Euclidean transposition of the published floor-sum specification

By Dom the Developer.

The equality below applies directly to `ReverseRoutes.CompressedCount.floorSum`
from `AffineCount`. It proves the reduced arithmetic recurrence by induction on
the summation length. It does not implement a factor search or assert a machine
runtime bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.CompressedCount

/-- Removing the first index shifts the offset by the slope. -/
theorem floorSum_head (n : Nat) (M a b : Int) :
    floorSum (n + 1) M a b = b / M + floorSum n M a (a + b) := by
  simp [floorSum, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Int.mul_add, Int.add_assoc]

/--
For a positive reduced slope and a reduced offset, exchanging the two axes
gives exactly the smaller-modulus floor sum. The new length is the quotient
of `a*n+b` by `M`, and the new offset is its remainder.
-/
theorem floorSum_transpose (n : Nat) (M a b : Int)
    (ha0 : 0 < a) (haM : a < M) (hb0 : 0 ≤ b) (hbM : b < M) :
    floorSum n M a b =
      floorSum (((a * (n : Int) + b) / M).toNat) a M
        ((a * (n : Int) + b) % M) := by
  have hM : 0 < M := by omega
  induction n with
  | zero =>
    have hz : b / M = 0 := Int.ediv_eq_zero_of_lt hb0 hbM
    simp [hz]
  | succ n ih =>
    rw [floorSum_succ, ih]
    let x : Int := a * (n : Int) + b
    let y : Int := x / M
    let t : Int := x % M
    have hx0 : 0 ≤ x := by
      exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) hb0
    have hy0 : 0 ≤ y := Int.ediv_nonneg hx0 (by omega)
    have ht0 : 0 ≤ t := Int.emod_nonneg x (Int.ne_of_gt hM)
    have htM : t < M := Int.emod_lt_of_pos x hM
    have hd : t + M * y = a * (n : Int) + b := Int.emod_add_mul_ediv x M
    have hnext : a * ((n + 1 : Nat) : Int) + b = (t + a) + M * y := by
      simp only [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    change floorSum y.toNat a M t + y =
      floorSum (((a * ((n + 1 : Nat) : Int) + b) / M).toNat) a M
        ((a * ((n + 1 : Nat) : Int) + b) % M)
    rw [hnext, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hM),
      Int.add_mul_emod_self_left]
    have hoff := floorSum_offset_multiple y.toNat a M t 1 (Int.ne_of_gt ha0)
    have hoff' : floorSum y.toNat a M (t + a) = floorSum y.toNat a M t + y := by
      simpa [Int.mul_one, Int.toNat_of_nonneg hy0] using hoff
    by_cases hsmall : t + a < M
    · have hq : (t + a) / M = 0 := Int.ediv_eq_zero_of_lt (by omega) hsmall
      have hr : (t + a) % M = t + a := Int.emod_eq_of_lt (by omega) hsmall
      rw [hq, hr, Int.zero_add]
      exact hoff'.symm
    · let u : Int := t + a - M
      have hu0 : 0 ≤ u := by dsimp [u]; omega
      have hua : u < a := by dsimp [u]; omega
      have huM : u < M := by omega
      have he : t + a = u + M * 1 := by dsimp [u]; omega
      have hq : (t + a) / M = 1 := by
        rw [he, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hM),
          Int.ediv_eq_zero_of_lt hu0 huM]
        simp
      have hr : (t + a) % M = u := by
        rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hu0 huM]
      have hnat : (1 + y).toNat = y.toNat + 1 := by omega
      rw [hq, hr, hnat, floorSum_head, Int.ediv_eq_zero_of_lt hu0 hua,
        Int.zero_add]
      have heoffset : M + u = t + a := by dsimp [u]; omega
      rw [heoffset]
      exact hoff'.symm

#print axioms floorSum_head
#print axioms floorSum_transpose

end ReverseRoutes.CompressedCount
