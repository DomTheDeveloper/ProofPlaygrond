import FloorSumRecurrence

/-!
# A verified Euclidean evaluator for the published floor sum

By Dom the Developer.

The modulus is a natural number, while slope and offset remain signed integers.
The zero-modulus case follows Lean's convention `Int.ediv_zero`. At a positive
modulus the evaluator extracts signed quotients and recurses only at the smaller
nonzero slope residue. Correctness is proved against the existing list-sum
specification; no factor search or bit-complexity claim is introduced here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.CompressedCount

/-- Euclidean evaluation with a strictly decreasing natural modulus. -/
def floorSumEval (n M : Nat) (a b : Int) : Int :=
  if _hM : M = 0 then 0 else
    let m : Int := M
    let ar : Int := a % m
    let br : Int := b % m
    let correction : Int :=
      ((a / m) * (n : Int) * ((n : Int) - 1)) / 2 + (b / m) * (n : Int)
    if ar = 0 then correction else
      correction + floorSumEval (((ar * (n : Int) + br) / m).toNat)
        ar.toNat m ((ar * (n : Int) + br) % m)
termination_by M
decreasing_by
  have hpos : 0 < (M : Int) := by omega
  have hlt : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
  have hnonneg : 0 ≤ a % (M : Int) := Int.emod_nonneg a (Int.ne_of_gt hpos)
  omega

/-- The specification at modulus zero agrees with integer division by zero. -/
@[simp] theorem floorSum_modulus_zero (n : Nat) (a b : Int) :
    floorSum n 0 a b = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [floorSum_succ, ih]
    simp

/-- The recursive evaluator equals the original specification for all signed inputs. -/
theorem floorSumEval_eq (n M : Nat) (a b : Int) :
    floorSumEval n M a b = floorSum n (M : Int) a b := by
  induction M using Nat.strongRecOn generalizing n a b with
  | ind M ih =>
    rw [floorSumEval]
    split
    · rename_i hM
      subst M
      simp
    · rename_i hM
      dsimp only
      have hpos : 0 < (M : Int) := by omega
      have har0 : 0 ≤ a % (M : Int) := Int.emod_nonneg a (Int.ne_of_gt hpos)
      have harM : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
      have hbr0 : 0 ≤ b % (M : Int) := Int.emod_nonneg b (Int.ne_of_gt hpos)
      have hbrM : b % (M : Int) < (M : Int) := Int.emod_lt_of_pos b hpos
      have hnorm := floorSum_normalize n (M : Int) a b (Int.ne_of_gt hpos)
      split
      · rename_i har
        have hz := floorSum_normalized_zero_slope n (M : Int) (b % (M : Int)) hbr0 hbrM
        rw [har, hz, Int.add_zero] at hnorm
        exact hnorm.symm
      · rename_i har
        have harpos : 0 < a % (M : Int) := by omega
        have hsmall : (a % (M : Int)).toNat < M := by omega
        have hcast : ((a % (M : Int)).toNat : Int) = a % (M : Int) :=
          Int.toNat_of_nonneg har0
        have hrec := ih (a % (M : Int)).toNat hsmall
          (((a % (M : Int) * (n : Int) + b % (M : Int)) / (M : Int)).toNat)
          (M : Int) ((a % (M : Int) * (n : Int) + b % (M : Int)) % (M : Int))
        rw [hrec, hcast]
        have htranspose := floorSum_transpose n (M : Int)
          (a % (M : Int)) (b % (M : Int)) harpos harM hbr0 hbrM
        rw [← htranspose]
        exact hnorm.symm

/-- The published rectangle count is exactly the difference of two evaluator values. -/
theorem rectangleCount_eq_floorSumEval (n M : Nat) (A B l s t : Int)
    (hM : 0 < M) (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ (M : Int)) :
    (rectangleCount n (M : Int) A B l s t : Int) =
      floorSumEval n M B (A + B * l + (M : Int) - s) -
      floorSumEval n M B (A + B * l + (M : Int) - t) := by
  rw [floorSumEval_eq, floorSumEval_eq]
  exact rectangleCount_eq_floor_sums n (M : Int) A B l s t (by omega) hs0 hst htM

#print axioms floorSumEval
#print axioms floorSumEval_eq
#print axioms rectangleCount_eq_floorSumEval

end ReverseRoutes.CompressedCount
