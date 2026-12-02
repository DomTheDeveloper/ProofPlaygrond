import FloorSumEvaluator
import EuclideanDescent

/-!
# The evaluator's exact Euclidean stage count

By Dom the Developer.

`floorSumStages` follows the same modulus branches as `floorSumEval`, counting
one for each positive-modulus call. The branch and next modulus are independent
of summation length and offset. The paired identities below make that alignment
explicit, including both terminal cases.

The bound counts recursive control stages. It does not count individual bit
operations, multiplication/division costs, or any global factor-selection work.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.CompressedCount

/-- One stage for each positive-modulus call of the floor-sum evaluator. -/
def floorSumStages (M : Nat) (a : Int) : Nat :=
  if _hM : M = 0 then 0 else
    let ar : Int := a % (M : Int)
    if ar = 0 then 1 else 1 + floorSumStages ar.toNat (M : Int)
termination_by M
decreasing_by
  have hpos : 0 < (M : Int) := by omega
  have hlt : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
  have hnonneg : 0 ≤ a % (M : Int) := Int.emod_nonneg a (Int.ne_of_gt hpos)
  omega

/-- Modulus zero incurs no positive-modulus stage. -/
@[simp] theorem floorSumStages_zero (a : Int) : floorSumStages 0 a = 0 := by
  rw [floorSumStages]
  simp

/-- The initial positive call adds one to the ordinary Euclidean division count. -/
theorem floorSumStages_eq_euclidean (M : Nat) (a : Int) (hM : 0 < M) :
    floorSumStages M a =
      1 + ReverseCarryCertificates.euclideanSteps M (a % (M : Int)).toNat := by
  induction M using Nat.strongRecOn generalizing a with
  | ind M ih =>
    rw [floorSumStages]
    split
    · rename_i hz
      omega
    · dsimp only
      have hpos : 0 < (M : Int) := by omega
      have har0 : 0 ≤ a % (M : Int) := Int.emod_nonneg a (Int.ne_of_gt hpos)
      have harM : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
      by_cases har : a % (M : Int) = 0
      · simp [har, ReverseCarryCertificates.euclideanSteps_zero]
      · rw [ite_eq_right har]
        have hsmall : (a % (M : Int)).toNat < M := by omega
        have hpositive : 0 < (a % (M : Int)).toNat := by omega
        have hrec := ih (a % (M : Int)).toNat hsmall (M : Int) hpositive
        have hmod : ((M : Int) % ((a % (M : Int)).toNat : Int)).toNat =
            M % (a % (M : Int)).toNat := by
          rfl
        rw [hrec, hmod, ReverseCarryCertificates.euclideanSteps_step M
          (a % (M : Int)).toNat hpositive]

/-- A modulus bounded by `2^k` gives at most `2*k+1` positive-modulus calls. -/
theorem floorSumStages_le_two_pow (k M : Nat) (a : Int) (hM : M ≤ 2 ^ k) :
    floorSumStages M a ≤ 2 * k + 1 := by
  by_cases hz : M = 0
  · subst M
    simp
  · have hpositive : 0 < M := Nat.pos_of_ne_zero hz
    have hpos : 0 < (M : Int) := by omega
    have har0 : 0 ≤ a % (M : Int) := Int.emod_nonneg a (Int.ne_of_gt hpos)
    have harM : a % (M : Int) < (M : Int) := Int.emod_lt_of_pos a hpos
    have hsmall : (a % (M : Int)).toNat < 2 ^ k := by omega
    have hbound := ReverseCarryCertificates.euclideanSteps_lt_two_pow
      k M (a % (M : Int)).toNat hsmall
    rw [floorSumStages_eq_euclidean M a hpositive]
    omega

/-- A symbolic 8192-bit modulus bound gives at most 16385 recursive stages. -/
theorem floorSumStages_8192 (M : Nat) (a : Int) (hM : M ≤ 2 ^ 8192) :
    floorSumStages M a ≤ 16385 := by
  exact floorSumStages_le_two_pow 8192 M a hM

/-- Value and stage count take their zero-modulus branch together. -/
theorem floorSumEval_stages_zero (n : Nat) (a b : Int) :
    (floorSumEval n 0 a b, floorSumStages 0 a) = ((0 : Int), (0 : Nat)) := by
  rw [floorSumEval, floorSumStages]
  simp

/-- A zero slope residue terminates both recurrences at the same positive call. -/
theorem floorSumEval_stages_terminal (n M : Nat) (a b : Int)
    (hM : 0 < M) (har : a % (M : Int) = 0) :
    (floorSumEval n M a b, floorSumStages M a) =
      ((((a / (M : Int)) * (n : Int) * ((n : Int) - 1)) / 2 +
          (b / (M : Int)) * (n : Int)), (1 : Nat)) := by
  rw [floorSumEval, floorSumStages]
  simp [Nat.ne_of_gt hM, har]

/-- The nonterminal evaluator and its stage counter advance to the identical modulus. -/
theorem floorSumEval_stages_step (n M : Nat) (a b : Int)
    (hM : 0 < M) (har : a % (M : Int) ≠ 0) :
    (floorSumEval n M a b, floorSumStages M a) =
      let ar : Int := a % (M : Int)
      let br : Int := b % (M : Int)
      let nextN : Nat := ((ar * (n : Int) + br) / (M : Int)).toNat
      let nextB : Int := (ar * (n : Int) + br) % (M : Int)
      let correction : Int :=
        ((a / (M : Int)) * (n : Int) * ((n : Int) - 1)) / 2 +
          (b / (M : Int)) * (n : Int)
      (correction + floorSumEval nextN ar.toNat (M : Int) nextB,
        1 + floorSumStages ar.toNat (M : Int)) := by
  rw [floorSumEval, floorSumStages]
  simp [Nat.ne_of_gt hM, har]

#print axioms floorSumStages_eq_euclidean
#print axioms floorSumStages_le_two_pow
#print axioms floorSumStages_8192
#print axioms floorSumEval_stages_step

end ReverseRoutes.CompressedCount
