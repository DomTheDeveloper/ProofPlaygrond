module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

/-!
# Construction-inclusive scalar bounds for balanced bilinear regrouping

For positive natural dimensions `A ≤ B`, choose the block size
`s = sqrt (B / A)`. Euclidean division writes `B = s * t + e` with `e < s`.
The resulting polynomial degree `D = A * s`, evaluation count `t`, and
remaining factor count `A * e` obey a combined square bound below `16 * A * B`.

These quantities count factors and evaluation locations. The statements do
not identify their sum with machine running time or polynomial-arithmetic
bit complexity.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- A balanced positive block size for an ordered pair of positive dimensions. -/
def bilinearBalancedBlockSize (A B : Nat) : Nat :=
  Nat.sqrt (B / A)

/-- The number of polynomial factors, evaluation locations, and tail factors
in the balanced regrouping, counted together. -/
def bilinearBalancedScalarCount (A B : Nat) : Nat :=
  A * bilinearBalancedBlockSize A B + B / bilinearBalancedBlockSize A B +
    A * (B % bilinearBalancedBlockSize A B)

/-- Ordered positive dimensions give a nonzero block size. -/
theorem bilinearBalancedBlockSize_pos (A B : Nat)
    (positiveA : 0 < A) (ordered : A ≤ B) :
    0 < bilinearBalancedBlockSize A B := by
  exact Nat.sqrt_pos.mpr (Nat.div_pos ordered positiveA)

/-- Every column belongs either to a full block or to the Euclidean tail. -/
theorem bilinearBalanced_division (A B : Nat) :
    B = bilinearBalancedBlockSize A B * (B / bilinearBalancedBlockSize A B) +
      B % bilinearBalancedBlockSize A B := by
  exact (Nat.div_add_mod B (bilinearBalancedBlockSize A B)).symm

/-- The tail has fewer columns than one full block. -/
theorem bilinearBalanced_remainder_lt (A B : Nat)
    (positiveA : 0 < A) (ordered : A ≤ B) :
    B % bilinearBalancedBlockSize A B < bilinearBalancedBlockSize A B := by
  exact Nat.mod_lt B (bilinearBalancedBlockSize_pos A B positiveA ordered)

/-- The square of the number of factors needed to construct one block
polynomial is at most the original rectangular size. -/
theorem bilinearBalanced_degree_sq_le (A B : Nat) :
    (A * bilinearBalancedBlockSize A B) ^ 2 ≤ A * B := by
  have sqrtBound := Nat.sqrt_le' (B / A)
  have dividedBound := Nat.mul_div_le B A
  have blockBound : A * bilinearBalancedBlockSize A B ^ 2 ≤ B := by
    exact (Nat.mul_le_mul_left A sqrtBound).trans dividedBound
  have squaredBound := Nat.mul_le_mul_left A blockBound
  nlinarith only [squaredBound]

/-- The square of the number of full blocks is below four times the original
rectangular size. -/
theorem bilinearBalanced_evaluations_sq_lt (A B : Nat)
    (positiveA : 0 < A) (ordered : A ≤ B) :
    (B / bilinearBalancedBlockSize A B) ^ 2 < 4 * (A * B) := by
  let s := bilinearBalancedBlockSize A B
  let t := B / s
  have positiveS : 0 < s := bilinearBalancedBlockSize_pos A B positiveA ordered
  have sqrtSuccessor : B / A < (s + 1) ^ 2 := by
    exact Nat.lt_succ_sqrt' (B / A)
  have upperB : B < (s + 1) ^ 2 * A :=
    (Nat.div_lt_iff_lt_mul positiveA).mp sqrtSuccessor
  have successorBound : (s + 1) ^ 2 ≤ 4 * s ^ 2 := by
    nlinarith only [positiveS]
  have wideUpperB : B < 4 * A * s ^ 2 := by
    have multiplied := Nat.mul_le_mul_right A successorBound
    nlinarith only [upperB, multiplied]
  have blockProduct : s * t ≤ B := Nat.mul_div_le B s
  have evaluationBound : t < 4 * A * s := by
    apply (Nat.mul_lt_mul_left positiveS).mp
    nlinarith only [blockProduct, wideUpperB]
  have blockAtMost : s ≤ B :=
    (Nat.sqrt_le_self (B / A)).trans (Nat.div_le_self B A)
  have positiveT : 0 < t := Nat.div_pos blockAtMost positiveS
  have productBound := Nat.mul_lt_mul_of_pos_right evaluationBound positiveT
  have totalBound := Nat.mul_le_mul_left (4 * A) blockProduct
  change t ^ 2 < 4 * (A * B)
  nlinarith only [productBound, totalBound]

/-- The remaining factors are fewer than those in the constructed polynomial. -/
theorem bilinearBalanced_tail_lt (A B : Nat)
    (positiveA : 0 < A) (ordered : A ≤ B) :
    A * (B % bilinearBalancedBlockSize A B) < A * bilinearBalancedBlockSize A B := by
  exact (Nat.mul_lt_mul_left positiveA).mpr
    (bilinearBalanced_remainder_lt A B positiveA ordered)

/-- Including the factors that construct the polynomial, the full-block
evaluation locations, and all remaining factors still gives a scalar count
whose square is below sixteen times the original rectangular size. -/
theorem bilinearBalancedScalarCount_sq_lt (A B : Nat)
    (positiveA : 0 < A) (ordered : A ≤ B) :
    bilinearBalancedScalarCount A B ^ 2 < 16 * (A * B) := by
  let D := A * bilinearBalancedBlockSize A B
  let t := B / bilinearBalancedBlockSize A B
  let tail := A * (B % bilinearBalancedBlockSize A B)
  have degreeBound : D ^ 2 ≤ A * B := bilinearBalanced_degree_sq_le A B
  have evaluationBound : t ^ 2 < 4 * (A * B) :=
    bilinearBalanced_evaluations_sq_lt A B positiveA ordered
  have tailBound : tail < D := bilinearBalanced_tail_lt A B positiveA ordered
  have degreeBoundInt : (D : Int) ^ 2 ≤ (A : Int) * B := by
    exact_mod_cast degreeBound
  have evaluationBoundInt : (t : Int) ^ 2 < 4 * ((A : Int) * B) := by
    exact_mod_cast evaluationBound
  have tailBoundInt : (tail : Int) < D := by exact_mod_cast tailBound
  have degreeNonnegative : (0 : Int) ≤ D := by positivity
  have evaluationNonnegative : (0 : Int) ≤ t := by positivity
  have tailNonnegative : (0 : Int) ≤ tail := by positivity
  have differenceSquare := sq_nonneg (2 * (D : Int) - (t : Int))
  have sumBound : ((D : Int) + t + tail) ^ 2 < 16 * ((A : Int) * B) := by
    nlinarith only [degreeBoundInt, evaluationBoundInt, tailBoundInt,
      degreeNonnegative, evaluationNonnegative, tailNonnegative, differenceSquare]
  change (D + t + tail) ^ 2 < 16 * (A * B)
  exact_mod_cast sumBound

end QuadraticResidueStructure
