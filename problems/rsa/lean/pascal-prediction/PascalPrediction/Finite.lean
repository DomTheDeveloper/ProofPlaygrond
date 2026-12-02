import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

namespace PascalPrediction.Finite

/-- Bit-packed long division of binary polynomials. Each step cancels the leading
coefficient of the current remainder. For degree nine at most ten steps are needed. -/
def polyRem (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | depth+1, a =>
    if a=0 ∨ Nat.log2 a < Nat.log2 m then a else
      polyRem m depth (a ^^^ (m <<< (Nat.log2 a - Nat.log2 m)))

def possibleFactors := (List.range 30).map (fun i ↦ i+2)
def remainders := possibleFactors.map (fun f ↦ polyRem f 10 529)

theorem no_small_binary_divisor :
    remainders=[1,1,1,2,1,2,1,2,7,3,1,2,5,2,1,2,11,8,13,12,3,2,1,13,15,2,5,8,13,1] ∧ remainders.all (fun r ↦ decide (r ≠ 0))=true := by decide +kernel

/-- The degree argument for testing divisibility through degree four. -/
theorem nine_degree_split (a b : ℕ) (h : a+b=9) : a ≤ 4 ∨ b ≤ 4 := by omega

theorem minimum_wrong_menu (m hits : ℕ)
    (upper : 2*hits ≤ 131072*(131072+m*27))
    (threshold : 51*131072^2 ≤ 100*hits) : 98 ≤ m := by
  change 876173328384 ≤ 100*hits at threshold
  omega

theorem quarter_word_uses_balance : (928+3)/4-1=231 := by decide
theorem sparse_width : (463+8)/9-1=51 ∧ 3*51+2=155 ∧ 16*155=2480 := by decide

#print axioms no_small_binary_divisor
#print axioms minimum_wrong_menu
end PascalPrediction.Finite
