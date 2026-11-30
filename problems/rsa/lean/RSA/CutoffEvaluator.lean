import Std

/-! Arithmetic used by the local order formula and the evaluator theorems.
The analytic, asymptotic and Dirichlet-GRH arguments are in the manuscript. -/
namespace HurwitzCutoff.Evaluator

def geometric (ell : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ell * geometric ell k + 1

theorem conductorNumerator (ell chi : Int) (k : Nat) :
    geometric ell (k+1) - chi * geometric ell k = (ell-chi) * geometric ell k + 1 := by
  simp only [geometric]
  grind

theorem midpointError (lo hi u : Int) (hl : lo ≤ u) (hu : u ≤ hi) :
    -(hi-lo) ≤ lo+hi-2*u ∧ lo+hi-2*u ≤ hi-lo := by omega

theorem dyadicGeometric (a : Nat) : geometric 2 a = (2 : Int)^(a+1) - 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    change 2 * geometric 2 a + 1 = 2^((a+1)+1) - 1
    rw [ih, Int.pow_succ]
    omega

/-- Difference of homogeneous numerators for the map x ↦ (x+N/x)/2. -/
theorem orbitIdentity (x y n : Int) :
    y * (x^2+n) - x * (y^2+n) = (x-y) * (x*y-n) := by grind

theorem squareWitness (u v n : Int) (h : u^2-n = v^2) :
    (u-v)*(u+v) = n := by grind

/-- One accepted candidate makes each prefix count an exact comparison. -/
theorem prefixComparison (candidates : List Nat) (u x : Nat) (passes : Nat → Bool)
    (unique : candidates.filter passes = [u]) :
    ((candidates.filter passes).filter (fun v => decide (v ≤ x))).length =
      (if u ≤ x then 1 else 0) := by
  rw [unique]
  by_cases h : u ≤ x <;> simp [h]

end HurwitzCutoff.Evaluator
