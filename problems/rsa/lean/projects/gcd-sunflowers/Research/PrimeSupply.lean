module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev

/-! The explicit Chebyshev estimate used to put the prime labels below a chosen cutoff. -/

@[expose] public section
namespace SunflowerResearch

theorem prime_count_lower {x : ℝ} (hx : 1 < x) :
    ((x-1)*Real.log 2-Real.log (x+2))/Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  Chebyshev.pi_ge' hx

end SunflowerResearch
