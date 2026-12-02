import RSA.BoundedRecovery.Gap
import RSA.BoundedRecovery.WheelCoverage

/-!
# The factor-gap barrier for the concrete midpoint specification

By Dom the Developer.

This connects the gap inequality, the computed ceiling square root, and the
actual finite wheel count. The ratio hypothesis is explicit. No existence
claim about an infinite family of primes or general factoring lower bound is
hidden in these theorems.
-/

namespace RSA.BoundedRecovery

/-- Strict predecessor-square half of the ceiling-root specification. -/
theorem ceilSqrt_predecessor_square_lt (N : Nat) (hN : 0 < N) :
    ((ceilSqrt N : Int)-1)*((ceilSqrt N : Int)-1) < (N : Int) := by
  by_cases hs : N.sqrt*N.sqrt=N
  · have rpos : 0 < N.sqrt := by
      by_cases hz : N.sqrt=0
      · simp [hz] at hs
        omega
      · omega
    have eq : (N.sqrt : Int)*(N.sqrt : Int)=(N : Int) := by exact_mod_cast hs
    have rp : 0 < (N.sqrt : Int) := by omega
    simp only [ceilSqrt, hs, ite_true]
    grind
  · have lower : N.sqrt*N.sqrt < N := by have := Nat.sqrt_le N; omega
    have hi : (N.sqrt : Int)*(N.sqrt : Int) < (N : Int) := by exact_mod_cast lower
    simp only [ceilSqrt, hs, ite_false, Int.natCast_add, Int.natCast_one]
    simpa using hi

/-- A fixed separated ratio forces a linear lower bound in the smaller factor
for the concrete candidate-prefix count through the designated midpoint.
For composite factors an earlier answer is possible; identifying this prefix
with early-stopping work additionally requires prime-pair uniqueness. -/
theorem wheel_tests_lower_of_ratio (N a p q : Nat)
    (apos : 0<a) (hp : p%2=1) (hq : q%2=1) (hlo : 2≤q)
    (ordered : q≤p) (product : N=p*q)
    (ratio_lower : (a+1)*q≤a*p) (ratio_upper : p≤2*q) :
    q < 3072*a*a*count (wheelAllowed N 128) (ceilSqrt N)
      ((p+q)/2-ceilSqrt N+1) := by
  let x := (p+q)/2
  let s := ceilSqrt N
  let C := count (wheelAllowed N 128) s (x-s+1)
  have coords := odd_midpoint_nat N p q hp hq hlo ordered product
  have start : s≤x := ceilSqrt_minimal N x (by dsimp [x]; omega)
  have Npos : 0<N := by rw [product]; exact Nat.mul_pos (by omega) (by omega)
  have lowerRoot := ceilSqrt_predecessor_square_lt N Npos
  have productInt : (N : Int)=(p : Int)*(q : Int) := by exact_mod_cast product
  have midpointInt : (x : Int)=((p : Int)+(q : Int))/2 := by dsimp [x]
  have ratioInt : ((a : Int)+1)*(q : Int)≤(a : Int)*(p : Int) := by
    exact_mod_cast ratio_lower
  have distance := Gap.ratio_gap_distance (a : Int) (p : Int) (q : Int) (s : Int)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by grind) (by exact_mod_cast ratio_upper)
    (by omega) (by dsimp [s] at *; omega)
  have counted := (true_midpoint_test_bounds N p q hp hq hlo ordered product).1
  change x-s+1≤256*C at counted
  have castCount : ((x-s+1 : Nat) : Int)≤256*(C : Int) := Int.ofNat_le.mpr counted
  have dpos : 0≤(a : Int)*(a : Int) := Int.mul_nonneg (by omega) (by omega)
  have scaled := Int.mul_le_mul_of_nonneg_left castCount dpos
  have result : (q : Int)<3072*(a : Int)*(a : Int)*(C : Int) := by
    have castDiff : ((x-s+1 : Nat) : Int)=(x : Int)-(s : Int)+1 := by omega
    rw [castDiff] at scaled
    rw [← midpointInt] at distance
    grind
  exact Int.ofNat_lt.mp result

/-- The dyadic lower bound on q gives an exponential-in-width candidate bound
on every input satisfying the explicit separated-ratio hypotheses. -/
theorem wheel_tests_dyadic_lower (N a p q n : Nat)
    (apos : 0<a) (hp : p%2=1) (hq : q%2=1) (hlo : 2≤q)
    (ordered : q≤p) (product : N=p*q)
    (ratio_lower : (a+1)*q≤a*p) (ratio_upper : p≤2*q)
    (width_lower : 2^(n-1)≤q) :
    2^(n-1) < 3072*a*a*count (wheelAllowed N 128) (ceilSqrt N)
      ((p+q)/2-ceilSqrt N+1) := by
  exact Nat.lt_of_le_of_lt width_lower
    (wheel_tests_lower_of_ratio N a p q apos hp hq hlo ordered product ratio_lower ratio_upper)

end RSA.BoundedRecovery
