import RSA.BoundedRecovery.WheelCoverage
import RSA.BoundedRecovery.AffineUniqueness
import RSA.BoundedRecovery.GapCoverage

/-!
# Exact prime recovery and actual first-answer square-test lower bounds

By Dom the Developer.

Prime-pair uniqueness identifies the designated midpoint with the first answer
of the finite mathematical scan. This closes the distinction between a count
through a chosen factor pair and the square tests performed before stopping.
`Affine.IsPrime` is the elementary positive-divisor definition, not an axiom.
The lower bounds remain conditional on the explicit separated-ratio promise.
-/

namespace RSA.BoundedRecovery.PrimeWheel

/-- Every accepted nontrivial ordered split is the original ordered prime pair. -/
theorem accepted_factors (N p q x : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q) (order : q≤p)
    (product : N=p*q) (hit : midpointAccept N x = true) :
    midpointFactors N x = (p,q) := by
  have sound := midpoint_accept_sound N x hit
  dsimp only at sound
  obtain ⟨hr,hs⟩ := Affine.prime_pair_unique p q
    (midpointFactors N x).1 (midpointFactors N x).2 hp hq order
    (by omega) sound.1 sound.2.1 (sound.2.2.trans product)
  exact Prod.ext hr hs

/-- No other midpoint can be accepted for this product of two primes. -/
theorem accepted_midpoint (N p q x : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q) (order : q≤p)
    (product : N=p*q) (hit : midpointAccept N x = true) :
    x=(p+q)/2 := by
  have pair := accepted_factors N p q x hp hq order product hit
  have small := ((midpointAccept_iff N x).1 hit).2.2
  have big : x+(x*x-N).sqrt=p := congrArg Prod.fst pair
  have little : x-(x*x-N).sqrt=q := congrArg Prod.snd pair
  omega

/-- Any first answer of the finite scan is the true prime-pair midpoint. -/
theorem returned_midpoint (N p q s W x : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q) (order : q≤p)
    (product : N=p*q) (found : finiteFermatScan N s W = some x) :
    x=(p+q)/2 := by
  have hit := List.find?_some found
  have accepted := (Bool.and_eq_true_iff.mp hit).2
  exact accepted_midpoint N p q x hp hq order product accepted

/-- An interval containing the true midpoint returns exactly that midpoint. -/
theorem scan_exact_midpoint (N p q s W : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (lo : s≤(p+q)/2) (hi : (p+q)/2<s+W) :
    finiteFermatScan N s W = some ((p+q)/2) := by
  have success := finite_scan_complete N s W ((p+q)/2) lo hi
    (true_midpoint_passes_wheel N p q podd qodd hq.1 order product)
    (true_midpoint_accepted N p q podd qodd hq.1 order product)
  cases found : finiteFermatScan N s W with
  | none => simp [found] at success
  | some x =>
      exact congrArg some (returned_midpoint N p q s W x hp hq order product found)

/-- The actual early-stopping test count is the designated midpoint prefix. -/
theorem square_tests_eq_prefix (N p q s W : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (lo : s≤(p+q)/2) (hi : (p+q)/2<s+W) :
    wheelSquareTests N s W = count (wheelAllowed N 128) s ((p+q)/2-s+1) := by
  unfold wheelSquareTests
  rw [scan_exact_midpoint N p q s W hp hq podd qodd order product lo hi]
  have length : (p+q)/2+1-s=(p+q)/2-s+1 := by omega
  simp only [length]

/-- At the computed ceiling-root start, the start-bound hypothesis is automatic. -/
theorem square_tests_eq_true_prefix (N p q W : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (reach : (p+q)/2<ceilSqrt N+W) :
    wheelSquareTests N (ceilSqrt N) W =
      count (wheelAllowed N 128) (ceilSqrt N) ((p+q)/2-ceilSqrt N+1) := by
  have gap := (odd_midpoint_nat N p q podd qodd hq.1 order product).2.2
  have start := ceilSqrt_minimal N ((p+q)/2) (by omega)
  exact square_tests_eq_prefix N p q (ceilSqrt N) W
    hp hq podd qodd order product start reach

/-- A separated factor ratio forces a lower bound on actual first-answer work. -/
theorem actual_tests_lower_of_ratio (N a p q W : Nat)
    (apos : 0<a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ratio_lower : (a+1)*q≤a*p) (ratio_upper : p≤2*q)
    (reach : (p+q)/2<ceilSqrt N+W) :
    q < 3072*a*a*wheelSquareTests N (ceilSqrt N) W := by
  rw [square_tests_eq_true_prefix N p q W hp hq podd qodd order product reach]
  exact wheel_tests_lower_of_ratio N a p q apos podd qodd hq.1
    order product ratio_lower ratio_upper

/-- The corresponding dyadic lower bound is on actual early-stopping tests. -/
theorem actual_tests_dyadic_lower (N a p q n W : Nat)
    (apos : 0<a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ratio_lower : (a+1)*q≤a*p) (ratio_upper : p≤2*q)
    (width_lower : 2^(n-1)≤q) (reach : (p+q)/2<ceilSqrt N+W) :
    2^(n-1) < 3072*a*a*wheelSquareTests N (ceilSqrt N) W := by
  exact Nat.lt_of_le_of_lt width_lower
    (actual_tests_lower_of_ratio N a p q W apos hp hq podd qodd
      order product ratio_lower ratio_upper reach)

/-- The public interval includes the unique prime-pair midpoint. -/
theorem public_interval_contains_midpoint (N p q ell h : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ellpos : 0<ell) (qlo : ell≤q) (phi : p≤h) :
    ceilSqrt N≤(p+q)/2 ∧ (p+q)/2<ceilSqrt N+
      (midpointStop N (publicOddLower N ell h)+1-ceilSqrt N) := by
  obtain ⟨positive,bound⟩ := public_odd_lower_valid N p q ell h
    (by have := hp.1; omega) ellpos qlo phi qodd product
  obtain ⟨start,stop⟩ := true_midpoint_in_bounds N p q (publicOddLower N ell h)
    podd qodd hq.1 order product positive bound
  exact ⟨start,by omega⟩

/-- Exact first answer for the public factor-size-bounded scan. -/
theorem public_scan_exact (N p q ell h : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ellpos : 0<ell) (qlo : ell≤q) (phi : p≤h) :
    publicFermatScan N ell h = some ((p+q)/2) := by
  have bounds := public_interval_contains_midpoint N p q ell h hp hq
    podd qodd order product ellpos qlo phi
  exact scan_exact_midpoint N p q _ _ hp hq podd qodd order product bounds.1 bounds.2

/-- Square-test work of the actual public interval through its first answer. -/
def publicSquareTests (N ell h : Nat) : Nat :=
  wheelSquareTests N (ceilSqrt N)
    (midpointStop N (publicOddLower N ell h)+1-ceilSqrt N)

theorem public_square_tests_eq_prefix (N p q ell h : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ellpos : 0<ell) (qlo : ell≤q) (phi : p≤h) :
    publicSquareTests N ell h =
      count (wheelAllowed N 128) (ceilSqrt N) ((p+q)/2-ceilSqrt N+1) := by
  have bounds := public_interval_contains_midpoint N p q ell h hp hq
    podd qodd order product ellpos qlo phi
  exact square_tests_eq_true_prefix N p q _ hp hq podd qodd order product bounds.2

/-- Actual first-answer work of the public scan obeys the separated-ratio bound. -/
theorem public_actual_tests_lower (N a p q ell h : Nat)
    (apos : 0<a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (ellpos : 0<ell) (qlo : ell≤q) (phi : p≤h)
    (ratio_lower : (a+1)*q≤a*p) (ratio_upper : p≤2*q) :
    q < 3072*a*a*publicSquareTests N ell h := by
  rw [public_square_tests_eq_prefix N p q ell h hp hq podd qodd order product ellpos qlo phi]
  exact wheel_tests_lower_of_ratio N a p q apos podd qodd hq.1
    order product ratio_lower ratio_upper

/-- Exact first answer under the paper's same-width promise. -/
theorem same_width_scan_exact (N n p q : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (qlo : 2^(n-1)≤q) (phi : p<2^n) :
    sameWidthFermatScan N n = some ((p+q)/2) := by
  exact public_scan_exact N p q (2^(n-1)) (2^n-1) hp hq
    podd qodd order product (Nat.pow_pos (by decide)) qlo (by omega)

/-- N-only factor recovery in the finite mathematical specification. -/
def recoverFromProduct (N : Nat) : Option (Nat × Nat) :=
  (sameWidthFermatScan N (Costs.factorWidth (Costs.bitLength N))).map (midpointFactors N)

/-- N alone determines all width and interval parameters; the prime pair and
its width appear only in the correctness promise, not as procedure inputs. -/
theorem product_only_exact_recovery (N n p q : Nat)
    (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (plo : 2^(n-1)≤p) (phi : p<2^n)
    (qlo : 2^(n-1)≤q) (qhi : q<2^n) :
    recoverFromProduct N = some (p,q) := by
  have hn := Affine.prime_width_at_least_two n q hq qhi
  have width : Costs.factorWidth (Costs.bitLength N)=n := by
    rw [product]
    exact Costs.equal_factor_width_from_product n p q (by omega) plo phi qlo qhi
  unfold recoverFromProduct
  rw [width, same_width_scan_exact N n p q hp hq podd qodd order product qlo phi]
  exact congrArg some (accepted_factors N p q ((p+q)/2) hp hq order product
    (true_midpoint_accepted N p q podd qodd hq.1 order product))

/-- Actual square-test work of the N-only finite specification. -/
def squareTestsFromProduct (N : Nat) : Nat :=
  let n := Costs.factorWidth (Costs.bitLength N)
  publicSquareTests N (2^(n-1)) (2^n-1)

/-- Equal factor widths entail the ratio upper bound used in the gap theorem. -/
theorem same_width_ratio_upper (n p q : Nat) (hn : 0<n)
    (qlo : 2^(n-1)≤q) (phi : p<2^n) : p≤2*q := by
  have step : 2^n=2*2^(n-1) := by
    have index : n=(n-1)+1 := by omega
    calc
      2^n = 2^((n-1)+1) := by rw [← index]
      _ = 2*2^(n-1) := by rw [Nat.pow_succ]; grind
  have lower := Nat.mul_le_mul_left 2 qlo
  rw [step] at phi
  omega

/-- The separated-ratio lower bound applies to the actual N-only scan. -/
theorem product_only_actual_tests_lower (N a n p q : Nat)
    (apos : 0<a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (plo : 2^(n-1)≤p) (phi : p<2^n)
    (qlo : 2^(n-1)≤q) (qhi : q<2^n)
    (ratio_lower : (a+1)*q≤a*p) :
    q < 3072*a*a*squareTestsFromProduct N := by
  have hn := Affine.prime_width_at_least_two n q hq qhi
  have width : Costs.factorWidth (Costs.bitLength N)=n := by
    rw [product]
    exact Costs.equal_factor_width_from_product n p q (by omega) plo phi qlo qhi
  unfold squareTestsFromProduct
  rw [width]
  exact public_actual_tests_lower N a p q (2^(n-1)) (2^n-1) apos hp hq
    podd qodd order product (Nat.pow_pos (by decide)) qlo (by omega)
    ratio_lower (same_width_ratio_upper n p q (by omega) qlo phi)

/-- For each fixed ratio parameter `a`, actual work has an exponential-in-width
lower bound on the promised prime inputs. This does not prove an infinite
family of such prime inputs exists. -/
theorem product_only_actual_tests_dyadic_lower (N a n p q : Nat)
    (apos : 0<a) (hp : Affine.IsPrime p) (hq : Affine.IsPrime q)
    (podd : p%2=1) (qodd : q%2=1) (order : q≤p) (product : N=p*q)
    (plo : 2^(n-1)≤p) (phi : p<2^n)
    (qlo : 2^(n-1)≤q) (qhi : q<2^n)
    (ratio_lower : (a+1)*q≤a*p) :
    2^(n-1) < 3072*a*a*squareTestsFromProduct N := by
  exact Nat.lt_of_le_of_lt qlo
    (product_only_actual_tests_lower N a n p q apos hp hq
      podd qodd order product plo phi qlo qhi ratio_lower)

end RSA.BoundedRecovery.PrimeWheel
