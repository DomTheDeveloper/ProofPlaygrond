import RSA.BoundedRecovery.Certificates

/-!
# An explicit factor-gap lower bound

By Dom the Developer.

This integer form of the paper's gap barrier avoids real square roots. On a
family with 3*q ≤ 2*p and p ≤ 2*q, the distance from a ceiling-square-root
start to the factor midpoint is at least a fixed multiple of q, minus one.
The theorem is conditional on the stated ratio. It neither asserts that
every input has this ratio nor proves a lower bound for general factoring.
-/

namespace RSA.BoundedRecovery.Gap

/-- General integer ratio-gap form. For fixed positive `a`, the hypothesis
`q ≤ a*(p-q)` keeps the factor ratio a fixed distance away from one. -/
theorem ratio_gap_distance (a p q s : Int) (apos : 0 < a)
    (hp : p%2=1) (hq : q%2=1) (qpos : 0 < q)
    (ordered : q ≤ p) (ratio_lower : q ≤ a*(p-q)) (ratio_upper : p ≤ 2*q)
    (start_le : s ≤ (p+q)/2) (start_lower : (s-1)*(s-1) < p*q) :
    q < 12*a*a*((p+q)/2-s+1) := by
  let x := (p+q)/2
  let y := (p-q)/2
  have cx : x-y=q ∧ x+y=p :=
    DifferenceSquares.odd_midpoint_coordinates p q hp hq
  have ynonneg : 0 ≤ y := by omega
  have diff : p-q=2*y := by omega
  have qy : q ≤ 2*a*y := by
    calc
      q ≤ a*(p-q) := ratio_lower
      _ = 2*a*y := by rw [diff]; grind only
  have yy : q*q ≤ 4*a*a*(y*y) := by
    have positive := Int.mul_nonneg (show 0 ≤ 2*a*y-q by omega)
      (show 0 ≤ 2*a*y+q by omega)
    grind
  have product : x*x-y*y = p*q := by grind
  have lower : y*y < (x-s+1)*(x+s-1) := by grind
  have xpos : 0 ≤ x-s+1 := by dsimp [x]; omega
  have upper : x+s-1 ≤ 3*q := by dsimp [x] at *; omega
  have scaled := Int.mul_le_mul_of_nonneg_left upper xpos
  have aa : 0 < 4*a*a := Int.mul_pos (Int.mul_pos (by decide) apos) apos
  have lower_scaled := Int.mul_lt_mul_of_pos_left lower aa
  have upper_scaled := Int.mul_le_mul_of_nonneg_left scaled (Int.le_of_lt aa)
  have result : q*q < (12*a*a*(x-s+1))*q := by grind
  exact (Int.mul_lt_mul_right qpos).mp result

/-- A separated ratio forces linear midpoint-distance work in the smaller factor.
`start_lower` is the strict lower half of a ceiling-square-root certificate. -/
theorem separated_ratio_distance (p q s : Int)
    (hp : p%2=1) (hq : q%2=1) (qpos : 0 < q)
    (ordered : q ≤ p) (ratio_lower : 3*q ≤ 2*p) (ratio_upper : p ≤ 2*q)
    (start_le : s ≤ (p+q)/2) (start_lower : (s-1)*(s-1) < p*q) :
    q < 48*((p+q)/2-s+1) := by
  let x := (p+q)/2
  let y := (p-q)/2
  have coords := DifferenceSquares.odd_midpoint_coordinates p q hp hq
  have cx : x-y=q ∧ x+y=p := coords
  have ynonneg : 0 ≤ y := by omega
  have qy : q ≤ 4*y := by omega
  have yy : q*q ≤ 16*(y*y) := by
    have positive := Int.mul_nonneg (show 0 ≤ 4*y-q by omega)
      (show 0 ≤ 4*y+q by omega)
    grind
  have product : x*x-y*y = p*q := by grind
  have lower : y*y < (x-s+1)*(x+s-1) := by grind
  have xpos : 0 ≤ x-s+1 := by dsimp [x]; omega
  have upper : x+s-1 ≤ 3*q := by dsimp [x] at *; omega
  have scaled := Int.mul_le_mul_of_nonneg_left upper xpos
  have result : q*q < (48*(x-s+1))*q := by grind
  have cancelled := (Int.mul_lt_mul_right qpos).mp result
  exact cancelled

/-- The integer distance remains bounded above by the midpoint itself. -/
theorem distance_upper (p q s : Int) (hstart : 0 ≤ s) (ratio : p ≤ 2*q) :
    2*((p+q)/2-s) ≤ 3*q := by omega

/-- Combining the midpoint lower bound with a fixed-wheel count bound yields
an explicit lower bound on square tests; the supplied bound is proved for the
actual wheel in WheelCoverage, not assumed as a property of all algorithms. -/
theorem separated_ratio_test_lower (p q s : Int) (C : Nat)
    (hp : p%2=1) (hq : q%2=1) (qpos : 0 < q)
    (ordered : q ≤ p) (ratio_lower : 3*q ≤ 2*p) (ratio_upper : p ≤ 2*q)
    (start_le : s ≤ (p+q)/2) (start_lower : (s-1)*(s-1) < p*q)
    (count_bound : (p+q)/2-s+1 ≤ 256*(C : Int)) :
    q < 12288*(C : Int) := by
  have h := separated_ratio_distance p q s hp hq qpos ordered
    ratio_lower ratio_upper start_le start_lower
  omega

end RSA.BoundedRecovery.Gap
