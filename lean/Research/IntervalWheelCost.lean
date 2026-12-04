import Research.IntervalGCD

/-!
# A construction-cost floor for explicit wheel tables and blocks

Author: Dom the Developer

Every full wheel period retains at least one position. A bounded explicit
wheel, block degree, and point count therefore cannot cover an arbitrarily
large interval. The proof concerns the literal representation, including
its wheel table, rather than all evaluators of an interval GCD.
-/

namespace Research.IntervalWheelCost

def survivors (wheel lo : Nat) : Nat → Nat
  | 0 => 0
  | width + 1 =>
    survivors wheel lo width + (if Nat.gcd wheel (lo + width) = 1 then 1 else 0)

theorem survivors_append (wheel lo first second : Nat) :
    survivors wheel lo (first + second) =
      survivors wheel lo first + survivors wheel (lo + first) second := by
  induction second with
  | zero => simp [survivors]
  | succ second ih =>
    rw [Nat.add_succ, survivors, survivors, ih, Nat.add_assoc, Nat.add_assoc]

theorem survivors_periodic (wheel lo width : Nat) :
    survivors wheel (lo + wheel) width = survivors wheel lo width := by
  induction width with
  | zero => rfl
  | succ width ih =>
    simp only [survivors, ih]
    simp only [show lo + wheel + width = 1 * wheel + (lo + width) by omega,
      Nat.gcd_mul_right_add_right]

private theorem interval_has_unit (wheel lo : Nat) (positive : 0 < wheel) :
    ∃ x, lo ≤ x ∧ x < lo + wheel ∧ Nat.gcd wheel x = 1 := by
  by_cases wheelOne : wheel = 1
  · subst wheel
    exact ⟨lo, Nat.le_refl _, by omega, Nat.gcd_one_left _⟩
  · let q := lo / wheel
    let r := lo % wheel
    have residue : r < wheel := Nat.mod_lt _ positive
    have position : r + wheel * q = lo := Nat.mod_add_div _ _
    by_cases early : r ≤ 1
    · refine ⟨wheel * q + 1, by omega, by omega, ?_⟩
      simp
    · refine ⟨wheel * (q + 1) + 1, ?_, ?_, ?_⟩
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · rw [Nat.mul_add, Nat.mul_one]
        omega
      · simp

private theorem survives_of_unit {wheel lo width x : Nat}
    (low : lo ≤ x) (high : x < lo + width) (unit : Nat.gcd wheel x = 1) :
    1 ≤ survivors wheel lo width := by
  induction width with
  | zero => omega
  | succ width ih =>
    unfold survivors
    by_cases inside : x < lo + width
    · have positive := ih inside
      omega
    · have equal : lo + width = x := by omega
      rw [equal, ite_eq_left unit]
      omega

theorem full_period_survives (wheel lo : Nat) (positive : 0 < wheel) :
    1 ≤ survivors wheel lo wheel := by
  obtain ⟨x, low, high, unit⟩ := interval_has_unit wheel lo positive
  exact survives_of_unit low high unit

theorem full_period_count (wheel lo blocks : Nat) :
    survivors wheel (lo + wheel * blocks) wheel = survivors wheel lo wheel := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, survivors_periodic, ih]

theorem full_period_count_translation (wheel lo : Nat) :
    survivors wheel lo wheel = survivors wheel 0 wheel := by
  induction lo with
  | zero => rfl
  | succ lo ih =>
    have whole := survivors_append wheel lo wheel 1
    have shifted := survivors_append wheel lo 1 wheel
    rw [survivors_periodic] at whole
    rw [Nat.add_comm 1 wheel] at shifted
    have next : survivors wheel (lo + 1) wheel = survivors wheel lo wheel := by omega
    exact next.trans ih

theorem survivors_ge_period_density (wheel lo width : Nat) :
    width / wheel * survivors wheel lo wheel ≤ survivors wheel lo width := by
  have blocksCount (blocks : Nat) :
      survivors wheel lo (wheel * blocks) = blocks * survivors wheel lo wheel := by
    induction blocks with
    | zero => simp [survivors]
    | succ blocks ih =>
      rw [Nat.mul_succ, survivors_append, full_period_count, ih, Nat.succ_mul]
  have partition : width = wheel * (width / wheel) + width % wheel := by
    simpa only [Nat.add_comm] using (Nat.mod_add_div width wheel).symm
  rw [partition, survivors_append]
  rw [← partition]
  rw [blocksCount]
  omega

theorem survivors_ge_full_periods (wheel lo width : Nat) (positive : 0 < wheel) :
    width / wheel ≤ survivors wheel lo width := by
  have positiveCount := full_period_survives wheel lo positive
  have below := Nat.mul_le_mul_left (width / wheel) positiveCount
  rw [Nat.mul_one] at below
  exact Nat.le_trans below (survivors_ge_period_density wheel lo width)

/-- Explicit wheel enumeration and scalar survivor processing cannot both fit
inside a cap much smaller than the square root of the original width. -/
theorem width_lt_scalar_cap {wheel lo width cap : Nat} (positive : 0 < wheel)
    (wheelCap : wheel ≤ cap) (survivorCap : survivors wheel lo width ≤ cap) :
    width < cap * (cap + 1) := by
  have periods := survivors_ge_full_periods wheel lo width positive
  have below : width < (cap + 1) * wheel :=
    (Nat.div_lt_iff_lt_mul positive).mp (by omega)
  rw [Nat.mul_comm (cap + 1) wheel] at below
  exact Nat.lt_of_lt_of_le below (Nat.mul_le_mul_right _ wheelCap)

/-- If the wheel table, block size and point count are each at most C, the
interval width is below C^2(C+1), even before polynomial arithmetic. -/
theorem width_lt_batched_cap {wheel lo width size blocks tail cap : Nat}
    (positive : 0 < wheel) (wheelCap : wheel ≤ cap)
    (partition : survivors wheel lo width = size * blocks + tail) (remainder : tail < size)
    (degreeCap : size ≤ cap) (pointCap : blocks ≤ cap) :
    width < cap * (cap * (cap + 1)) := by
  have candidateBound := Research.IntervalGCD.blocked_width_lt_of_cap
    partition remainder degreeCap pointCap
  have periods := survivors_ge_full_periods wheel lo width positive
  have below : width < (cap * (cap + 1)) * wheel :=
    (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_of_le_of_lt periods candidateBound)
  rw [Nat.mul_comm (cap * (cap + 1)) wheel] at below
  exact Nat.lt_of_lt_of_le below (Nat.mul_le_mul_right _ wheelCap)

/-- A supplied full-period density certifies a sharper width bound, including
one potentially incomplete endpoint period. -/
theorem width_lt_density_cap {wheel lo width size blocks tail cap inverseDensity : Nat}
    (positive : 0 < wheel)
    (density : wheel ≤ inverseDensity * survivors wheel lo wheel)
    (partition : survivors wheel lo width = size * blocks + tail) (remainder : tail < size)
    (degreeCap : size ≤ cap) (pointCap : blocks ≤ cap) :
    width < wheel + inverseDensity * (cap * (cap + 1)) := by
  have candidateBound := Research.IntervalGCD.blocked_width_lt_of_cap
    partition remainder degreeCap pointCap
  have densityBound := Nat.mul_le_mul_right (width / wheel) density
  rw [Nat.mul_assoc, Nat.mul_comm (survivors wheel lo wheel)] at densityBound
  have full := Nat.le_trans densityBound
    (Nat.mul_le_mul_left inverseDensity (survivors_ge_period_density wheel lo width))
  have capBound := Nat.le_trans full (Nat.mul_le_mul_left inverseDensity (Nat.le_of_lt candidateBound))
  have offset := Nat.mod_lt width positive
  have exactWidth := Nat.mod_add_div width wheel
  omega

/-! The fixed wheel 210 retains 48 residues per period. Its integer density
factor of 5 gives a concrete version of the preceding bound. -/
set_option maxRecDepth 4096 in
theorem wheel210_count (lo : Nat) : survivors 210 lo 210 = 48 := by
  rw [full_period_count_translation]
  decide

theorem width_lt_wheel210_cap {lo width size blocks tail cap : Nat}
    (partition : survivors 210 lo width = size * blocks + tail) (remainder : tail < size)
    (degreeCap : size ≤ cap) (pointCap : blocks ≤ cap) :
    width < 210 + 5 * (cap * (cap + 1)) :=
  width_lt_density_cap (by decide) (by rw [wheel210_count]; decide)
    partition remainder degreeCap pointCap

end Research.IntervalWheelCost

#print axioms Research.IntervalWheelCost.survivors_ge_full_periods
#print axioms Research.IntervalWheelCost.width_lt_scalar_cap
#print axioms Research.IntervalWheelCost.width_lt_batched_cap
#print axioms Research.IntervalWheelCost.width_lt_density_cap
#print axioms Research.IntervalWheelCost.width_lt_wheel210_cap
