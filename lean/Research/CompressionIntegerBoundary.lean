import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Exact finite boundaries for rational compression exponents

Author: Dom the Developer

For positive u and v, theta = u/v. The four natural-number inequalities below
are common-budget conditions for the displayed cost model on positive inputs.
The algebraic results also cover the indicated degenerate natural-number cases.
Executable schedules supply parameters, not factors of N. No implementation
attaining these factoring charges is asserted.
-/

namespace Research.CompressionIntegerBoundary

/-- All four model terms fit the supplied natural-number budget t. -/
def Budget (u v N r B t : Nat) : Prop :=
  N ≤ t ^ 4 * r ∧ r ^ u ≤ t ^ v ∧ B ≤ t ∧ N ≤ t ^ 2 * B ^ 2 * r

instance (u v N r B t : Nat) : Decidable (Budget u v N r B t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Trial and compression already impose a finite integer power boundary. -/
theorem boundary_from_trial {u v N r t : Nat}
    (trial : N ≤ t ^ 4 * r) (compression : r ^ u ≤ t ^ v) :
    N ^ u ≤ t ^ (4 * u + v) := by
  calc
    N ^ u ≤ (t ^ 4 * r) ^ u := Nat.pow_le_pow_left trial u
    _ = t ^ (4 * u) * r ^ u := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ t ^ (4 * u) * t ^ v := Nat.mul_le_mul_left _ compression
    _ = t ^ (4 * u + v) := (Nat.pow_add _ _ _).symm

theorem collision_envelope {B t : Nat} (baby : B ≤ t) (r : Nat) :
    t ^ 2 * B ^ 2 * r ≤ t ^ 4 * r := by
  calc
    t ^ 2 * B ^ 2 * r ≤ t ^ 2 * t ^ 2 * r :=
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left baby 2))
    _ = t ^ 4 * r := by rw [← Nat.pow_add]

/-- Compression, baby length and collisions impose the same power boundary. -/
theorem boundary_from_collision {u v N r B t : Nat}
    (compression : r ^ u ≤ t ^ v) (baby : B ≤ t)
    (collision : N ≤ t ^ 2 * B ^ 2 * r) :
    N ^ u ≤ t ^ (4 * u + v) :=
  boundary_from_trial (Nat.le_trans collision (collision_envelope baby r)) compression

theorem budget_boundary {u v N r B t : Nat} (h : Budget u v N r B t) :
    N ^ u ≤ t ^ (4 * u + v) := boundary_from_trial h.1 h.2.1

/-- An executable exact-power parameter schedule. -/
def powerSchedule (k u v : Nat) : Nat × Nat × Nat := (k ^ v, k ^ u, k ^ u)

theorem exact_trial (k u v : Nat) :
    (k ^ u) ^ 4 * k ^ v = k ^ (4 * u + v) := by
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm u 4]

theorem exact_compression (k u v : Nat) : (k ^ v) ^ u = (k ^ u) ^ v := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm v u]

theorem exact_collision (k u v : Nat) :
    (k ^ u) ^ 2 * (k ^ u) ^ 2 * k ^ v = k ^ (4 * u + v) := by
  rw [← Nat.pow_add]
  exact exact_trial k u v

/-- Every term is saturated on the exact-power family. -/
theorem power_schedule_feasible (k u v : Nat) :
    Budget u v (k ^ (4 * u + v)) (k ^ v) (k ^ u) (k ^ u) := by
  unfold Budget
  rw [exact_trial, exact_compression, exact_collision]
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem powerSchedule_correct (k u v : Nat) :
    let params := powerSchedule k u v
    Budget u v (k ^ (4 * u + v)) params.1 params.2.1 params.2.2 := by
  exact power_schedule_feasible k u v

/-- Every feasible budget on this family is at least the constructed budget. -/
theorem power_schedule_optimal {k u v r B t : Nat} (hu : 0 < u)
    (h : Budget u v (k ^ (4 * u + v)) r B t) : k ^ u ≤ t := by
  have bound := budget_boundary h
  have exponent : 4 * u + v ≠ 0 := by omega
  apply (Nat.pow_le_pow_iff_left exponent).mp
  calc
    (k ^ u) ^ (4 * u + v) = (k ^ (4 * u + v)) ^ u := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm u (4 * u + v)]
    _ ≤ t ^ (4 * u + v) := bound

theorem no_smaller_power_budget {k u v r B t : Nat} (hu : 0 < u)
    (small : t < k ^ u) : ¬ Budget u v (k ^ (4 * u + v)) r B t := by
  intro h
  exact Nat.not_le_of_lt small (power_schedule_optimal hu h)

/-- Largest family parameter admitted by the compression constraint. -/
def familyLimit (u v t : Nat) : Nat := Nat.nthRoot u (t ^ v)

/-- Exact finite capacity of one common budget, including integer rounding. -/
def capacity (u v t : Nat) : Nat := t ^ 4 * familyLimit u v t

/-- Executable maximal-capacity parameters for a given budget. -/
def capacitySchedule (u v t : Nat) : Nat × Nat × Nat :=
  (familyLimit u v t, t, t)

theorem familyLimit_certificate {u v t : Nat} (hu : u ≠ 0) :
    familyLimit u v t ^ u ≤ t ^ v ∧ t ^ v < (familyLimit u v t + 1) ^ u :=
  ⟨Nat.pow_nthRoot_le (Or.inl hu), Nat.lt_pow_nthRoot_add_one hu _⟩

theorem familyLimit_pos {u v t : Nat} (hu : u ≠ 0) (ht : 0 < t) :
    0 < familyLimit u v t := by
  have h : 1 ≤ familyLimit u v t :=
    (Nat.le_nthRoot_iff hu).mpr (by simpa only [Nat.one_pow] using Nat.one_le_pow v t ht)
  exact h

theorem familyLimit_mono {u v s t : Nat} (hu : u ≠ 0) (hst : s ≤ t) :
    familyLimit u v s ≤ familyLimit u v t := by
  apply (Nat.le_nthRoot_iff hu).mpr
  exact Nat.le_trans (Nat.pow_nthRoot_le (Or.inl hu)) (Nat.pow_le_pow_left hst v)

theorem capacity_mono {u v s t : Nat} (hu : u ≠ 0) (hst : s ≤ t) :
    capacity u v s ≤ capacity u v t :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hst 4) (familyLimit_mono hu hst)

theorem family_le_limit {u v N r B t : Nat} (hu : u ≠ 0)
    (h : Budget u v N r B t) : r ≤ familyLimit u v t :=
  (Nat.le_nthRoot_iff hu).mpr h.2.1

theorem budget_le_capacity {u v N r B t : Nat} (hu : u ≠ 0)
    (h : Budget u v N r B t) : N ≤ capacity u v t :=
  Nat.le_trans h.1 (Nat.mul_le_mul_left _ (family_le_limit hu h))

theorem capacity_schedule_feasible {u v N t : Nat} (hu : u ≠ 0)
    (hN : N ≤ capacity u v t) :
    Budget u v N (familyLimit u v t) t t := by
  refine ⟨hN, Nat.pow_nthRoot_le (Or.inl hu), Nat.le_refl _, ?_⟩
  simpa only [capacity, ← Nat.pow_add] using hN

/-- Exact feasibility, stronger than the relaxed necessary power inequality. -/
theorem feasible_iff_capacity {u v N t : Nat} (hu : u ≠ 0) :
    (∃ r B, Budget u v N r B t) ↔ N ≤ capacity u v t := by
  constructor
  · rintro ⟨r, B, h⟩
    exact budget_le_capacity hu h
  · intro h
    exact ⟨familyLimit u v t, t, capacity_schedule_feasible hu h⟩

theorem capacitySchedule_correct {u v N t : Nat} (hu : u ≠ 0)
    (hN : N ≤ capacity u v t) :
    let params := capacitySchedule u v t
    Budget u v N params.1 params.2.1 params.2.2 :=
  capacity_schedule_feasible hu hN

/-- A predecessor-capacity certificate rules out every smaller integer budget. -/
theorem capacity_predecessor_minimal {u v N r B s t : Nat} (hu : u ≠ 0)
    (below : capacity u v (t - 1) < N) (h : Budget u v N r B s) : t ≤ s := by
  by_contra not_le
  have hst : s ≤ t - 1 := by omega
  have upper : N ≤ capacity u v (t - 1) :=
    Nat.le_trans (budget_le_capacity hu h) (capacity_mono hu hst)
  exact Nat.not_le_of_lt below upper

theorem capacity_minimum_certificate {u v N t : Nat} (hu : u ≠ 0)
    (below : capacity u v (t - 1) < N) (above : N ≤ capacity u v t) :
    Budget u v N (familyLimit u v t) t t ∧
      ∀ r B s, Budget u v N r B s → t ≤ s :=
  ⟨capacity_schedule_feasible hu above, fun _ _ _ h => capacity_predecessor_minimal hu below h⟩

/-- An upper power certificate bounds r without evaluating an integer root. -/
theorem family_le_of_upper_certificate {u v t r R : Nat}
    (compression : r ^ u ≤ t ^ v) (ceiling : t ^ v < (R + 1) ^ u) : r ≤ R := by
  by_contra not_le
  have hr : R + 1 ≤ r := by omega
  have lower := Nat.pow_le_pow_left hr u
  omega

/-- Powers alone certify exact feasibility; no root-search implementation is trusted. -/
theorem feasible_iff_power_certificate {u v N t R : Nat}
    (floor : R ^ u ≤ t ^ v) (ceiling : t ^ v < (R + 1) ^ u) :
    (∃ r B, Budget u v N r B t) ↔ N ≤ t ^ 4 * R := by
  constructor
  · rintro ⟨r, B, h⟩
    exact Nat.le_trans h.1
      (Nat.mul_le_mul_left _ (family_le_of_upper_certificate h.2.1 ceiling))
  · intro hN
    refine ⟨R, t, hN, floor, Nat.le_refl _, ?_⟩
    simpa only [← Nat.pow_add] using hN

/-- An optimal schedule certificate checked entirely by integer powers and inequalities. -/
theorem power_certificate_optimal {u v N t r previousR : Nat}
    (compression : r ^ u ≤ t ^ v)
    (previousCeiling : (t - 1) ^ v < (previousR + 1) ^ u)
    (below : (t - 1) ^ 4 * previousR < N) (above : N ≤ t ^ 4 * r) :
    Budget u v N r t t ∧ ∀ r' B' s, Budget u v N r' B' s → t ≤ s := by
  constructor
  · refine ⟨above, compression, Nat.le_refl _, ?_⟩
    simpa only [← Nat.pow_add] using above
  · intro r' B' s hs
    by_contra not_le
    have hst : s ≤ t - 1 := by omega
    have hr : r' ≤ previousR := family_le_of_upper_certificate
      (Nat.le_trans hs.2.1 (Nat.pow_le_pow_left hst v)) previousCeiling
    have upper : N ≤ (t - 1) ^ 4 * previousR :=
      Nat.le_trans hs.1 (Nat.mul_le_mul (Nat.pow_le_pow_left hst 4) hr)
    exact Nat.not_le_of_lt below upper

theorem capacity_on_power {u v : Nat} (hu : u ≠ 0) (k : Nat) :
    capacity u v (k ^ u) = k ^ (4 * u + v) := by
  unfold capacity familyLimit
  rw [← exact_compression k u v, Nat.nthRoot_pow hu, exact_trial]

/-- Rounding matters even for theta=2/3 in the original exponent range. -/
theorem relaxed_boundary_not_sufficient :
    (33 : Nat) ^ 2 ≤ 2 ^ (4 * 2 + 3) ∧
      ¬ ∃ r B, Budget 2 3 33 r B 2 := by
  constructor
  · decide
  · rw [feasible_iff_capacity (by decide : (2 : Nat) ≠ 0)]
    decide

theorem rounding_example_next_budget : Budget 2 3 33 5 3 3 := by decide

end Research.CompressionIntegerBoundary
