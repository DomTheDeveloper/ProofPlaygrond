import Std

/-!
# Exact threshold crossings for short integer floor increments

For a positive denominator `D` and an increment `0 ≤ E < D`, an integer
Euclidean quotient increases by exactly one precisely when the original
remainder plus `E` reaches `D`. The original numerator may be negative.

The finite-list theorem counts occurrences, so repeated list elements are
counted with their multiplicity. The crossing interpretation uses the
half-open interval `(x, x + E]`. A zero floor difference does not establish
that a closed geometric interval is empty: a multiple at its lower endpoint
is not a crossing. No geometric coverage or running-time claim is made.
-/

namespace RSA.FloorCrossing

universe u

/-- Exact carry formula, including negative `x` under Euclidean division. -/
theorem floor_difference_eq_indicator (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (x + E) / D - x / D = if D ≤ x % D + E then 1 else 0 := by
  rw [Int.add_ediv_of_pos hD, Int.ediv_eq_zero_of_lt hE hED,
    Int.emod_eq_of_lt hE hED]
  omega

theorem floor_difference_eq_zero_iff (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (x + E) / D - x / D = 0 ↔ x % D + E < D := by
  rw [floor_difference_eq_indicator x D E hD hE hED]
  split <;> omega

theorem floor_difference_eq_one_iff (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (x + E) / D - x / D = 1 ↔ D ≤ x % D + E := by
  rw [floor_difference_eq_indicator x D E hD hE hED]
  split <;> omega

theorem floor_difference_bounds (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    0 ≤ (x + E) / D - x / D ∧ (x + E) / D - x / D ≤ 1 := by
  rw [floor_difference_eq_indicator x D E hD hE hED]
  split <;> omega

/-- Reaching the upper threshold exactly counts as a crossing. -/
theorem threshold_boundary_crosses (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D)
    (hboundary : x % D + E = D) :
    (x + E) / D - x / D = 1 := by
  exact (floor_difference_eq_one_iff x D E hD hE hED).2 (by omega)

/-- A zero increment changes no quotient, even without restrictions on D. -/
@[simp] theorem floor_difference_zero_increment (x D : Int) :
    (x + 0) / D - x / D = 0 := by
  simp

/-- The exact lattice interpretation excludes the lower endpoint. -/
theorem floor_difference_eq_one_iff_half_open_multiple (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (x + E) / D - x / D = 1 ↔
      ∃ k : Int, x < k * D ∧ k * D ≤ x + E := by
  constructor
  · intro hgap
    refine ⟨x / D + 1, ?_, ?_⟩
    · exact Int.lt_ediv_add_one_mul_self x hD
    · apply (Int.le_ediv_iff_mul_le hD).mp
      omega
  · rintro ⟨k, hlo, hhi⟩
    have hquotlo : x / D < k := (Int.ediv_lt_iff_lt_mul hD).2 hlo
    have hquothi : k ≤ (x + E) / D := (Int.le_ediv_iff_mul_le hD).2 hhi
    have hbounds := floor_difference_bounds x D E hD hE hED
    omega

/-- The finite sum is the natural number of threshold crossings, cast to Int.
No hypotheses on the values of `f`, including their signs, are required. -/
theorem sum_floor_difference_eq_count {α : Type u} (xs : List α)
    (f : α → Int) (D E : Int) (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (xs.map (fun a => (f a + E) / D - f a / D)).sum =
      (xs.countP (fun a => decide (D ≤ f a % D + E)) : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons,
      floor_difference_eq_indicator (f a) D E hD hE hED, ih]
    by_cases hcrossing : D ≤ f a % D + E
    · simp [hcrossing]
      omega
    · simp [hcrossing]

/-- A zero sum excludes precisely the listed threshold crossings. -/
theorem sum_floor_difference_eq_zero_iff {α : Type u} (xs : List α)
    (f : α → Int) (D E : Int) (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (xs.map (fun a => (f a + E) / D - f a / D)).sum = 0 ↔
      ∀ a ∈ xs, f a % D + E < D := by
  rw [sum_floor_difference_eq_count xs f D E hD hE hED]
  simp only [Int.natCast_eq_zero, List.countP_eq_zero, Bool.not_eq_true,
    decide_eq_false_iff_not]
  constructor
  · intro h a ha
    have := h a ha
    omega
  · intro h a ha
    have := h a ha
    omega

@[simp] theorem sum_floor_difference_zero_increment {α : Type u}
    (xs : List α) (f : α → Int) (D : Int) :
    (xs.map (fun a => (f a + 0) / D - f a / D)).sum = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, floor_difference_zero_increment, ih]
    rfl

/-- A multiple at the lower endpoint produces no crossing for a short step.
This is why zero floor gap cannot exclude the closed interval's boundary. -/
theorem lower_endpoint_multiple_zero_gap (k D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) (hED : E < D) :
    (k * D + E) / D - (k * D) / D = 0 := by
  apply (floor_difference_eq_zero_iff (k * D) D E hD hE hED).2
  simp only [Int.mul_emod_left, Int.zero_add]
  exact hED

/-- A fully explicit boundary counterexample to inferring that a closed
interval has no multiples solely from a zero floor difference. -/
theorem zero_gap_with_closed_interval_multiple :
    (0 + 1) / (2 : Int) - 0 / 2 = 0 ∧
      ∃ k : Int, 0 ≤ k * 2 ∧ k * 2 ≤ 1 := by
  constructor
  · decide
  · exact ⟨0, by decide, by decide⟩

end RSA.FloorCrossing
