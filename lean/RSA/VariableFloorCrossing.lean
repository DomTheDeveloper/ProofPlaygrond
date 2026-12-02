import RSA.FloorCrossing

/-!
# Signed and point-dependent floor increments

An arbitrary signed increment splits into its Euclidean quotient and a single
carry from its nonnegative remainder. The finite-list identities permit both
increments and positive denominators to depend on the listed point. No bound
on the degree, magnitude, or sign of the numerator function is assumed.

For nonnegative increments, a zero floor difference is equivalent to the
absence of multiples in the half-open interval `(x, x + E]`, without a
short-step restriction. A closed interval still requires a separate check of
its lower endpoint. These are exact arithmetic identities and exclusion
criteria; no fast evaluator of the finite sums is supplied or asserted.
-/

namespace RSA.VariableFloorCrossing

universe u

/-- Arbitrary signed increments contribute a quotient plus one remainder carry. -/
theorem floor_difference_eq_quotient_add_indicator (x D E : Int) (hD : 0 < D) :
    (x + E) / D - x / D =
      E / D + if D ≤ x % D + E % D then 1 else 0 := by
  rw [Int.add_ediv_of_pos hD]
  omega

/-- The quotient of the signed increment bounds the difference to one unit. -/
theorem floor_difference_quotient_bounds (x D E : Int) (hD : 0 < D) :
    E / D ≤ (x + E) / D - x / D ∧
      (x + E) / D - x / D ≤ E / D + 1 := by
  rw [floor_difference_eq_quotient_add_indicator x D E hD]
  split <;> omega

/-- Exact telescoping holds for all signed increments and all denominators. -/
theorem floor_difference_cocycle (x D E F : Int) :
    (x + (E + F)) / D - x / D =
      ((x + E) / D - x / D) +
        ((x + E + F) / D - (x + E) / D) := by
  simp only [Int.add_assoc]
  omega

/-- Reversing a step reverses its signed floor difference. -/
theorem floor_difference_reverse (x D E : Int) :
    (x + E) / D - x / D =
      -((x + E + -E) / D - (x + E) / D) := by
  have h : x + E + -E = x := by omega
  rw [h]
  omega

theorem floor_difference_nonnegative (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) : 0 ≤ (x + E) / D - x / D := by
  have h := Int.ediv_le_ediv hD (show x ≤ x + E by omega)
  omega

theorem floor_difference_nonpositive (x D E : Int)
    (hD : 0 < D) (hE : E ≤ 0) : (x + E) / D - x / D ≤ 0 := by
  have h := Int.ediv_le_ediv hD (show x + E ≤ x by omega)
  omega

/-- A positive difference is equivalent to a multiple in the forward interval.
This equivalence itself also holds for signed increments: a reversed interval
contains no such multiple and cannot have a positive difference. -/
theorem floor_difference_pos_iff_half_open_multiple (x D E : Int)
    (hD : 0 < D) :
    0 < (x + E) / D - x / D ↔
      ∃ k : Int, x < k * D ∧ k * D ≤ x + E := by
  constructor
  · intro hgap
    refine ⟨x / D + 1, Int.lt_ediv_add_one_mul_self x hD, ?_⟩
    apply (Int.le_ediv_iff_mul_le hD).mp
    omega
  · rintro ⟨k, hlo, hhi⟩
    have hquotlo : x / D < k := (Int.ediv_lt_iff_lt_mul hD).2 hlo
    have hquothi : k ≤ (x + E) / D := (Int.le_ediv_iff_mul_le hD).2 hhi
    omega

/-- No short-step assumption is needed. The left endpoint remains excluded. -/
theorem floor_difference_eq_zero_iff_no_half_open_multiple (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) :
    (x + E) / D - x / D = 0 ↔
      ¬ ∃ k : Int, x < k * D ∧ k * D ≤ x + E := by
  have nonnegative := floor_difference_nonnegative x D E hD hE
  have positive := floor_difference_pos_iff_half_open_multiple x D E hD
  constructor
  · intro zero multiple
    have := positive.mpr multiple
    omega
  · intro absent
    have hnot : ¬ 0 < (x + E) / D - x / D := by
      intro hpos
      exact absent (positive.mp hpos)
    omega

/-- A closed interval is empty of multiples precisely when its floor gap
vanishes and the lower endpoint is not itself a multiple. This also covers
the degenerate interval `E = 0`. -/
theorem closed_interval_empty_iff (x D E : Int)
    (hD : 0 < D) (hE : 0 ≤ E) :
    (¬ ∃ k : Int, x ≤ k * D ∧ k * D ≤ x + E) ↔
      (x + E) / D - x / D = 0 ∧ ¬ D ∣ x := by
  have halfOpen := floor_difference_eq_zero_iff_no_half_open_multiple x D E hD hE
  constructor
  · intro absent
    constructor
    · apply halfOpen.mpr
      rintro ⟨k, hlo, hhi⟩
      exact absent ⟨k, Int.le_of_lt hlo, hhi⟩
    · rintro ⟨k, hmultiple⟩
      have hleft : x = k * D := by simpa [Int.mul_comm] using hmultiple
      exact absent ⟨k, by omega, by omega⟩
  · rintro ⟨zero, lowerNotMultiple⟩ ⟨k, hlo, hhi⟩
    by_cases strict : x < k * D
    · exact halfOpen.mp zero ⟨k, strict, hhi⟩
    · apply lowerNotMultiple
      refine ⟨k, ?_⟩
      have hleft : x = k * D := by omega
      simpa [Int.mul_comm] using hleft

/-- Arbitrary point-dependent denominators and signed increments. Positivity
is required only at points actually occurring in the finite list. Multiplicity
is retained in both sums and in the carry count. -/
theorem sum_floor_difference_eq_quotients_add_count {α : Type u}
    (xs : List α) (f D E : α → Int) (hD : ∀ a ∈ xs, 0 < D a) :
    (xs.map (fun a => (f a + E a) / D a - f a / D a)).sum =
      (xs.map (fun a => E a / D a)).sum +
        (xs.countP (fun a => decide (D a ≤ f a % D a + E a % D a)) : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have headD : 0 < D a := hD a (by simp)
    have tailD : ∀ b ∈ xs, 0 < D b := fun b hb => hD b (by simp [hb])
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.countP_cons, floor_difference_eq_quotient_add_indicator (f a) (D a) (E a) headD,
      ih tailD]
    by_cases crossing : D a ≤ f a % D a + E a % D a
    · simp [crossing]
      omega
    · simp [crossing]
      omega

/-- The common-denominator specialization still permits arbitrary signed,
point-dependent increments. -/
theorem sum_floor_difference_common_denominator {α : Type u}
    (xs : List α) (f E : α → Int) (D : Int) (hD : 0 < D) :
    (xs.map (fun a => (f a + E a) / D - f a / D)).sum =
      (xs.map (fun a => E a / D)).sum +
        (xs.countP (fun a => decide (D ≤ f a % D + E a % D)) : Int) :=
  sum_floor_difference_eq_quotients_add_count xs f (fun _ => D) E (fun _ _ => hD)

/-- For point-dependent short steps the quotient contributions all vanish. -/
theorem sum_floor_difference_eq_count_of_short_steps {α : Type u}
    (xs : List α) (f D E : α → Int) (hD : ∀ a ∈ xs, 0 < D a)
    (hE : ∀ a ∈ xs, 0 ≤ E a ∧ E a < D a) :
    (xs.map (fun a => (f a + E a) / D a - f a / D a)).sum =
      (xs.countP (fun a => decide (D a ≤ f a % D a + E a)) : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have headD : 0 < D a := hD a (by simp)
    have headE : 0 ≤ E a ∧ E a < D a := hE a (by simp)
    have tailD : ∀ b ∈ xs, 0 < D b := fun b hb => hD b (by simp [hb])
    have tailE : ∀ b ∈ xs, 0 ≤ E b ∧ E b < D b :=
      fun b hb => hE b (by simp [hb])
    rw [List.map_cons, List.sum_cons, List.countP_cons,
      RSA.FloorCrossing.floor_difference_eq_indicator (f a) (D a) (E a)
        headD headE.1 headE.2,
      ih tailD tailE]
    by_cases crossing : D a ≤ f a % D a + E a
    · simp [crossing]
      omega
    · simp [crossing]

/-- Nonnegative point-dependent steps cannot cancel each other's floor gaps. -/
theorem sum_floor_difference_nonnegative {α : Type u}
    (xs : List α) (f D E : α → Int) (hD : ∀ a ∈ xs, 0 < D a)
    (hE : ∀ a ∈ xs, 0 ≤ E a) :
    0 ≤ (xs.map (fun a => (f a + E a) / D a - f a / D a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := floor_difference_nonnegative (f a) (D a) (E a)
      (hD a (by simp)) (hE a (by simp))
    have tailD : ∀ b ∈ xs, 0 < D b := fun b hb => hD b (by simp [hb])
    have tailE : ∀ b ∈ xs, 0 ≤ E b := fun b hb => hE b (by simp [hb])
    have tail := ih tailD tailE
    rw [List.map_cons, List.sum_cons]
    omega

/-- A zero total for nonnegative steps excludes every listed half-open
crossing interval, including variable increments of unrestricted size. -/
theorem sum_floor_difference_eq_zero_iff_no_half_open_multiples {α : Type u}
    (xs : List α) (f D E : α → Int) (hD : ∀ a ∈ xs, 0 < D a)
    (hE : ∀ a ∈ xs, 0 ≤ E a) :
    (xs.map (fun a => (f a + E a) / D a - f a / D a)).sum = 0 ↔
      ∀ a ∈ xs, ¬ ∃ k : Int, f a < k * D a ∧ k * D a ≤ f a + E a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have headD : 0 < D a := hD a (by simp)
    have headE : 0 ≤ E a := hE a (by simp)
    have tailD : ∀ b ∈ xs, 0 < D b := fun b hb => hD b (by simp [hb])
    have tailE : ∀ b ∈ xs, 0 ≤ E b := fun b hb => hE b (by simp [hb])
    have headNonnegative := floor_difference_nonnegative (f a) (D a) (E a) headD headE
    have tailNonnegative := sum_floor_difference_nonnegative xs f D E tailD tailE
    have headEquiv := floor_difference_eq_zero_iff_no_half_open_multiple
      (f a) (D a) (E a) headD headE
    have tailEquiv := ih tailD tailE
    rw [List.map_cons, List.sum_cons]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · intro zero
      have headZero : (f a + E a) / D a - f a / D a = 0 := by omega
      have tailZero : (xs.map (fun b => (f b + E b) / D b - f b / D b)).sum = 0 := by
        omega
      exact ⟨headEquiv.mp headZero, tailEquiv.mp tailZero⟩
    · rintro ⟨headAbsent, tailAbsent⟩
      have headZero := headEquiv.mpr headAbsent
      have tailZero := tailEquiv.mpr tailAbsent
      omega

end RSA.VariableFloorCrossing
