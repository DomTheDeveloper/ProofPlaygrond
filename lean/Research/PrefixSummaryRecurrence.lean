import Research.IntervalGCD

/-!
# Sharp finite-memory bounds for the prefix GCD sequence

Author: Dom the Developer

A capped factorial GCD has two possible outputs on distinct semiprimes. The
first switch occurs at the smaller factor. A fixed update using only a window
of past outputs needs that entire initial window. A time-homogeneous generator
may use hidden state, but its prefix states must all be distinct up to the
switch. These are model-specific statements about the prefix sequence.
-/

namespace Research.PrefixSummaryRecurrence

open RSAMap.MachineModel
open Research.IntervalGCD

/-- GCD of N and the factorial of the width capped at the public square root. -/
def prefixSummary (N width : Nat) : Nat :=
  intervalGCD N 1 (min width (Nat.sqrt N))

theorem prefixSummary_step {N p q : Nat} (factors : OrderedFactors N p q) (width : Nat) :
    prefixSummary N width = if width < q then 1 else q := by
  obtain ⟨qBelow, pAbove⟩ := root_between factors
  have below : 1 + min width (Nat.sqrt N) ≤ p := by
    have := Nat.min_le_right width (Nat.sqrt N)
    omega
  by_cases early : width < q
  · rw [ite_eq_left early]
    have short : min width (Nat.sqrt N) < q :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) early
    unfold prefixSummary
    rcases intervalGCD_eq_one_or_small factors (by decide) below with one | small
    · exact one
    · have exactGCD := intervalGCD_eq factors (by decide) below
      rw [exactGCD] at small
      have divides : q ∣ product 1 (min width (Nat.sqrt N)) := Nat.gcd_eq_left_iff_dvd.mp small
      obtain ⟨d, low, high, dDiv⟩ := (prime_dvd_product_iff factors.2.1 _ _).mp divides
      have := Nat.le_of_dvd (by omega : 0 < d) dDiv
      omega
  · rw [ite_eq_right early]
    have qFits : q ≤ min width (Nat.sqrt N) := Nat.le_min.mpr ⟨by omega, qBelow⟩
    exact intervalGCD_returns_small factors (by decide) below
      (by have := factors.2.1.1; omega) (by omega)

/-- A window of earlier outputs, in chronological order. -/
def history (sequence : Nat → Nat) (lag start : Nat) : List Nat :=
  (List.range lag).map (fun i => sequence (start + i))

/-- Test one fixed update rule for every window. The rule can be nonlinear. -/
def HasFixedLag (sequence : Nat → Nat) (lag : Nat) : Prop :=
  ∃ update : List Nat → Nat, ∀ start,
    update (history sequence lag start) = sequence (start + lag)

private theorem history_before_cut {N p q lag start : Nat} (factors : OrderedFactors N p q)
    (fits : start + lag ≤ q) :
    history (prefixSummary N) lag start = (List.range lag).map (fun _ => 1) := by
  unfold history
  apply List.map_congr_left
  intro i inRange
  have iLt := List.mem_range.mp inRange
  rw [prefixSummary_step factors, ite_eq_left (by omega)]

/-- The least fixed lag is exactly the smaller prime. -/
theorem fixedLag_iff {N p q lag : Nat} (factors : OrderedFactors N p q) :
    HasFixedLag (prefixSummary N) lag ↔ q ≤ lag := by
  constructor
  · rintro ⟨update, predicts⟩
    apply Nat.le_of_not_gt
    intro short
    have first := history_before_cut (lag := lag) (start := 0) factors (by omega)
    have last := history_before_cut (lag := lag) (start := q - lag) factors (by omega)
    have same := (predicts 0).symm.trans
      ((congrArg update (first.trans last.symm)).trans (predicts (q - lag)))
    rw [Nat.zero_add, show q - lag + lag = q by omega,
      prefixSummary_step factors, ite_eq_left short, prefixSummary_step factors,
      ite_eq_right (by omega)] at same
    have := factors.2.1.1
    omega
  · intro enough
    refine ⟨fun _ => q, fun start => ?_⟩
    rw [prefixSummary_step factors, ite_eq_right (by omega)]

/-- Iterate a fixed state transition, with no width argument to the transition. -/
def run {State : Type} (step : State → State) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => step (run step initial n)

private theorem same_future {State : Type} (step : State → State) (initial : State)
    {i j : Nat} (same : run step initial i = run step initial j) (more : Nat) :
    run step initial (i + more) = run step initial (j + more) := by
  induction more with
  | zero => exact same
  | succ more ih => exact congrArg step ih

/-- Lower bound on distinct reachable states even when the generator may keep
hidden state and the output alphabet has only two values. -/
theorem states_through_cut_distinct {N p q : Nat} (factors : OrderedFactors N p q)
    {State : Type} (step : State → State) (initial : State) (emit : State → Nat)
    (correct : ∀ width, width ≤ q → emit (run step initial width) = prefixSummary N width)
    {i j : Nat} (ordered : i < j) (within : j ≤ q) :
    run step initial i ≠ run step initial j := by
  intro same
  have shift := same_future step initial same (q - j)
  have atLeft : i + (q - j) < q := by omega
  have atRight : j + (q - j) = q := by omega
  have sameOutput := congrArg emit shift
  rw [atRight, correct _ (by omega), correct _ (by omega),
    prefixSummary_step factors, ite_eq_left atLeft, prefixSummary_step factors,
    ite_eq_right (by omega)] at sameOutput
  have := factors.2.1.1
  omega

theorem reachable_states_injective {N p q : Nat} (factors : OrderedFactors N p q)
    {State : Type} (step : State → State) (initial : State) (emit : State → Nat)
    (correct : ∀ width, width ≤ q → emit (run step initial width) = prefixSummary N width)
    (i j : Fin (q + 1)) (equal : run step initial i.val = run step initial j.val) : i = j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with before | same | after
  · exact (states_through_cut_distinct factors step initial emit correct
      before (by have := j.isLt; omega) equal).elim
  · exact same
  · exact (states_through_cut_distinct factors step initial emit correct
      after (by have := i.isLt; omega) equal.symm).elim

/-- Saturated addition fast-forwards the explicit counter when the cut q is supplied. -/
def advance (q state more : Nat) : Nat := min q (state + more)

theorem advance_compose (q state a b : Nat) :
    advance q (advance q state a) b = advance q state (a + b) := by
  unfold advance
  omega

theorem saturated_counter_exact (q width : Nat) :
    run (fun state => advance q state 1) 0 width = advance q 0 width := by
  induction width with
  | zero => simp [run, advance]
  | succ width ih =>
    rw [run, ih, advance_compose]

/-- The explicit counter uses exactly the q+1 available state labels. -/
def counterStep (q : Nat) (state : Fin (q + 1)) : Fin (q + 1) :=
  ⟨advance q state.val 1, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem counter_checkpoint (q width : Nat) :
    (run (counterStep q) (0 : Fin (q + 1)) width).val = advance q 0 width := by
  induction width with
  | zero => simp [run, advance]
  | succ width ih =>
    change advance q (run (counterStep q) (0 : Fin (q + 1)) width).val 1 =
      advance q 0 (width + 1)
    rw [ih, advance_compose]

theorem supplied_cut_recovers_prefix {N p q : Nat} (factors : OrderedFactors N p q)
    (width : Nat) :
    prefixSummary N width = if advance q 0 width < q then 1 else q := by
  have eq := prefixSummary_step factors width
  unfold advance
  simp only [Nat.zero_add]
  by_cases short : width < q
  · rw [eq, ite_eq_left short, Nat.min_eq_right (by omega), ite_eq_left short]
  · rw [eq, ite_eq_right short, Nat.min_eq_left (by omega), ite_eq_right (by omega)]

theorem finite_counter_exact {N p q : Nat} (factors : OrderedFactors N p q) (width : Nat) :
    (if (run (counterStep q) (0 : Fin (q + 1)) width).val < q then 1 else q) =
      prefixSummary N width := by
  rw [counter_checkpoint, supplied_cut_recovers_prefix factors]

/-- Balanced products on even bit lengths force a lag of at least 2^k. -/
theorem balanced_fixedLag_floor {input : List Bool} {p q lag k : Nat}
    (canonical : Canonical input) (length : input.length = 2 * k + 2)
    (factors : OrderedFactors (decode input) p q) (balanced : p ≤ 2 * q)
    (recurs : HasFixedLag (prefixSummary (decode input)) lag) : 2 ^ k ≤ lag := by
  have smallLeLag := (fixedLag_iff factors).mp recurs
  have lower := canonical_lower_bound canonical
  rw [length, show 2 * k + 2 - 1 = k + k + 1 by omega,
    Nat.pow_add 2 (k + k) 1, Nat.pow_add 2 k k] at lower
  have upper : decode input ≤ (2 * q) * q := by
    rw [← factors.2.2.2]
    exact Nat.mul_le_mul_right _ balanced
  have square : (2 ^ k) * (2 ^ k) ≤ q * q := by
    rw [Nat.mul_assoc] at upper
    rw [Nat.mul_comm _ (2 ^ (1 : Nat))] at lower
    omega
  exact Nat.le_trans (Nat.mul_self_le_mul_self_iff.mp square) smallLeLag

end Research.PrefixSummaryRecurrence

#print axioms Research.PrefixSummaryRecurrence.prefixSummary_step
#print axioms Research.PrefixSummaryRecurrence.fixedLag_iff
#print axioms Research.PrefixSummaryRecurrence.states_through_cut_distinct
#print axioms Research.PrefixSummaryRecurrence.reachable_states_injective
#print axioms Research.PrefixSummaryRecurrence.advance_compose
#print axioms Research.PrefixSummaryRecurrence.saturated_counter_exact
#print axioms Research.PrefixSummaryRecurrence.supplied_cut_recovers_prefix
#print axioms Research.PrefixSummaryRecurrence.finite_counter_exact
#print axioms Research.PrefixSummaryRecurrence.balanced_fixedLag_floor
