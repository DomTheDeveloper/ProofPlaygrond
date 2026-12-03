module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Exact periodic prefix counts and the missing boundary information

The prefix count is the number of accepted natural coordinates below an
exclusive endpoint. Interval counts use half-open intervals. A complete
period count determines the contribution of complete blocks; the remaining
prefix term is explicit in every quotient/remainder formula.

These are exact finite counting identities and sharp information bounds.
They do not assert an efficient evaluator or a cost lower bound.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- The accepted coordinates in the half-open prefix `[0,n)`. -/
def prefixCount (test : Nat → Bool) (n : Nat) : Nat :=
  Nat.count (fun x => test x = true) n

/-- The accepted coordinates in the half-open interval `[a,b)`. -/
def intervalCount (test : Nat → Bool) (a b : Nat) : Nat :=
  ((Finset.Ico a b).filter (fun x => test x = true)).card

@[simp] theorem prefixCount_zero (test : Nat → Bool) : prefixCount test 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_le_length (test : Nat → Bool) (n : Nat) :
    prefixCount test n ≤ n :=
  Nat.count_le _

theorem prefixCount_mono (test : Nat → Bool) : Monotone (prefixCount test) :=
  Nat.count_monotone _

/-- For ordered endpoints, subtracting prefix counts counts the interval
exactly. The subtraction is natural subtraction. -/
theorem intervalCount_eq_sub (test : Nat → Bool) (a b : Nat) (ordered : a ≤ b) :
    intervalCount test a b = prefixCount test b - prefixCount test a := by
  have sets :
      (Finset.Ico a b).filter (fun x => test x = true) =
      (Finset.range b).filter (fun x => test x = true) \
        (Finset.range a).filter (fun x => test x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
    by_cases accepted : test x = true <;> simp [accepted, and_comm]
  have included :
      (Finset.range a).filter (fun x => test x = true) ⊆
      (Finset.range b).filter (fun x => test x = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 ordered, hx.2⟩
  simp only [intervalCount, sets, Finset.card_sdiff_of_subset included,
    prefixCount, Nat.count_eq_card_filter_range]

/-- Adding one complete period adds its total count. -/
theorem prefixCount_add_period (test : Nat → Bool) {m : Nat}
    (periodic : Function.Periodic test m) (n : Nat) :
    prefixCount test (n + m) = prefixCount test n + prefixCount test m := by
  simp only [prefixCount, Nat.count_add']
  congr 1
  exact congrArg (fun f : Nat → Bool => Nat.count (fun x => f x = true) n) periodic.funext

theorem prefixCount_mul_period (test : Nat → Bool) {m : Nat}
    (periodic : Function.Periodic test m) (q : Nat) :
    prefixCount test (q * m) = q * prefixCount test m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, prefixCount_add_period test periodic, ih, Nat.succ_mul]

theorem prefixCount_mul_add_period (test : Nat → Bool) {m : Nat}
    (periodic : Function.Periodic test m) (q r : Nat) :
    prefixCount test (q * m + r) = q * prefixCount test m + prefixCount test r := by
  have blocks : Function.Periodic test (q * m) := by simpa using periodic.nat_mul q
  rw [Nat.add_comm (q * m), prefixCount_add_period test blocks,
    prefixCount_mul_period test periodic, Nat.add_comm]

/-- Exact quotient/remainder decomposition. The residual prefix is retained;
the identity does not provide a way to infer it from the period total. -/
theorem prefixCount_div_mod (test : Nat → Bool) {m : Nat}
    (periodic : Function.Periodic test m) (n : Nat) :
    prefixCount test n = (n / m) * prefixCount test m + prefixCount test (n % m) := by
  calc
    prefixCount test n = prefixCount test ((n / m) * m + n % m) := by
      congr 1
      simpa only [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n m).symm
    _ = _ := prefixCount_mul_add_period test periodic (n / m) (n % m)

/-- Exact interval count with both residual boundary terms visible. -/
theorem intervalCount_div_mod (test : Nat → Bool) {m : Nat}
    (periodic : Function.Periodic test m) (a b : Nat) (ordered : a ≤ b) :
    intervalCount test a b =
      ((b / m) * prefixCount test m + prefixCount test (b % m)) -
      ((a / m) * prefixCount test m + prefixCount test (a % m)) := by
  rw [intervalCount_eq_sub test a b ordered,
    prefixCount_div_mod test periodic b, prefixCount_div_mod test periodic a]

/-- Count-only bounds for a partial block. Natural subtraction in the lower
bound is `max(0, r - (m - C))` in integer notation. Periodicity is unnecessary
for this statement: only the count in the containing prefix is used. -/
theorem prefixCount_bounds (test : Nat → Bool) (m r : Nat) (within : r ≤ m) :
    r - (m - prefixCount test m) ≤ prefixCount test r ∧
      prefixCount test r ≤ min r (prefixCount test m) := by
  have upperLength := prefixCount_le_length test r
  have upperTotal := prefixCount_mono test within
  have totalLength := prefixCount_le_length test m
  have split := Nat.count_add (fun x => test x = true) r (m - r)
  have tailBound := Nat.count_le (fun x => test (r + x) = true) (n := m - r)
  rw [Nat.add_sub_of_le within] at split
  change prefixCount test m = prefixCount test r +
    Nat.count (fun x => test (r + x) = true) (m - r) at split
  constructor
  · omega
  · exact le_min upperLength upperTotal

/-- The residual prefix in the quotient/remainder identity satisfies the
same count-only bounds whenever the period length is positive. -/
theorem prefixCount_remainder_bounds (test : Nat → Bool) (m n : Nat)
    (positive : 0 < m) :
    n % m - (m - prefixCount test m) ≤ prefixCount test (n % m) ∧
      prefixCount test (n % m) ≤ min (n % m) (prefixCount test m) :=
  prefixCount_bounds test m (n % m) (Nat.mod_lt n positive).le

/-- A periodic block with its accepted positions placed first. This is an
explicit extremal mathematical example, not an optimized counting method. -/
def initialBlockTest (m C x : Nat) : Bool := decide (x % m < C)

/-- A periodic block with its accepted positions placed last. -/
def terminalBlockTest (m C x : Nat) : Bool := decide (m - C ≤ x % m)

theorem initialBlockTest_periodic (m C : Nat) :
    Function.Periodic (initialBlockTest m C) m := by
  intro x
  simp only [initialBlockTest, Nat.add_mod_right]

theorem terminalBlockTest_periodic (m C : Nat) :
    Function.Periodic (terminalBlockTest m C) m := by
  intro x
  simp only [terminalBlockTest, Nat.add_mod_right]

theorem prefixCount_initialBlockTest (m C r : Nat) (within : r ≤ m) :
    prefixCount (initialBlockTest m C) r = min r C := by
  rw [prefixCount, Nat.count_eq_card_filter_range]
  have sets : (Finset.range r).filter (fun x => initialBlockTest m C x = true) =
      Finset.range (min r C) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    by_cases hx : x < r
    · have hxm : x < m := lt_of_lt_of_le hx within
      simp [initialBlockTest, hx, Nat.mod_eq_of_lt hxm]
    · simp [hx]
  rw [sets, Finset.card_range]

theorem prefixCount_terminalBlockTest (m C r : Nat) (within : r ≤ m) :
    prefixCount (terminalBlockTest m C) r = r - (m - C) := by
  rw [prefixCount, Nat.count_eq_card_filter_range]
  have sets : (Finset.range r).filter (fun x => terminalBlockTest m C x = true) =
      Finset.Ico (m - C) r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    by_cases hx : x < r
    · have hxm : x < m := lt_of_lt_of_le hx within
      simp [terminalBlockTest, hx, Nat.mod_eq_of_lt hxm]
    · simp [hx]
  rw [sets, Nat.card_Ico]

/-- Every pair of count-only bounds is attained by periodic Boolean blocks
having the same prescribed complete-block cardinality. -/
theorem prefixCount_bounds_attained (m C r : Nat) (capacity : C ≤ m) (within : r ≤ m) :
    ∃ low high : Nat → Bool,
      Function.Periodic low m ∧ Function.Periodic high m ∧
      prefixCount low m = C ∧ prefixCount high m = C ∧
      prefixCount low r = r - (m - C) ∧ prefixCount high r = min r C := by
  refine ⟨terminalBlockTest m C, initialBlockTest m C,
    terminalBlockTest_periodic m C, initialBlockTest_periodic m C, ?_, ?_,
    prefixCount_terminalBlockTest m C r within,
    prefixCount_initialBlockTest m C r within⟩
  · rw [prefixCount_terminalBlockTest m C m le_rfl]
    omega
  · rw [prefixCount_initialBlockTest m C m le_rfl, min_eq_right capacity]

/-- Two four-periodic predicates have the same complete-period total but
different prefix and interval counts. Every displayed finite count is exact. -/
theorem equal_period_total_counterexample :
    ∃ f g : Nat → Bool,
      Function.Periodic f 4 ∧ Function.Periodic g 4 ∧
      prefixCount f 4 = 2 ∧ prefixCount g 4 = 2 ∧
      prefixCount f 2 = 2 ∧ prefixCount g 2 = 0 ∧
      intervalCount f 1 2 = 1 ∧ intervalCount g 1 2 = 0 := by
  refine ⟨initialBlockTest 4 2, terminalBlockTest 4 2,
    initialBlockTest_periodic 4 2, terminalBlockTest_periodic 4 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- Even at fixed period and fixed prefix endpoint, the complete-period
cardinality alone cannot determine the answer for every periodic predicate. -/
theorem periodTotal_does_not_determine_prefix :
    ¬ ∃ value : Nat → Nat, ∀ test : Nat → Bool,
      Function.Periodic test 4 → value (prefixCount test 4) = prefixCount test 2 := by
  rintro ⟨value, determines⟩
  rcases equal_period_total_counterexample with
    ⟨f, g, hf, hg, hfm, hgm, hfr, hgr, _, _⟩
  have first := determines f hf
  have second := determines g hg
  rw [hfm, hfr] at first
  rw [hgm, hgr] at second
  omega

/-- The same information gap holds for a fixed nonzero-start interval. -/
theorem periodTotal_does_not_determine_interval :
    ¬ ∃ value : Nat → Nat, ∀ test : Nat → Bool,
      Function.Periodic test 4 → value (prefixCount test 4) = intervalCount test 1 2 := by
  rintro ⟨value, determines⟩
  rcases equal_period_total_counterexample with
    ⟨f, g, hf, hg, hfm, hgm, _, _, hfi, hgi⟩
  have first := determines f hf
  have second := determines g hg
  rw [hfm, hfi] at first
  rw [hgm, hgi] at second
  omega

end QuadraticResidueStructure
