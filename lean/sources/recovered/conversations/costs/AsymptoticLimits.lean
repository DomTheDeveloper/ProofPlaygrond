import Std

/-!
# Finite-size limits of eventual complexity statements

This module concerns abstract natural-valued cost functions. It implements no
factor search, sieve, or other recovery algorithm. `EventuallyLE` does not fix
an effective threshold, so it cannot determine cost at a specified finite input.

The final list lemmas concern a declared sum-of-stages cost model. Relating that
model to a concrete program, machine, or wall-clock measurement is separate work.
-/

namespace AsymptoticLimits

def Eventually (P : Nat → Prop) : Prop :=
  ∃ threshold, ∀ n, threshold ≤ n → P n

def EventuallyLE (f g : Nat → Nat) : Prop :=
  Eventually (fun n => f n ≤ g n)

def prefixOverride (cutoff : Nat) (front tail : Nat → Nat) (n : Nat) : Nat :=
  if n ≤ cutoff then front n else tail n

/-- An arbitrary finite prefix leaves the eventual tail unchanged. -/
theorem prefix_eventually_eq_tail (cutoff : Nat) (front tail : Nat → Nat) :
    Eventually (fun n => prefixOverride cutoff front tail n = tail n) := by
  refine ⟨cutoff + 1, ?_⟩
  intro n hn
  have hnot : ¬ n ≤ cutoff := by omega
  simp [prefixOverride, hnot]

/-- The same finite observations can precede any chosen eventual cost tail. -/
theorem arbitrary_tail_after_finite_prefix
    (cutoff : Nat) (front tail : Nat → Nat) :
    ∃ cost : Nat → Nat,
      (∀ n, n ≤ cutoff → cost n = front n) ∧
      Eventually (fun n => cost n = tail n) := by
  refine ⟨prefixOverride cutoff front tail, ?_,
    prefix_eventually_eq_tail cutoff front tail⟩
  intro n hn
  simp [prefixOverride, hn]

/-- Eventual pointwise upper bounds are invariant under every finite prefix edit. -/
theorem eventual_bound_prefix_iff
    (cutoff : Nat) (front tail cap : Nat → Nat) :
    EventuallyLE (prefixOverride cutoff front tail) cap ↔
      EventuallyLE tail cap := by
  constructor
  · rintro ⟨threshold, h⟩
    refine ⟨max threshold (cutoff + 1), ?_⟩
    intro n hn
    have ht : threshold ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hb : cutoff + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hnot : ¬ n ≤ cutoff := by omega
    have hbound := h n ht
    simpa [prefixOverride, hnot] using hbound
  · rintro ⟨threshold, h⟩
    refine ⟨max threshold (cutoff + 1), ?_⟩
    intro n hn
    have ht : threshold ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hb : cutoff + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hnot : ¬ n ≤ cutoff := by omega
    simpa [prefixOverride, hnot] using h n ht

/-- Any finite observed cost table is compatible with an eventual unit bound. -/
theorem arbitrary_prefix_eventually_one (cutoff : Nat) (front : Nat → Nat) :
    ∃ cost : Nat → Nat,
      (∀ n, n ≤ cutoff → cost n = front n) ∧
      EventuallyLE cost (fun _ => 1) := by
  refine ⟨prefixOverride cutoff front (fun _ => 1), ?_, ?_⟩
  · intro n hn
    simp [prefixOverride, hn]
  · refine ⟨cutoff + 1, ?_⟩
    intro n hn
    have hnot : ¬ n ≤ cutoff := by omega
    simp [prefixOverride, hnot]

/-- Eventual cost at most one permits any cost at any specified finite size. -/
theorem arbitrary_finite_cost_eventually_one (size height : Nat) :
    ∃ cost : Nat → Nat,
      EventuallyLE cost (fun _ => 1) ∧ cost size = height := by
  obtain ⟨cost, hprefix, heventual⟩ :=
    arbitrary_prefix_eventually_one size (fun _ => height)
  exact ⟨cost, heventual, hprefix size (Nat.le_refl size)⟩

/-- No proposed finite-size cap follows from an eventual unit bound alone. -/
theorem no_finite_cap_from_eventual_bound (size cap : Nat) :
    ∃ cost : Nat → Nat,
      EventuallyLE cost (fun _ => 1) ∧ cap < cost size := by
  obtain ⟨cost, heventual, hvalue⟩ :=
    arbitrary_finite_cost_eventually_one size (cap + 1)
  refine ⟨cost, heventual, ?_⟩
  omega

/--
The finite-size ambiguity persists for monotone costs: an initial plateau can
exceed any proposed cap and still agree exactly with the linear function later.
-/
theorem monotone_eventually_linear_no_finite_cap (size cap : Nat) :
    ∃ cost : Nat → Nat,
      (∀ a b, a ≤ b → cost a ≤ cost b) ∧
      Eventually (fun n => cost n = n) ∧ cap < cost size := by
  refine ⟨fun n => max (cap + 1) n, ?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.max_le.mpr
      ⟨Nat.le_max_left _ _, Nat.le_trans hab (Nat.le_max_right _ _)⟩
  · refine ⟨cap + 1, ?_⟩
    intro n hn
    exact Nat.max_eq_right hn
  · have h := Nat.le_max_left (cap + 1) size
    change cap < max (cap + 1) size
    omega

/--
A concrete counterexample to exchanging `∀ input, ∃ choice` with
`∃ choice, ∀ input`. This is a quantifier example, not a machine model.
-/
theorem per_input_choices_need_not_be_uniform :
    (∀ input : Nat, ∃ choice : Nat, choice = input) ∧
    ¬ (∃ choice : Nat, ∀ input : Nat, choice = input) := by
  constructor
  · intro input
    exact ⟨input, rfl⟩
  · rintro ⟨choice, h⟩
    have hnext := h (choice + 1)
    omega

def peakStage : List Nat → Nat
  | [] => 0
  | stage :: rest => max stage (peakStage rest)

/-- A nonnegative stage sum always contains its largest stage cost. -/
theorem peak_le_sum (stages : List Nat) : peakStage stages ≤ stages.sum := by
  induction stages with
  | nil => simp [peakStage]
  | cons stage rest ih =>
    simp only [peakStage, List.sum_cons]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- A stage sum is at most the number of stages times the largest stage. -/
theorem sum_le_length_mul_peak (stages : List Nat) :
    stages.sum ≤ stages.length * peakStage stages := by
  induction stages with
  | nil => simp [peakStage]
  | cons stage rest ih =>
    simp only [List.sum_cons, List.length_cons, peakStage]
    have hhead : stage ≤ max stage (peakStage rest) := Nat.le_max_left _ _
    have htail : rest.sum ≤ rest.length * max stage (peakStage rest) :=
      Nat.le_trans ih
        (Nat.mul_le_mul_left rest.length (Nat.le_max_right _ _))
    calc
      stage + rest.sum ≤
          max stage (peakStage rest) +
            rest.length * max stage (peakStage rest) := Nat.add_le_add hhead htail
      _ = (rest.length + 1) * max stage (peakStage rest) := by
        simp [Nat.add_mul, Nat.add_comm]

end AsymptoticLimits

#print axioms AsymptoticLimits.prefix_eventually_eq_tail
#print axioms AsymptoticLimits.arbitrary_tail_after_finite_prefix
#print axioms AsymptoticLimits.eventual_bound_prefix_iff
#print axioms AsymptoticLimits.arbitrary_prefix_eventually_one
#print axioms AsymptoticLimits.arbitrary_finite_cost_eventually_one
#print axioms AsymptoticLimits.no_finite_cap_from_eventual_bound
#print axioms AsymptoticLimits.monotone_eventually_linear_no_finite_cap
#print axioms AsymptoticLimits.per_input_choices_need_not_be_uniform
#print axioms AsymptoticLimits.peak_le_sum
#print axioms AsymptoticLimits.sum_le_length_mul_peak
