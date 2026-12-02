import RSAMap.ExecutionComparison

/-!
# Exact worst-case execution bounds exist

Author: Dom the Developer

At each fixed bit length there are finitely many binary inputs. Correctness of
one fixed machine therefore gives an attained maximum of its actual halting
trace lengths. The construction below uses classical choice only to name the
existing exact times; it is not a factoring procedure or an efficiently
computable time-bound selector.

Pointwise eventual strict improvement implies eventual strict improvement of
these exact worst-case times. The converse is not asserted.
-/

namespace Research.ExactWorstCase

open RSAMap.MachineModel RSAMap.ExecutionComparison

/-- An exhaustive finite list of binary words of exactly the requested length. -/
def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | bits + 1 => (binaryWords bits).map (false :: ·) ++
      (binaryWords bits).map (true :: ·)

theorem mem_binaryWords (input : List Bool) (bits : Nat) :
    input ∈ binaryWords bits ↔ input.length = bits := by
  induction bits generalizing input with
  | zero => simp [binaryWords]
  | succ bits ih =>
      cases input with
      | nil => simp [binaryWords]
      | cons bit tail =>
          cases bit <;> simp [binaryWords, ih]

/-- A finite maximum, with zero for the empty list. -/
def maximumCost {α : Type} (cost : α → Nat) : List α → Nat
  | [] => 0
  | item :: rest => max (cost item) (maximumCost cost rest)

theorem cost_le_maximumCost {α : Type} (cost : α → Nat)
    (items : List α) {item : α} (member : item ∈ items) :
    cost item ≤ maximumCost cost items := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | rest
      · subst item
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

theorem maximumCost_zero_or_attained {α : Type} (cost : α → Nat)
    (items : List α) :
    maximumCost cost items = 0 ∨
      ∃ item, item ∈ items ∧ maximumCost cost items = cost item := by
  induction items with
  | nil => exact Or.inl rfl
  | cons head tail ih =>
      by_cases larger : cost head ≤ maximumCost cost tail
      · rw [maximumCost, Nat.max_eq_right larger]
        rcases ih with zero | ⟨item, member, attained⟩
        · exact Or.inl zero
        · exact Or.inr ⟨item, List.mem_cons_of_mem head member, attained⟩
      · rw [maximumCost, Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge larger))]
        exact Or.inr ⟨head, List.mem_cons_self, rfl⟩

/-- A semantic exact time, using correctness as evidence of termination. -/
noncomputable def executionTime (M : Machine) (correct : Correct M)
    (input : List Bool) : Nat := by
  classical
  exact if valid : Admissible input then Classical.choose (correct input valid) else 0

theorem executionTime_spec {M : Machine} (correct : Correct M)
    {input : List Bool} (valid : Admissible input) :
    FactorExecution M input (executionTime M correct input) := by
  classical
  simpa only [executionTime, dite_eq_left valid] using Classical.choose_spec (correct input valid)

/-- Every correct machine has an exact worst time at every input length. -/
theorem worstTime_exists {M : Machine} (correct : Correct M) (bits : Nat) :
    ∃ time, WorstTime M bits time := by
  classical
  let inputs := (binaryWords bits).filter (fun input => decide (Admissible input))
  let cost := executionTime M correct
  refine ⟨maximumCost cost inputs, ?_, ?_⟩
  · intro input valid length
    refine ⟨cost input, executionTime_spec correct valid, ?_⟩
    apply cost_le_maximumCost cost inputs
    simpa only [inputs, List.mem_filter, decide_eq_true_eq] using
      And.intro ((mem_binaryWords input bits).mpr length) valid
  · rcases maximumCost_zero_or_attained cost inputs with zero | ⟨input, member, attained⟩
    · exact Or.inl zero
    · have member' : input ∈ binaryWords bits ∧ Admissible input := by
        simpa only [inputs, List.mem_filter, decide_eq_true_eq] using member
      refine Or.inr ⟨input, member'.2, (mem_binaryWords input bits).mp member'.1, ?_⟩
      rw [attained]
      exact executionTime_spec correct member'.2

/-- Existence and determinism identify one exact worst time at each size. -/
theorem worstTime_existsUnique {M : Machine} (correct : Correct M) (bits : Nat) :
    ∃ time, WorstTime M bits time ∧ ∀ other, WorstTime M bits other → other = time := by
  obtain ⟨time, valid⟩ := worstTime_exists correct bits
  exact ⟨time, valid, fun _ other => worstTime_unique other valid⟩

/-- The semantic exact worst-time function. Choice does not give an efficient
algorithm for evaluating this function. -/
noncomputable def exactWorstTime (M : Machine) (correct : Correct M) (bits : Nat) : Nat :=
  Classical.choose (worstTime_exists correct bits)

theorem exactWorstTime_spec {M : Machine} (correct : Correct M) (bits : Nat) :
    WorstTime M bits (exactWorstTime M correct bits) :=
  Classical.choose_spec (worstTime_exists correct bits)

/-- Every independently certified exact maximum agrees with the chosen one. -/
theorem exactWorstTime_eq_of_worstTime {M : Machine} (correct : Correct M)
    {bits time : Nat} (worst : WorstTime M bits time) :
    exactWorstTime M correct bits = time :=
  worstTime_unique (exactWorstTime_spec correct bits) worst

/-- Every successful admitted execution is bounded by its exact size maximum. -/
theorem execution_le_exactWorstTime {M : Machine} (correct : Correct M)
    {input : List Bool} {steps : Nat} (valid : Admissible input)
    (run : FactorExecution M input steps) :
    steps ≤ exactWorstTime M correct input.length := by
  obtain ⟨other, otherRun, fits⟩ :=
    (exactWorstTime_spec correct input.length).1 input valid rfl
  have same := factor_execution_time_unique run otherRun
  omega

/-- Any certified envelope bounds the exact maximum, and conversely. Thus the
rate statement can use this one semantic function without changing the machine. -/
theorem factorsWithin_iff_exactWorstTime_le {M : Machine} (correct : Correct M)
    (bound : Nat → Nat) :
    FactorsWithin M bound ↔ ∀ bits, exactWorstTime M correct bits ≤ bound bits := by
  constructor
  · intro certified bits
    apply worstTime_le_every_bound (exactWorstTime_spec correct bits)
    intro input valid length
    obtain ⟨steps, finish, trace, halt, factors, fits⟩ :=
      certified input valid.1 valid.2
    exact ⟨steps, ⟨finish, trace, halt, factors⟩, by simpa only [length] using fits⟩
  · intro bounded input canonical semiprime
    obtain ⟨steps, ⟨finish, trace, halt, factors⟩, fits⟩ :=
      (exactWorstTime_spec correct input.length).1 input ⟨canonical, semiprime⟩ rfl
    exact ⟨steps, finish, trace, halt, factors, Nat.le_trans fits (bounded input.length)⟩

/-- The exact worst-time function itself certifies all admitted executions. -/
theorem factorsWithin_exactWorstTime {M : Machine} (correct : Correct M) :
    FactorsWithin M (exactWorstTime M correct) :=
  (factorsWithin_iff_exactWorstTime_le correct _).mpr (fun _ => Nat.le_refl _)

/-- A nonempty admissible size has a positive exact worst time. -/
theorem worstTime_positive {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) (nonempty : NonemptySize bits) : 0 < time := by
  obtain ⟨input, valid, length⟩ := nonempty
  obtain ⟨steps, trace, bound⟩ := worst.1 input valid length
  exact Nat.lt_of_lt_of_le (factor_execution_positive valid.1 trace) bound

/-- Zero worst time characterizes empty admitted sizes, not zero-cost factoring. -/
theorem worstTime_zero_iff_empty {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) : time = 0 ↔ ¬ NonemptySize bits := by
  constructor
  · intro zero nonempty
    have positive := worstTime_positive worst nonempty
    omega
  · intro empty
    rcases worst.2 with zero | ⟨input, valid, length, _⟩
    · exact zero
    · exact False.elim (empty ⟨input, valid, length⟩)

/-- At a nonempty size the maximum is witnessed by an actual admitted input. -/
theorem worstTime_attained {M : Machine} {bits time : Nat}
    (worst : WorstTime M bits time) (nonempty : NonemptySize bits) :
    ∃ input, Admissible input ∧ input.length = bits ∧ FactorExecution M input time := by
  rcases worst.2 with zero | attained
  · have positive := worstTime_positive worst nonempty
    omega
  · exact attained

/-- Correctness is equivalent to the existence of some actual trace envelope.
This theorem supplies no growth rate and no efficient evaluator for the bound. -/
theorem correct_iff_exists_bound (M : Machine) :
    Correct M ↔ ∃ bound : Nat → Nat, FactorsWithin M bound := by
  classical
  constructor
  · intro correct
    exact ⟨exactWorstTime M correct, factorsWithin_exactWorstTime correct⟩
  · rintro ⟨bound, valid⟩
    exact factorsWithin_correct valid

/-- Strict improvement on every sufficiently large admitted input improves the
attained maximum at each sufficiently large nonempty size. -/
theorem pointwise_implies_worstCase {candidate reference : Machine}
    (candidateCorrect : Correct candidate) (referenceCorrect : Correct reference)
    (faster : EventuallyStrictlyFaster candidate reference) :
    WorstCaseFaster candidate reference := by
  obtain ⟨threshold, compare⟩ := faster
  refine ⟨threshold, ?_⟩
  intro bits large nonempty
  obtain ⟨candidateTime, candidateWorst⟩ := worstTime_exists candidateCorrect bits
  obtain ⟨referenceTime, referenceWorst⟩ := worstTime_exists referenceCorrect bits
  obtain ⟨input, valid, length, attained⟩ := worstTime_attained candidateWorst nonempty
  obtain ⟨left, right, leftRun, rightRun, smaller⟩ := compare input valid (by omega)
  obtain ⟨referenceSteps, referenceRun, bounded⟩ := referenceWorst.1 input valid length
  have sameLeft := factor_execution_time_unique attained leftRun
  have sameRight := factor_execution_time_unique rightRun referenceRun
  exact ⟨candidateTime, referenceTime, candidateWorst, referenceWorst, by omega⟩

/-- Uniform little-o comparison of exact maxima on nonempty admitted sizes. -/
def WorstCaseLittleOSpeedup (candidate reference : Machine) : Prop :=
  ∀ scale : Nat, 0 < scale → ∃ threshold,
    ∀ bits, threshold ≤ bits → NonemptySize bits →
      ∃ candidateTime referenceTime,
        WorstTime candidate bits candidateTime ∧ WorstTime reference bits referenceTime ∧
        scale * candidateTime ≤ referenceTime

/-- Pointwise uniform little-o improvement also transports to exact worst times. -/
theorem pointwise_littleO_implies_worstCase_littleO {candidate reference : Machine}
    (candidateCorrect : Correct candidate) (referenceCorrect : Correct reference)
    (faster : LittleOSpeedup candidate reference) :
    WorstCaseLittleOSpeedup candidate reference := by
  intro scale positive
  obtain ⟨threshold, compare⟩ := faster scale positive
  refine ⟨threshold, ?_⟩
  intro bits large nonempty
  obtain ⟨candidateTime, candidateWorst⟩ := worstTime_exists candidateCorrect bits
  obtain ⟨referenceTime, referenceWorst⟩ := worstTime_exists referenceCorrect bits
  obtain ⟨input, valid, length, attained⟩ := worstTime_attained candidateWorst nonempty
  obtain ⟨left, right, leftRun, rightRun, smaller⟩ := compare input valid (by omega)
  obtain ⟨referenceSteps, referenceRun, bounded⟩ := referenceWorst.1 input valid length
  have sameLeft := factor_execution_time_unique attained leftRun
  have sameRight := factor_execution_time_unique rightRun referenceRun
  have scaleBound : scale * candidateTime ≤ referenceSteps := by
    simpa only [sameLeft, sameRight] using smaller
  exact ⟨candidateTime, referenceTime, candidateWorst, referenceWorst,
    Nat.le_trans scaleBound bounded⟩

/-- The worst-case little-o predicate is stronger than strict improvement. -/
theorem worstCase_littleO_implies_strict {candidate reference : Machine}
    (faster : WorstCaseLittleOSpeedup candidate reference) :
    WorstCaseFaster candidate reference := by
  obtain ⟨threshold, compare⟩ := faster 2 (by decide)
  refine ⟨threshold, ?_⟩
  intro bits large nonempty
  obtain ⟨left, right, leftWorst, rightWorst, speedup⟩ := compare bits large nonempty
  have positive := worstTime_positive leftWorst nonempty
  exact ⟨left, right, leftWorst, rightWorst, by omega⟩

end Research.ExactWorstCase

#print axioms Research.ExactWorstCase.mem_binaryWords
#print axioms Research.ExactWorstCase.cost_le_maximumCost
#print axioms Research.ExactWorstCase.maximumCost_zero_or_attained
#print axioms Research.ExactWorstCase.executionTime_spec
#print axioms Research.ExactWorstCase.worstTime_exists
#print axioms Research.ExactWorstCase.worstTime_existsUnique
#print axioms Research.ExactWorstCase.exactWorstTime_spec
#print axioms Research.ExactWorstCase.exactWorstTime_eq_of_worstTime
#print axioms Research.ExactWorstCase.execution_le_exactWorstTime
#print axioms Research.ExactWorstCase.factorsWithin_iff_exactWorstTime_le
#print axioms Research.ExactWorstCase.factorsWithin_exactWorstTime
#print axioms Research.ExactWorstCase.worstTime_zero_iff_empty
#print axioms Research.ExactWorstCase.worstTime_positive
#print axioms Research.ExactWorstCase.worstTime_attained
#print axioms Research.ExactWorstCase.correct_iff_exists_bound
#print axioms Research.ExactWorstCase.pointwise_implies_worstCase
#print axioms Research.ExactWorstCase.pointwise_littleO_implies_worstCase_littleO
#print axioms Research.ExactWorstCase.worstCase_littleO_implies_strict
