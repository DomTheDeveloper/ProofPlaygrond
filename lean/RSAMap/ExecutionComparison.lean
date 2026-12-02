import RSAMap.MachineModel

/-!
# Execution comparisons and charged preprocessing

Author: Dom the Developer

All comparisons here concern actual halting traces of the finite-control bit
machine. Comparing two unrelated upper bounds is not enough. A phase certificate
starts at `initial M input`; it cannot supply a free input-dependent advice table.
The accounting identities do not construct a faster factoring machine.
-/

namespace RSAMap.ExecutionComparison

open MachineModel

theorem runs_append {M : Machine} {a b : Nat} {start middle finish : Config M}
    (left : Runs M a start middle) (right : Runs M b middle finish) :
    Runs M (a + b) start finish := by
  induction left with
  | zero => simpa using right
  | succ first _ ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Runs.succ first (ih right)

/-- A deterministic halting computation has one exact time and final state. -/
theorem halting_runs_unique {M : Machine} {a b : Nat}
    {start left right : Config M}
    (first : Runs M a start left) (firstHalt : Halted M left)
    (second : Runs M b start right) (secondHalt : Halted M right) :
    a = b ∧ left = right := by
  induction first generalizing b right with
  | zero c =>
      cases second with
      | zero => exact ⟨rfl, rfl⟩
      | succ step rest =>
          have impossible := firstHalt.symm.trans step
          cases impossible
  | succ step rest ih =>
      cases second with
      | zero =>
          have impossible := secondHalt.symm.trans step
          cases impossible
      | succ step' rest' =>
          have equal := step_deterministic step step'
          subst equal
          obtain ⟨time, finish⟩ := ih firstHalt rest' secondHalt
          exact ⟨congrArg (fun t => t + 1) time, finish⟩

def Admissible (input : List Bool) : Prop :=
  Canonical input ∧ Semiprime (decode input)

def FactorExecution (M : Machine) (input : List Bool) (steps : Nat) : Prop :=
  ∃ finish : Config M,
    Runs M steps (initial M input) finish ∧ Halted M finish ∧
    OrderedFactors (decode input) (decode finish.left) (decode finish.right)

def Correct (M : Machine) : Prop :=
  ∀ input, Admissible input → ∃ steps, FactorExecution M input steps

theorem factor_execution_time_unique {M : Machine} {input : List Bool} {a b : Nat}
    (left : FactorExecution M input a) (right : FactorExecution M input b) :
    a = b := by
  obtain ⟨l, runL, haltL, _⟩ := left
  obtain ⟨r, runR, haltR, _⟩ := right
  exact (halting_runs_unique runL haltL runR haltR).1

theorem factor_execution_positive {M : Machine} {input : List Bool} {steps : Nat}
    (inputOK : Canonical input) (run : FactorExecution M input steps) :
    0 < steps := by
  obtain ⟨finish, trace, _, factors⟩ := run
  have lower := bit_length_le_twice_steps inputOK trace factors.2.2.2
  have positive := canonical_length_pos inputOK
  omega

theorem factorsWithin_correct {M : Machine} {T : Nat → Nat}
    (bound : FactorsWithin M T) : Correct M := by
  intro input inputOK
  obtain ⟨steps, finish, trace, halt, factors, _⟩ :=
    bound input inputOK.1 inputOK.2
  exact ⟨steps, finish, trace, halt, factors⟩

/-- Every sufficiently large admitted input takes strictly fewer transitions. -/
def EventuallyStrictlyFaster (candidate reference : Machine) : Prop :=
  ∃ threshold, ∀ input, Admissible input → threshold ≤ input.length →
    ∃ candidateSteps referenceSteps,
      FactorExecution candidate input candidateSteps ∧
      FactorExecution reference input referenceSteps ∧
      candidateSteps < referenceSteps

/-- Uniform little-o speedup on admitted inputs, using exact trace lengths. -/
def LittleOSpeedup (candidate reference : Machine) : Prop :=
  ∀ scale : Nat, 0 < scale → ∃ threshold,
    ∀ input, Admissible input → threshold ≤ input.length →
      ∃ candidateSteps referenceSteps,
        FactorExecution candidate input candidateSteps ∧
        FactorExecution reference input referenceSteps ∧
        scale * candidateSteps ≤ referenceSteps

theorem littleO_implies_strictlyFaster {candidate reference : Machine}
    (speedup : LittleOSpeedup candidate reference) :
    EventuallyStrictlyFaster candidate reference := by
  obtain ⟨threshold, fast⟩ := speedup 2 (by decide)
  refine ⟨threshold, ?_⟩
  intro input inputOK large
  obtain ⟨c, r, cRun, rRun, speed⟩ := fast input inputOK large
  have positive := factor_execution_positive inputOK.1 cRun
  exact ⟨c, r, cRun, rRun, by omega⟩

theorem strictlyFaster_trans {first second third : Machine}
    (a : EventuallyStrictlyFaster first second)
    (b : EventuallyStrictlyFaster second third) :
    EventuallyStrictlyFaster first third := by
  obtain ⟨ta, ha⟩ := a
  obtain ⟨tb, hb⟩ := b
  refine ⟨max ta tb, ?_⟩
  intro input inputOK large
  obtain ⟨x, y, hx, hy, xy⟩ :=
    ha input inputOK (Nat.le_trans (Nat.le_max_left _ _) large)
  obtain ⟨y', z, hy', hz, yz⟩ :=
    hb input inputOK (Nat.le_trans (Nat.le_max_right _ _) large)
  have middle := factor_execution_time_unique hy hy'
  exact ⟨x, z, hx, hz, by omega⟩

/-- Exact worst time at one length: an upper bound and an attaining run.
The zero case also represents a length with no admitted input. -/
def WorstTime (M : Machine) (bits time : Nat) : Prop :=
  (∀ input, Admissible input → input.length = bits →
    ∃ steps, FactorExecution M input steps ∧ steps ≤ time) ∧
  (time = 0 ∨ ∃ input, Admissible input ∧ input.length = bits ∧
    FactorExecution M input time)

def NonemptySize (bits : Nat) : Prop :=
  ∃ input : List Bool, Admissible input ∧ input.length = bits

theorem worstTime_le_every_bound {M : Machine} {bits time bound : Nat}
    (exactTime : WorstTime M bits time)
    (upper : ∀ input, Admissible input → input.length = bits →
      ∃ steps, FactorExecution M input steps ∧ steps ≤ bound) : time ≤ bound := by
  rcases exactTime.2 with zero | ⟨input, inputOK, length, attained⟩
  · omega
  · obtain ⟨steps, trace, fits⟩ := upper input inputOK length
    have same := factor_execution_time_unique attained trace
    omega

theorem worstTime_unique {M : Machine} {bits a b : Nat}
    (first : WorstTime M bits a) (second : WorstTime M bits b) : a = b := by
  have ab := worstTime_le_every_bound first second.1
  have ba := worstTime_le_every_bound second first.1
  omega

/-- Standard worst-case improvement, distinct from pointwise improvement. -/
def WorstCaseFaster (candidate reference : Machine) : Prop :=
  ∃ threshold, ∀ bits, threshold ≤ bits → NonemptySize bits →
    ∃ candidateTime referenceTime,
      WorstTime candidate bits candidateTime ∧ WorstTime reference bits referenceTime ∧
      candidateTime < referenceTime

theorem worstCaseFaster_trans {first second third : Machine}
    (a : WorstCaseFaster first second) (b : WorstCaseFaster second third) :
    WorstCaseFaster first third := by
  obtain ⟨ta, ha⟩ := a
  obtain ⟨tb, hb⟩ := b
  refine ⟨max ta tb, ?_⟩
  intro bits large nonempty
  obtain ⟨x, y, hx, hy, xy⟩ :=
    ha bits (Nat.le_trans (Nat.le_max_left _ _) large) nonempty
  obtain ⟨y', z, hy', hz, yz⟩ :=
    hb bits (Nat.le_trans (Nat.le_max_right _ _) large) nonempty
  have middle := worstTime_unique hy hy'
  exact ⟨x, z, hx, hz, by omega⟩

/-- Genuine phase costs are contiguous traces of the same machine. -/
structure PhasedFactorExecution (M : Machine) (input : List Bool) where
  buildSteps : Nat
  setupSteps : Nat
  onlineSteps : Nat
  verifySteps : Nat
  afterBuild : Config M
  afterSetup : Config M
  afterOnline : Config M
  finish : Config M
  build : Runs M buildSteps (initial M input) afterBuild
  setup : Runs M setupSteps afterBuild afterSetup
  online : Runs M onlineSteps afterSetup afterOnline
  verify : Runs M verifySteps afterOnline finish
  halt : Halted M finish
  factors : OrderedFactors (decode input) (decode finish.left) (decode finish.right)

def PhasedFactorExecution.firstAnswer {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : Nat :=
  c.buildSteps + c.setupSteps + c.onlineSteps + c.verifySteps

theorem phases_certify_firstAnswer {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) :
    FactorExecution M input c.firstAnswer := by
  exact ⟨c.finish,
    runs_append (runs_append (runs_append c.build c.setup) c.online) c.verify,
    c.halt, c.factors⟩

theorem firstAnswer_includes_build {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) : c.buildSteps ≤ c.firstAnswer := by
  simp only [PhasedFactorExecution.firstAnswer]
  omega

theorem phased_uniform_bound {M : Machine} {T : Nat → Nat}
    (certificates : ∀ input, Admissible input →
      ∃ c : PhasedFactorExecution M input, c.firstAnswer ≤ T input.length) :
    FactorsWithin M T := by
  intro input canonical semiprime
  obtain ⟨c, bound⟩ := certificates input ⟨canonical, semiprime⟩
  obtain ⟨finish, trace, halt, factors⟩ := phases_certify_firstAnswer c
  exact ⟨c.firstAnswer, finish, trace, halt, factors, bound⟩

/-- Contiguous traces charge a reusable prefix once. Application-specific query
encoding and correctness of index reuse are additional obligations. -/
inductive RunBatch (M : Machine) : List Nat → Config M → Config M → Prop where
  | nil (start : Config M) : RunBatch M [] start start
  | cons {time : Nat} {times : List Nat} {start middle finish : Config M}
      (query : Runs M time start middle) (rest : RunBatch M times middle finish) :
      RunBatch M (time :: times) start finish

theorem batch_is_execution {M : Machine} {times : List Nat}
    {start finish : Config M} (batch : RunBatch M times start finish) :
    Runs M times.sum start finish := by
  induction batch with
  | nil => exact Runs.zero _
  | cons query _ ih => simpa using runs_append query ih

theorem charged_reusable_prefix {M : Machine} {build : Nat} {times : List Nat}
    {start prepared finish : Config M}
    (setup : Runs M build start prepared)
    (batch : RunBatch M times prepared finish) :
    Runs M (build + times.sum) start finish :=
  runs_append setup (batch_is_execution batch)

/-- Exact rational amortization avoids rounding away a charge. -/
def AmortizedBudget (build : Nat) (times : List Nat) (perQuery : Nat) : Prop :=
  build + times.sum ≤ times.length * perQuery

theorem amortized_not_first_answer :
    AmortizedBudget 1000 (List.replicate 100 10) 20 ∧ 20 < 1000 + 10 := by
  unfold AmortizedBudget
  decide

/-- Stored data bits on the three work stacks and two outputs. -/
def storageCells {M : Machine} (c : Config M) : Nat :=
  c.first.length + c.second.length + c.third.length + c.left.length + c.right.length

theorem stack_action_length_bound (action : StackAction) (bits : List Bool) :
    (action.apply bits).length ≤ bits.length + 1 := by
  cases action <;> simp [StackAction.apply]
  omega

theorem step_storage_bound {M : Machine} {c next : Config M}
    (h : step M c = some next) : storageCells next ≤ storageCells c + 5 := by
  cases hi : M.transition c.state c.first.head? c.second.head? c.third.head? with
  | halt => simp [step, hi] at h
  | proceed state first second third left right =>
      simp only [step, hi, Option.some.injEq] at h
      subst next
      have h1 := stack_action_length_bound first c.first
      have h2 := stack_action_length_bound second c.second
      have h3 := stack_action_length_bound third c.third
      have hl := emit_length_le left c.left
      have hr := emit_length_le right c.right
      simp only [storageCells]
      omega

theorem runs_storage_bound {M : Machine} {steps : Nat} {start finish : Config M}
    (run : Runs M steps start finish) :
    storageCells finish ≤ storageCells start + 5 * steps := by
  induction run with
  | zero => simp
  | succ first _ ih =>
      have grow := step_storage_bound first
      omega

/-- Bounding every execution prefix gives peak space, not just final size. -/
theorem peak_space_bound {M : Machine} {input : List Bool} {total : Nat} :
    ∀ elapsed finish, elapsed ≤ total → Runs M elapsed (initial M input) finish →
      storageCells finish ≤ input.length + 5 * total := by
  intro elapsed finish within trace
  have size := runs_storage_bound trace
  simp only [initial, storageCells, List.length_nil, Nat.add_zero] at size ⊢
  omega

theorem phased_peak_space_bound {M : Machine} {input : List Bool}
    (c : PhasedFactorExecution M input) :
    ∀ elapsed finish, elapsed ≤ c.firstAnswer →
      Runs M elapsed (initial M input) finish →
      storageCells finish ≤ input.length + 5 * c.firstAnswer :=
  peak_space_bound

end RSAMap.ExecutionComparison

#print axioms RSAMap.ExecutionComparison.runs_append
#print axioms RSAMap.ExecutionComparison.halting_runs_unique
#print axioms RSAMap.ExecutionComparison.factor_execution_time_unique
#print axioms RSAMap.ExecutionComparison.factor_execution_positive
#print axioms RSAMap.ExecutionComparison.factorsWithin_correct
#print axioms RSAMap.ExecutionComparison.littleO_implies_strictlyFaster
#print axioms RSAMap.ExecutionComparison.strictlyFaster_trans
#print axioms RSAMap.ExecutionComparison.worstTime_le_every_bound
#print axioms RSAMap.ExecutionComparison.worstTime_unique
#print axioms RSAMap.ExecutionComparison.worstCaseFaster_trans
#print axioms RSAMap.ExecutionComparison.phases_certify_firstAnswer
#print axioms RSAMap.ExecutionComparison.firstAnswer_includes_build
#print axioms RSAMap.ExecutionComparison.phased_uniform_bound
#print axioms RSAMap.ExecutionComparison.batch_is_execution
#print axioms RSAMap.ExecutionComparison.charged_reusable_prefix
#print axioms RSAMap.ExecutionComparison.amortized_not_first_answer
#print axioms RSAMap.ExecutionComparison.stack_action_length_bound
#print axioms RSAMap.ExecutionComparison.step_storage_bound
#print axioms RSAMap.ExecutionComparison.runs_storage_bound
#print axioms RSAMap.ExecutionComparison.peak_space_bound
#print axioms RSAMap.ExecutionComparison.phased_peak_space_bound
