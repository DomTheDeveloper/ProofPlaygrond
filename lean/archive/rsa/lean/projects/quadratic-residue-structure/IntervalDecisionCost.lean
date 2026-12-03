module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-!
# Certified interval decisions and the cost of a mathematical isolation trace

A supplied Boolean answer certifies whether a dyadic interval contains an
actual witness. A trace records one such answer for the left half at every
level. Its terminal constructor has no witness premise. Correctness follows
from the answer specification and initial existence; initial uniqueness then
identifies the unique original witness. No arithmetic decision implementation
or executable search driver is supplied here.

The depth is exactly `d` for width `2^d`. Padding a domain of size `M` with
non-witnesses gives exactly `Nat.clog 2 M` decisions. These are certified
interval decisions, not individual predicate applications or machine steps.

The work model charges construction, instance setup, every recorded decision's
setup/evaluation/certificate verification/branch work, terminal verification,
and output production. Charges are supplied natural numbers. A separate
adequacy proof is necessary to relate them to a concrete implementation.
The resulting bound makes no unconditional running-time claim.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- Membership in the half-open interval `[lower, lower + 2^depth)`. -/
def inDyadicInterval (lower depth x : Nat) : Prop :=
  lower ≤ x ∧ x < lower + 2 ^ depth

/-- A reported nonemptiness answer for one supplied interval. -/
structure IntervalDecision where
  lower : Nat
  depth : Nat
  nonempty : Bool
  deriving DecidableEq, Repr

/-- The specification concerns genuine witnesses, not a necessary filter's
possibly larger set of survivors. No method of supplying answers is assumed. -/
def CertifiedIntervalDecisions (P : Nat → Prop) (answer : Nat → Nat → Bool) : Prop :=
  ∀ lower depth, answer lower depth = true ↔
    ∃ x, inDyadicInterval lower depth x ∧ P x

/-- A proposition describing a balanced decision transcript. The tested
interval is the left half in both branches. A false answer retains the right
half. The terminal constructor deliberately contains no proof of `P lower`. -/
inductive IntervalDecisionTrace (answer : Nat → Nat → Bool) :
    Nat → Nat → Nat → List IntervalDecision → Prop where
  | terminal (lower : Nat) : IntervalDecisionTrace answer lower 0 lower []
  | takeLeft {lower depth witness : Nat} {rest : List IntervalDecision}
      (reported : answer lower depth = true)
      (tail : IntervalDecisionTrace answer lower depth witness rest) :
      IntervalDecisionTrace answer lower (depth + 1) witness
        (⟨lower, depth, true⟩ :: rest)
  | takeRight {lower depth witness : Nat} {rest : List IntervalDecision}
      (reported : answer lower depth = false)
      (tail : IntervalDecisionTrace answer (lower + 2 ^ depth) depth witness rest) :
      IntervalDecisionTrace answer lower (depth + 1) witness
        (⟨lower, depth, false⟩ :: rest)

/-- Every supplied answer function determines a finite mathematical trace.
Its existence alone does not imply that the terminal coordinate is a witness. -/
theorem intervalDecisionTrace_exists (answer : Nat → Nat → Bool) (lower depth : Nat) :
    ∃ witness records, IntervalDecisionTrace answer lower depth witness records := by
  induction depth generalizing lower with
  | zero => exact ⟨lower, [], .terminal lower⟩
  | succ depth ih =>
    cases reported : answer lower depth with
    | false =>
      obtain ⟨witness, records, trace⟩ := ih (lower + 2 ^ depth)
      exact ⟨witness, ⟨lower, depth, false⟩ :: records, .takeRight reported trace⟩
    | true =>
      obtain ⟨witness, records, trace⟩ := ih lower
      exact ⟨witness, ⟨lower, depth, true⟩ :: records, .takeLeft reported trace⟩

/-- One interval decision is recorded per level, including false answers. -/
theorem intervalDecisionTrace_length {answer : Nat → Nat → Bool}
    {lower depth witness : Nat} {records : List IntervalDecision}
    (trace : IntervalDecisionTrace answer lower depth witness records) :
    records.length = depth := by
  induction trace with
  | terminal => rfl
  | takeLeft reported tail ih => simp only [List.length_cons, ih]
  | takeRight reported tail ih => simp only [List.length_cons, ih]

/-- The terminal coordinate belongs to the initial interval, independently of
the truth of the supplied interval answers. -/
theorem intervalDecisionTrace_terminal_mem {answer : Nat → Nat → Bool}
    {lower depth witness : Nat} {records : List IntervalDecision}
    (trace : IntervalDecisionTrace answer lower depth witness records) :
    inDyadicInterval lower depth witness := by
  induction trace with
  | terminal lower => simp [inDyadicInterval]
  | @takeLeft lower depth witness rest reported tail ih =>
    simp only [inDyadicInterval, pow_succ, Nat.mul_two] at ih ⊢
    omega
  | @takeRight lower depth witness rest reported tail ih =>
    simp only [inDyadicInterval, pow_succ, Nat.mul_two] at ih ⊢
    omega

/-- Correct answers preserve nonemptiness down the trace and prove the
terminal coordinate is a witness. No uniqueness hypothesis is needed. -/
theorem intervalDecisionTrace_witness (P : Nat → Prop)
    {answer : Nat → Nat → Bool} (correct : CertifiedIntervalDecisions P answer)
    {lower depth witness : Nat} {records : List IntervalDecision}
    (trace : IntervalDecisionTrace answer lower depth witness records)
    (nonempty : ∃ x, inDyadicInterval lower depth x ∧ P x) : P witness := by
  induction trace with
  | terminal lower =>
    obtain ⟨x, member, good⟩ := nonempty
    have equal : x = lower := by
      simp only [inDyadicInterval, pow_zero] at member
      omega
    exact equal ▸ good
  | @takeLeft lower depth witness rest reported tail ih =>
    exact ih ((correct lower depth).mp reported)
  | @takeRight lower depth witness rest reported tail ih =>
    obtain ⟨x, member, good⟩ := nonempty
    have outsideLeft : ¬inDyadicInterval lower depth x := by
      intro inside
      have positive := (correct lower depth).mpr ⟨x, inside, good⟩
      simp [reported] at positive
    have rightMember : inDyadicInterval (lower + 2 ^ depth) depth x := by
      simp only [inDyadicInterval, pow_succ, Nat.mul_two] at member outsideLeft ⊢
      omega
    exact ih ⟨x, rightMember, good⟩

/-- Every recorded query is a proper dyadic subinterval of the original
interval. This supports a cost hypothesis restricted to one input domain. -/
def decisionWithin (lower depth : Nat) (query : IntervalDecision) : Prop :=
  lower ≤ query.lower ∧
    query.lower + 2 ^ query.depth ≤ lower + 2 ^ depth ∧ query.depth < depth

theorem intervalDecisionTrace_queries_within {answer : Nat → Nat → Bool}
    {lower depth witness : Nat} {records : List IntervalDecision}
    (trace : IntervalDecisionTrace answer lower depth witness records)
    (query : IntervalDecision) (member : query ∈ records) :
    decisionWithin lower depth query := by
  induction trace with
  | terminal => simp at member
  | @takeLeft lower depth witness rest reported tail ih =>
    have positive : 0 < (2 : Nat) ^ depth := pow_pos (by decide) _
    rcases List.mem_cons.mp member with same | later
    · subst query
      simp only [decisionWithin, pow_succ, Nat.mul_two]
      omega
    · have within := ih later
      simp only [decisionWithin, pow_succ, Nat.mul_two] at within ⊢
      omega
  | @takeRight lower depth witness rest reported tail ih =>
    have positive : 0 < (2 : Nat) ^ depth := pow_pos (by decide) _
    rcases List.mem_cons.mp member with same | later
    · subst query
      simp only [decisionWithin, pow_succ, Nat.mul_two]
      omega
    · have within := ih later
      simp only [decisionWithin, pow_succ, Nat.mul_two] at within ⊢
      omega

/-- Initial existence plus correct interval decisions is a sufficient
condition for a genuine singleton witness after exactly `depth` decisions. -/
theorem certified_interval_witness (P : Nat → Prop)
    (answer : Nat → Nat → Bool) (correct : CertifiedIntervalDecisions P answer)
    (lower depth : Nat) (nonempty : ∃ x, inDyadicInterval lower depth x ∧ P x) :
    ∃ witness records,
      IntervalDecisionTrace answer lower depth witness records ∧
      records.length = depth ∧ inDyadicInterval lower depth witness ∧ P witness := by
  obtain ⟨witness, records, trace⟩ := intervalDecisionTrace_exists answer lower depth
  exact ⟨witness, records, trace, intervalDecisionTrace_length trace,
    intervalDecisionTrace_terminal_mem trace,
    intervalDecisionTrace_witness P correct trace nonempty⟩

/-- With initial uniqueness, the isolated witness is the unique witness of
the entire original interval, rather than merely one selected witness. -/
theorem certified_isolation (P : Nat → Prop)
    (answer : Nat → Nat → Bool) (correct : CertifiedIntervalDecisions P answer)
    (lower depth : Nat) (unique : ∃! x, inDyadicInterval lower depth x ∧ P x) :
    ∃ witness records,
      IntervalDecisionTrace answer lower depth witness records ∧
      records.length = depth ∧ inDyadicInterval lower depth witness ∧ P witness ∧
      ∀ x, inDyadicInterval lower depth x → P x → x = witness := by
  obtain ⟨original, originalGood, onlyOriginal⟩ := unique
  obtain ⟨witness, records, trace, length, member, good⟩ :=
    certified_interval_witness P answer correct lower depth ⟨original, originalGood⟩
  refine ⟨witness, records, trace, length, member, good, ?_⟩
  intro x hx hp
  exact (onlyOriginal x ⟨hx, hp⟩).trans (onlyOriginal witness ⟨member, good⟩).symm

/-- A finite domain is padded only with non-witnesses. This gives a literal
ceiling-logarithm decision count; existence excludes the empty-domain case. -/
theorem certified_isolation_clog (P : Nat → Prop) (size : Nat)
    (answer : Nat → Nat → Bool)
    (correct : CertifiedIntervalDecisions (fun x => x < size ∧ P x) answer)
    (unique : ∃! x, x < size ∧ P x) :
    ∃ witness records,
      IntervalDecisionTrace answer 0 (Nat.clog 2 size) witness records ∧
      records.length = Nat.clog 2 size ∧ witness < size ∧ P witness ∧
      ∀ x, x < size → P x → x = witness := by
  have capacity : size ≤ 2 ^ Nat.clog 2 size := Nat.le_pow_clog (by decide) size
  obtain ⟨original, originalGood, onlyOriginal⟩ := unique
  have paddedUnique : ∃! x,
      inDyadicInterval 0 (Nat.clog 2 size) x ∧ (x < size ∧ P x) := by
    refine ⟨original, ?_, ?_⟩
    · exact ⟨⟨Nat.zero_le original, by simpa using lt_of_lt_of_le originalGood.1 capacity⟩,
        originalGood⟩
    · intro x hx
      exact onlyOriginal x hx.2
  obtain ⟨witness, records, trace, length, member, good, onlyWitness⟩ :=
    certified_isolation (fun x => x < size ∧ P x) answer correct 0
      (Nat.clog 2 size) paddedUnique
  refine ⟨witness, records, trace, length, good.1, good.2, ?_⟩
  intro x hx hp
  apply onlyWitness x
  · exact ⟨Nat.zero_le x, by simpa using lt_of_lt_of_le hx capacity⟩
  · exact ⟨hx, hp⟩

/-- Supplied charges for one recorded interval decision. `setup` includes
query encoding; `branch` includes choosing/storing the retained endpoints. -/
structure IntervalDecisionCharge where
  setup : Nat
  evaluation : Nat
  verification : Nat
  branch : Nat

def intervalDecisionWork (charge : IntervalDecisionCharge) : Nat :=
  charge.setup + charge.evaluation + charge.verification + charge.branch

/-- Exact declared work, extending the construction/setup/query/verification
model of `RSA.ReuseAccounting` with terminal and output charges. Instance
setup includes any work needed to establish/process the initial certificate.
The supplied charges must include their implementation costs before this can
be interpreted as an actual resource bound. -/
def intervalIsolationWork (build setup verify output : Nat)
    (charges : IntervalDecision → IntervalDecisionCharge)
    (records : List IntervalDecision) : Nat :=
  build + setup + (records.map (fun query => intervalDecisionWork (charges query))).sum +
    verify + output

/-- The sum charges every recorded decision, including repeated inputs and
all certificate checks. A common upper bound is an explicit hypothesis. -/
theorem intervalDecisionWork_sum_le (charges : IntervalDecision → IntervalDecisionCharge)
    (records : List IntervalDecision) (bound : Nat)
    (bounded : ∀ query, query ∈ records → intervalDecisionWork (charges query) ≤ bound) :
    (records.map (fun query => intervalDecisionWork (charges query))).sum ≤
      records.length * bound := by
  induction records with
  | nil => simp
  | cons query rest ih =>
    have headBound := bounded query (by simp)
    have tailBound := ih (fun other member => bounded other (by simp [member]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Exact trace depth supplies the number of decisions in the work bound.
This theorem does not assert that any of the supplied charges are small. -/
theorem intervalDecisionTrace_work_le {answer : Nat → Nat → Bool}
    {lower depth witness : Nat} {records : List IntervalDecision}
    (trace : IntervalDecisionTrace answer lower depth witness records)
    (build setup verify output bound : Nat)
    (charges : IntervalDecision → IntervalDecisionCharge)
    (bounded : ∀ query, query ∈ records → intervalDecisionWork (charges query) ≤ bound) :
    intervalIsolationWork build setup verify output charges records ≤
      build + setup + depth * bound + verify + output := by
  have sumBound := intervalDecisionWork_sum_le charges records bound bounded
  rw [intervalDecisionTrace_length trace] at sumBound
  simp only [intervalIsolationWork]
  omega

/-- Combined conditional isolation and full declared work. The cost
hypothesis is restricted to possible questions inside the original domain;
it is not a claim about an unimplemented oracle or a polynomial-time bound. -/
theorem certified_isolation_work (P : Nat → Prop)
    (answer : Nat → Nat → Bool) (correct : CertifiedIntervalDecisions P answer)
    (lower depth : Nat) (unique : ∃! x, inDyadicInterval lower depth x ∧ P x)
    (build setup verify output bound : Nat)
    (charges : IntervalDecision → IntervalDecisionCharge)
    (bounded : ∀ query, decisionWithin lower depth query →
      intervalDecisionWork (charges query) ≤ bound) :
    ∃ witness records,
      IntervalDecisionTrace answer lower depth witness records ∧
      records.length = depth ∧ inDyadicInterval lower depth witness ∧ P witness ∧
      (∀ x, inDyadicInterval lower depth x → P x → x = witness) ∧
      intervalIsolationWork build setup verify output charges records ≤
        build + setup + depth * bound + verify + output := by
  obtain ⟨witness, records, trace, length, member, good, uniqueWitness⟩ :=
    certified_isolation P answer correct lower depth unique
  refine ⟨witness, records, trace, length, member, good, uniqueWitness, ?_⟩
  apply intervalDecisionTrace_work_le trace build setup verify output bound charges
  intro query queryMember
  exact bounded query (intervalDecisionTrace_queries_within trace query queryMember)

/-- Literal logarithmic-depth version of the combined theorem. Costs remain
explicit even if construction or one interval certificate is expensive. -/
theorem certified_isolation_clog_work (P : Nat → Prop) (size : Nat)
    (answer : Nat → Nat → Bool)
    (correct : CertifiedIntervalDecisions (fun x => x < size ∧ P x) answer)
    (unique : ∃! x, x < size ∧ P x)
    (build setup verify output bound : Nat)
    (charges : IntervalDecision → IntervalDecisionCharge)
    (bounded : ∀ query, decisionWithin 0 (Nat.clog 2 size) query →
      intervalDecisionWork (charges query) ≤ bound) :
    ∃ witness records,
      IntervalDecisionTrace answer 0 (Nat.clog 2 size) witness records ∧
      records.length = Nat.clog 2 size ∧ witness < size ∧ P witness ∧
      (∀ x, x < size → P x → x = witness) ∧
      intervalIsolationWork build setup verify output charges records ≤
        build + setup + Nat.clog 2 size * bound + verify + output := by
  obtain ⟨witness, records, trace, length, member, good, uniqueWitness⟩ :=
    certified_isolation_clog P size answer correct unique
  refine ⟨witness, records, trace, length, member, good, uniqueWitness, ?_⟩
  apply intervalDecisionTrace_work_le trace build setup verify output bound charges
  intro query queryMember
  exact bounded query (intervalDecisionTrace_queries_within trace query queryMember)

/-- A necessary filter may accept the wrong singleton. Even its exact
positive survivor count cannot substitute for witness nonemptiness. -/
theorem necessary_filter_nonempty_counterexample :
    ∃ (P : Nat → Prop) (keep : Nat → Bool),
      (∀ x, P x → keep x = true) ∧
      (∃! x, x < 2 ∧ P x) ∧
      ((List.range 1).filter keep).length = 1 ∧
      ¬∃ x, x < 1 ∧ P x := by
  refine ⟨fun x => x = 1, fun _ => true, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rfl
  · exact ⟨1, by decide, fun _ h => h.2⟩
  · decide
  · rintro ⟨x, small, good⟩
    omega

end QuadraticResidueStructure
