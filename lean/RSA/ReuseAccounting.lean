import Std

/-!
# Construction, per-query work, and exact reuse thresholds

This module accounts for supplied nonnegative resource charges. Construction is
paid once, including for an empty workload; setup, online work, and verification
are charged for every query. The space model retains an index while processing
queries sequentially, with only one query's temporary storage live at a time.
This is query-stage storage: construction workspace, concurrency, and retained
outputs require additional accounting outside the declared peak in this model.

The equations do not establish that a supplied charge bounds an implementation.
That obligation is separate. In particular, construction and verification may
not be omitted when translating a predicate-call improvement into a time claim.
-/

namespace RSA.ReuseAccounting

universe u

/-- The work and temporary storage charged to one query. -/
structure QueryCost where
  setup : Nat
  online : Nat
  verify : Nat
  temporarySpace : Nat

/-- Construction and persistent storage charged once for a reuse workload. -/
structure ReusePlan where
  build : Nat
  indexSpace : Nat

def queryWork (query : QueryCost) : Nat :=
  query.setup + query.online + query.verify

def workloadWork (plan : ReusePlan) (queries : List QueryCost) : Nat :=
  plan.build + (queries.map queryWork).sum

def maximumSpace : List QueryCost → Nat
  | [] => 0
  | query :: queries => max query.temporarySpace (maximumSpace queries)

def workloadPeak (plan : ReusePlan) (queries : List QueryCost) : Nat :=
  plan.indexSpace + maximumSpace queries

theorem workloadWork_nil (plan : ReusePlan) :
    workloadWork plan [] = plan.build := by
  simp [workloadWork]

theorem workloadWork_cons (plan : ReusePlan) (query : QueryCost)
    (queries : List QueryCost) :
    workloadWork plan (query :: queries) =
      workloadWork plan queries + queryWork query := by
  simp [workloadWork, Nat.add_assoc, Nat.add_comm]

/-- Concatenating workloads shares exactly one construction charge. -/
theorem workloadWork_append (plan : ReusePlan) (left right : List QueryCost) :
    workloadWork plan (left ++ right) + plan.build =
      workloadWork plan left + workloadWork plan right := by
  simp [workloadWork, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem maximumSpace_append (left right : List QueryCost) :
    maximumSpace (left ++ right) = max (maximumSpace left) (maximumSpace right) := by
  induction left with
  | nil => simp [maximumSpace]
  | cons query queries ih => simp [maximumSpace, ih, Nat.max_assoc]

theorem workloadPeak_append (plan : ReusePlan) (left right : List QueryCost) :
    workloadPeak plan (left ++ right) =
      max (workloadPeak plan left) (workloadPeak plan right) := by
  simp only [workloadPeak, maximumSpace_append]
  omega

theorem temporarySpace_le_peak (plan : ReusePlan) (queries : List QueryCost)
    (query : QueryCost) (member : query ∈ queries) :
    plan.indexSpace + query.temporarySpace ≤ workloadPeak plan queries := by
  suffices query.temporarySpace ≤ maximumSpace queries by
    simp only [workloadPeak]
    omega
  induction queries with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with same | later
    · subst query
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem workloadWork_replicate (plan : ReusePlan) (query : QueryCost) (count : Nat) :
    workloadWork plan (List.replicate count query) =
      plan.build + count * queryWork query := by
  induction count with
  | zero => simp [workloadWork]
  | succ count ih =>
    rw [List.replicate_succ, workloadWork_cons, ih, Nat.succ_mul]
    omega

theorem maximumSpace_replicate_succ (query : QueryCost) (count : Nat) :
    maximumSpace (List.replicate (count + 1) query) = query.temporarySpace := by
  induction count with
  | zero => simp [maximumSpace]
  | succ count ih => simp [List.replicate_succ, maximumSpace] at ih ⊢; omega

/-- In this sequential storage model, reuse does not multiply the peak scratch. -/
theorem workloadPeak_replicate_succ (plan : ReusePlan) (query : QueryCost)
    (count : Nat) :
    workloadPeak plan (List.replicate (count + 1) query) =
      plan.indexSpace + query.temporarySpace := by
  simp [workloadPeak, maximumSpace_replicate_succ]

/-- One initial construction replaces `count + 1` separate constructions. -/
theorem shared_construction_saving (plan : ReusePlan) (query : QueryCost)
    (count : Nat) :
    workloadWork plan (List.replicate (count + 1) query) + count * plan.build =
      (count + 1) * (plan.build + queryWork query) := by
  rw [workloadWork_replicate]
  simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Balance equation with extra construction and a proved per-query saving.
The per-query comparison includes setup, online work, and verification. -/
theorem uniform_comparison_balance
    (baseline alternative : ReusePlan) (baseQuery altQuery : QueryCost)
    (overhead saving count : Nat)
    (construction : alternative.build = baseline.build + overhead)
    (perQuery : queryWork baseQuery = queryWork altQuery + saving) :
    workloadWork alternative (List.replicate count altQuery) + count * saving =
      workloadWork baseline (List.replicate count baseQuery) + overhead := by
  simp only [workloadWork_replicate, construction, perQuery, Nat.mul_add]
  omega

theorem uniform_strict_improvement_iff
    (baseline alternative : ReusePlan) (baseQuery altQuery : QueryCost)
    (overhead saving count : Nat)
    (construction : alternative.build = baseline.build + overhead)
    (perQuery : queryWork baseQuery = queryWork altQuery + saving) :
    workloadWork alternative (List.replicate count altQuery) <
        workloadWork baseline (List.replicate count baseQuery) ↔
      overhead < count * saving := by
  have balance := uniform_comparison_balance baseline alternative baseQuery altQuery
    overhead saving count construction perQuery
  omega

theorem uniform_nonincrease_iff
    (baseline alternative : ReusePlan) (baseQuery altQuery : QueryCost)
    (overhead saving count : Nat)
    (construction : alternative.build = baseline.build + overhead)
    (perQuery : queryWork baseQuery = queryWork altQuery + saving) :
    workloadWork alternative (List.replicate count altQuery) ≤
        workloadWork baseline (List.replicate count baseQuery) ↔
      overhead ≤ count * saving := by
  have balance := uniform_comparison_balance baseline alternative baseQuery altQuery
    overhead saving count construction perQuery
  omega

/-- The first strictly profitable integer workload size is overhead / saving + 1. -/
theorem strict_break_even_iff
    (baseline alternative : ReusePlan) (baseQuery altQuery : QueryCost)
    (overhead saving count : Nat)
    (construction : alternative.build = baseline.build + overhead)
    (perQuery : queryWork baseQuery = queryWork altQuery + saving)
    (positive : 0 < saving) :
    workloadWork alternative (List.replicate count altQuery) <
        workloadWork baseline (List.replicate count baseQuery) ↔
      overhead / saving < count := by
  rw [uniform_strict_improvement_iff baseline alternative baseQuery altQuery
    overhead saving count construction perQuery]
  exact (Nat.div_lt_iff_lt_mul positive).symm

theorem first_answer_improves_iff
    (baseline alternative : ReusePlan) (baseQuery altQuery : QueryCost)
    (overhead saving : Nat)
    (construction : alternative.build = baseline.build + overhead)
    (perQuery : queryWork baseQuery = queryWork altQuery + saving) :
    workloadWork alternative [altQuery] < workloadWork baseline [baseQuery] ↔
      overhead < saving := by
  simpa using uniform_strict_improvement_iff baseline alternative baseQuery altQuery
    overhead saving 1 construction perQuery

/-- Aggregate supplied savings across arbitrary heterogeneous queries. -/
theorem heterogeneous_saving_balance {α : Type u}
    (base alt saved : α → Nat) (queries : List α)
    (comparison : ∀ x, x ∈ queries → base x = alt x + saved x) :
    (queries.map base).sum = (queries.map alt).sum + (queries.map saved).sum := by
  induction queries with
  | nil => simp
  | cons x xs ih =>
    have hx := comparison x (by simp)
    have hxs := ih (fun y hy => comparison y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, hx, hxs]
    omega

theorem heterogeneous_strict_improvement_iff {α : Type u}
    (base alt saved : α → Nat) (queries : List α) (common overhead : Nat)
    (comparison : ∀ x, x ∈ queries → base x = alt x + saved x) :
    common + overhead + (queries.map alt).sum < common + (queries.map base).sum ↔
      overhead < (queries.map saved).sum := by
  rw [heterogeneous_saving_balance base alt saved queries comparison]
  omega

/-- A smaller online charge may lose on the first answer and win after reuse. -/
theorem first_answer_loss_then_reuse_win :
    let baseline : ReusePlan := ⟨0, 0⟩
    let alternative : ReusePlan := ⟨12, 8⟩
    let baseQuery : QueryCost := ⟨0, 5, 0, 1⟩
    let altQuery : QueryCost := ⟨0, 2, 0, 1⟩
    workloadWork baseline [baseQuery] < workloadWork alternative [altQuery] ∧
    workloadWork baseline (List.replicate 4 baseQuery) =
      workloadWork alternative (List.replicate 4 altQuery) ∧
    workloadWork alternative (List.replicate 5 altQuery) <
      workloadWork baseline (List.replicate 5 baseQuery) ∧
    workloadPeak alternative (List.replicate 5 altQuery) = 9 := by
  decide

end RSA.ReuseAccounting
