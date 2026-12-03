import Sieve.Generator
import Sieve.SubsetDP

/-!
# Certified joint selection of a safe subset and its order

The finite catalog is every positional sublist of the supplied primitive IDs.
`generateFast` removes primitives that fail the supplied finite reference test.
Each remaining subset is scheduled by the proved subset DP; a minimum scan then
chooses a subset under declared construction/setup, repeated execution, and
final-verifier charges. All compared plans have the same exact verified output.

Primitive IDs must be unique, but predicate contents and candidates may repeat.
The reference predicate and domain are supplied; finite soundness is not a proof
on unseen points. No eligibility or memory-budget constraint is implicit here.

`commonPlanning` is a caller-supplied common charge. It does not affect the winner
and is not an automatically measured bound. The included direct-verification
candidate pays this same charge; an outside direct run can skip synthesis and
avoid that overhead. Planning actually scores the empty
baseline and every generated subset, then recomputes the winning subset's DP
once. Counts below expose these calls and summed DP rows. Table lookup, primitive
checking, populations, scanning, verification internals, allocation, and bit time
are not certified by these counts. This is a finite reference synthesizer.
-/
namespace CertifiedSieve.Synthesis

structure Choice where
  selected : List Nat
  charge : Nat
  scoreCalls : Nat
  deriving Repr

def chooseSubset (eval : Nat → α → Bool) (good : α → Bool)
    (domain : List α) (labels : List Nat) (score : List Nat → Nat) : Choice :=
  let initial := score []
  let chosen := Schedule.scanMin score ([], initial)
    (Generator.generateFast eval good domain labels)
  ⟨chosen.order, chosen.cost, chosen.scoreCalls + 1⟩

theorem chooseSubset_certificate (eval : Nat → α → Bool) (good : α → Bool)
    (domain : List α) (labels : List Nat) (score : List Nat → Nat) :
    let c := chooseSubset eval good domain labels score
    c.selected ∈ Generator.generate eval good domain labels ∧
    c.charge = score c.selected ∧
    (∀ other, other ∈ Generator.generate eval good domain labels → c.charge ≤ score other) ∧
    c.scoreCalls = 2 ^ (Generator.safeLabels eval good domain labels).length + 1 := by
  have h := Schedule.scanMin_spec score ([], score [])
    (Generator.generateFast eval good domain labels) rfl
  refine ⟨?_, h.2.1, ?_, ?_⟩
  · rcases h.1 with he | hm
    · simp only [chooseSubset, he]
      exact Generator.generate_contains_empty eval good domain labels
    · simpa only [chooseSubset, Generator.generateFast_eq_generate] using hm
  · intro other ho
    apply h.2.2.2.1 other
    simpa only [Generator.generateFast_eq_generate] using ho
  · simp only [chooseSubset, h.2.2.2.2.1, Generator.generateFast_cardinality]

def optimalOrder (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (selected : List Nat) : List Nat :=
  (SubsetDP.weightedPlan selected eval weight domain).order

def executionCharge (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (verifyWeight : Nat) (order : List Nat) : Nat :=
  let result := Schedule.runLabels eval weight order domain
  result.2 + verifyWeight * result.1.length

def totalCharge (eval : Nat → α → Bool) (weight : Nat → Nat) (domain : List α)
    (build setup : List Nat → Nat) (uses verifyWeight commonPlanning : Nat)
    (selected order : List Nat) : Nat :=
  commonPlanning + build selected + setup selected +
    uses * executionCharge eval weight domain verifyWeight order

def score (eval : Nat → α → Bool) (weight : Nat → Nat) (domain : List α)
    (build setup : List Nat → Nat) (uses verifyWeight commonPlanning : Nat)
    (selected : List Nat) : Nat :=
  totalCharge eval weight domain build setup uses verifyWeight commonPlanning selected
    (optimalOrder eval weight domain selected)

theorem runLabels_permutation (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (selected order : List Nat) (permuted : order.Perm selected) :
    (Schedule.runLabels eval weight order domain).1 =
      (Schedule.runLabels eval weight selected domain).1 := by
  rw [Schedule.runLabels_result, Schedule.runLabels_result]
  exact permutation_invariant (permuted.map eval) domain

theorem optimal_order_execution_minimum (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (verifyWeight : Nat) (selected order : List Nat)
    (unique : selected.Nodup) (permuted : order.Perm selected) :
    executionCharge eval weight domain verifyWeight (optimalOrder eval weight domain selected) ≤
      executionCharge eval weight domain verifyWeight order := by
  have h := SubsetDP.weightedPlan_unconditional_certificate selected eval weight domain unique
  have cost := h.2.2.1 order permuted
  rw [h.2.1] at cost
  simp only [executionCharge, optimalOrder]
  rw [h.2.2.2, runLabels_permutation eval weight domain selected order permuted]
  exact Nat.add_le_add_right cost _

theorem score_lower_bounds_order (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (build setup : List Nat → Nat) (uses verifyWeight commonPlanning : Nat)
    (selected order : List Nat) (unique : selected.Nodup) (permuted : order.Perm selected) :
    score eval weight domain build setup uses verifyWeight commonPlanning selected ≤
      totalCharge eval weight domain build setup uses verifyWeight commonPlanning selected order := by
  have h := optimal_order_execution_minimum eval weight domain verifyWeight selected order unique permuted
  exact Nat.add_le_add_left (Nat.mul_le_mul_left uses h) _

theorem common_planning_cancels (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (build setup : List Nat → Nat) (uses verifyWeight commonPlanning : Nat)
    (left leftOrder right rightOrder : List Nat) :
    totalCharge eval weight domain build setup uses verifyWeight commonPlanning left leftOrder ≤
      totalCharge eval weight domain build setup uses verifyWeight commonPlanning right rightOrder ↔
    totalCharge eval weight domain build setup uses verifyWeight 0 left leftOrder ≤
      totalCharge eval weight domain build setup uses verifyWeight 0 right rightOrder := by
  simp only [totalCharge, Nat.zero_add]
  omega

structure Result (α : Type) where
  selected : List Nat
  order : List Nat
  charge : Nat
  output : List α
  filterWork : Nat
  verifyWork : Nat
  scoreCalls : Nat
  dpCalls : Nat
  dpRows : Nat
  deriving Repr

/-- Sum of DP table rows over all subsets being scored, before baseline/rebuild. -/
def catalogRows (choices : List (List Nat)) : Nat :=
  (choices.map (fun selected => 2 ^ selected.length)).sum

def synthesize (eval : Nat → α → Bool) (weight : Nat → Nat) (good : α → Bool)
    (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) : Result α :=
  let objective := score eval weight domain build setup uses verifyWeight commonPlanning
  let c := chooseSubset eval good domain labels objective
  let p := SubsetDP.weightedPlan c.selected eval weight domain
  let actual := Schedule.runLabels eval weight p.order domain
  ⟨c.selected, p.order, c.charge, actual.1.filter good,
    actual.2, verifyWeight * actual.1.length,
    c.scoreCalls, c.scoreCalls + 1,
    catalogRows (Generator.generateFast eval good domain labels) + 1 + p.rows⟩

theorem generated_unique (eval : Nat → α → Bool) (good : α → Bool)
    (domain : List α) (labels selected : List Nat) (unique : labels.Nodup)
    (generated : selected ∈ Generator.generate eval good domain labels) : selected.Nodup :=
  unique.sublist ((Generator.generate_sound_and_complete eval good domain labels selected).mp generated).1

theorem safe_order_final_output (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (selected order : List Nat)
    (sound : Generator.soundCheck eval good domain selected = true)
    (permuted : order.Perm selected) :
    ((Schedule.runLabels eval weight order domain).1).filter good = domain.filter good := by
  rw [runLabels_permutation eval weight domain selected order permuted, Schedule.runLabels_result]
  exact Generator.final_verifier_exact eval good domain selected sound

theorem synthesize_certificate (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) (unique : labels.Nodup) :
    let r := synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning
    r.selected ∈ Generator.generate eval good domain labels ∧
    r.order.Perm r.selected ∧
    r.charge = totalCharge eval weight domain build setup uses verifyWeight commonPlanning r.selected r.order ∧
    r.output = domain.filter good ∧
    (∀ selected, selected ∈ Generator.generate eval good domain labels →
      ∀ order, order.Perm selected → r.charge ≤
        totalCharge eval weight domain build setup uses verifyWeight commonPlanning selected order) := by
  let objective := score eval weight domain build setup uses verifyWeight commonPlanning
  let c := chooseSubset eval good domain labels objective
  have hc := chooseSubset_certificate eval good domain labels objective
  have hu := generated_unique eval good domain labels c.selected unique hc.1
  have hp := SubsetDP.weightedPlan_unconditional_certificate c.selected eval weight domain hu
  refine ⟨hc.1, hp.1, hc.2.1, ?_, ?_⟩
  · apply safe_order_final_output eval weight good domain c.selected _ _ hp.1
    apply (Generator.soundCheck_iff eval good domain c.selected).mpr
    exact ((Generator.generate_sound_and_complete eval good domain labels c.selected).mp hc.1).2
  · intro selected generated order permuted
    exact Nat.le_trans (hc.2.2.1 selected generated)
      (score_lower_bounds_order eval weight domain build setup uses verifyWeight commonPlanning
        selected order (generated_unique eval good domain labels selected unique generated) permuted)

theorem synthesize_charge_ledger (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) :
    let r := synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning
    r.charge = commonPlanning + build r.selected + setup r.selected +
      uses * (r.filterWork + r.verifyWork) := by
  have h := chooseSubset_certificate eval good domain labels
    (score eval weight domain build setup uses verifyWeight commonPlanning)
  exact h.2.1

theorem synthesize_score_calls (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) :
    (synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning).scoreCalls =
      2 ^ (Generator.safeLabels eval good domain labels).length + 1 :=
  (chooseSubset_certificate eval good domain labels _).2.2.2

theorem synthesize_dp_calls (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) :
    (synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning).dpCalls =
      2 ^ (Generator.safeLabels eval good domain labels).length + 2 := by
  change (synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning).scoreCalls + 1 = _
  rw [synthesize_score_calls]

theorem catalogRows_append (left right : List (List Nat)) :
    catalogRows (left ++ right) = catalogRows left + catalogRows right := by
  simp only [catalogRows, List.map_append, SubsetDP.sum_append_nat]

theorem catalogRows_prefix (label : Nat) (choices : List (List Nat)) :
    catalogRows (choices.map (List.cons label)) = 2 * catalogRows choices := by
  induction choices with
  | nil => rfl
  | cons selected rest ih =>
    simp only [List.map_cons, catalogRows, List.sum_cons, List.length_cons, Nat.pow_succ] at *
    rw [ih]
    omega

theorem catalogRows_selections (labels : List Nat) :
    catalogRows (Generator.selections labels) = 3 ^ labels.length := by
  induction labels with
  | nil => rfl
  | cons label rest ih =>
    simp only [Generator.selections, catalogRows_append, catalogRows_prefix, ih,
      List.length_cons, Nat.pow_succ]
    omega

theorem catalogRows_is_dp_row_sum (eval : Nat → α → Bool) (weight : Nat → Nat)
    (domain : List α) (choices : List (List Nat)) :
    catalogRows choices =
      (choices.map (fun selected => (SubsetDP.weightedPlan selected eval weight domain).rows)).sum := by
  simp [SubsetDP.weightedPlan, SubsetDP.plan_rows, catalogRows]

theorem synthesize_dp_rows (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) :
    let r := synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning
    r.dpRows = 3 ^ (Generator.safeLabels eval good domain labels).length + 1 +
      2 ^ r.selected.length := by
  simp [synthesize, Generator.generateFast, catalogRows_selections,
    SubsetDP.weightedPlan, SubsetDP.plan_rows]

theorem synthesize_no_worse_than_scored_direct (eval : Nat → α → Bool) (weight : Nat → Nat)
    (good : α → Bool) (domain : List α) (labels : List Nat) (build setup : List Nat → Nat)
    (uses verifyWeight commonPlanning : Nat) (unique : labels.Nodup) :
    (synthesize eval weight good domain labels build setup uses verifyWeight commonPlanning).charge ≤
      commonPlanning + build [] + setup [] + uses * (verifyWeight * domain.length) := by
  have h := (synthesize_certificate eval weight good domain labels build setup uses verifyWeight
    commonPlanning unique).2.2.2.2 [] (Generator.generate_contains_empty eval good domain labels)
      [] (List.Perm.refl _)
  simpa [totalCharge, executionCharge, Schedule.runLabels, Schedule.weightedTests,
    Order.weightedPipeline] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem synthesis_fixture :
    let r := synthesize SubsetDP.exampleEval (fun _ => 1) (fun x => x == 10)
      (List.range 11) [0, 1, 2] (fun selected => 2 * selected.length)
      (fun selected => if selected.isEmpty then 0 else 3) 4 6 10
    r.selected = [1, 2] ∧ r.order = [1, 2] ∧ r.charge = 109 ∧ r.output = [10] ∧
      r.filterWork = 17 ∧ r.verifyWork = 6 ∧ r.scoreCalls = 9 ∧ r.dpCalls = 10 ∧ r.dpRows = 32 := by
  decide

end CertifiedSieve.Synthesis

#print axioms CertifiedSieve.Synthesis.chooseSubset_certificate
#print axioms CertifiedSieve.Synthesis.runLabels_permutation
#print axioms CertifiedSieve.Synthesis.optimal_order_execution_minimum
#print axioms CertifiedSieve.Synthesis.score_lower_bounds_order
#print axioms CertifiedSieve.Synthesis.common_planning_cancels
#print axioms CertifiedSieve.Synthesis.generated_unique
#print axioms CertifiedSieve.Synthesis.safe_order_final_output
#print axioms CertifiedSieve.Synthesis.synthesize_certificate
#print axioms CertifiedSieve.Synthesis.synthesize_charge_ledger
#print axioms CertifiedSieve.Synthesis.synthesize_score_calls
#print axioms CertifiedSieve.Synthesis.synthesize_dp_calls
#print axioms CertifiedSieve.Synthesis.catalogRows_append
#print axioms CertifiedSieve.Synthesis.catalogRows_prefix
#print axioms CertifiedSieve.Synthesis.catalogRows_selections
#print axioms CertifiedSieve.Synthesis.catalogRows_is_dp_row_sum
#print axioms CertifiedSieve.Synthesis.synthesize_dp_rows
#print axioms CertifiedSieve.Synthesis.synthesize_no_worse_than_scored_direct
#print axioms CertifiedSieve.Synthesis.synthesis_fixture
