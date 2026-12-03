import RSA.FiniteCompression
import RSA.WeightedPredicateCost

/-!
# Declared work of representative compression

The evaluator tests each distinct representative once and reconstructs accepted
original occurrences. On-domain idempotence and fibre-constant acceptance give
exact filtering semantics. Work cannot increase if every representative belongs
to the original domain: each label is distinct and its nonnegative charge was
already present there. Alternatively, a pointwise bound on representative charges
permits labels outside the domain.

The counters measure predicate calls and supplied natural-number charges only.
Canonicalization, deduplication, reconstruction, weight computation, and machine
time are outside these counters. No strict saving is asserted: charges can be
zero and a representative map can leave every input distinct.
-/

namespace RSA.WeightedCompression

open RSA.GeneralizedSieve RSA.ObservationFibres RSA.FiniteCompression

universe u

variable {α : Type u} {Good : α → Prop}

/-- A distinct subcollection cannot have greater total nonnegative weight,
even when its order differs from the containing list. -/
theorem sum_map_le_of_nodup_subset (weight : α → Nat) (small large : List α)
    (distinct : small.Nodup) (contained : small ⊆ large) :
    (small.map weight).sum ≤ (large.map weight).sum := by
  induction small generalizing large with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp distinct with ⟨notMember, tailDistinct⟩
    have member : x ∈ large := contained (by simp)
    rcases List.mem_iff_append.mp member with ⟨before, after, rfl⟩
    have tailContained : xs ⊆ before ++ after := by
      intro y hy
      have member := contained (List.mem_cons_of_mem x hy)
      have different : y ≠ x := by
        intro same
        exact notMember (same ▸ hy)
      simpa [different] using member
    have tailBound := ih (before ++ after) tailDistinct tailContained
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    simp only [List.map_append, List.sum_append] at tailBound
    omega

private theorem sum_map_mono_on (left right : α → Nat) (domain : List α)
    (bounded : ∀ x, x ∈ domain → left x ≤ right x) :
    (domain.map left).sum ≤ (domain.map right).sum := by
  induction domain with
  | nil => simp
  | cons x xs ih =>
    have head := bounded x (by simp)
    have tail := ih (fun y hy => bounded y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add head tail

/-- The measured representative pass is followed by original-order reconstruction. -/
def compressedPass [BEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α) :
    WeightedPredicateCost.Result α :=
  let measured := WeightedPredicateCost.pass f (representatives c domain)
  ⟨reconstruct c measured.output domain, measured.calls, measured.work⟩

theorem compressedPass_output [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.test.keep) :
    (compressedPass c f domain).output = run f.test domain := by
  change reconstruct c (WeightedPredicateCost.pass f (representatives c domain)).output
    domain = run f.test domain
  rw [WeightedPredicateCost.pass_output]
  exact compressFilter_eq_run c f.test domain idem respects

theorem compressedPass_calls [BEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α) :
    (compressedPass c f domain).calls = (representatives c domain).length := by
  simp only [compressedPass, WeightedPredicateCost.pass_calls]

theorem compressedPass_calls_le [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α) :
    (compressedPass c f domain).calls ≤ domain.length := by
  rw [compressedPass_calls]
  exact (representatives_nodup_length c domain).2

theorem compressedPass_work [BEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α) :
    (compressedPass c f domain).work =
      WeightedPredicateCost.weightSum f (representatives c domain) := by
  simp only [compressedPass, WeightedPredicateCost.pass_work]

/-- Closure suffices for arbitrary natural-number weights; no constancy of
the weight function on fibres is needed. This cost bound is independent of
the separate hypotheses establishing filtering correctness. -/
theorem compressedPass_work_le_of_closed [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α)
    (closed : ClosedOn c domain) :
    (compressedPass c f domain).work ≤ (WeightedPredicateCost.pass f domain).work := by
  rw [compressedPass_work, WeightedPredicateCost.pass_work]
  exact sum_map_le_of_nodup_subset f.weight (representatives c domain) domain
    (representatives_nodup_length c domain).1
    (fun _ member => representatives_closed c domain closed _ member)

/-- External representatives are also safe for work if each original point
can pay for the charge at its representative. Duplicate labels are charged once. -/
theorem compressedPass_work_le_of_pointwise [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α)
    (cheaper : ∀ x, x ∈ domain → f.weight (c x) ≤ f.weight x) :
    (compressedPass c f domain).work ≤ (WeightedPredicateCost.pass f domain).work := by
  rw [compressedPass_work, WeightedPredicateCost.pass_work]
  have contained : representatives c domain ⊆ domain.map c := by
    intro label member
    simpa only [representatives, List.mem_eraseDups] using member
  have deduplicated := sum_map_le_of_nodup_subset f.weight
    (representatives c domain) (domain.map c)
    (representatives_nodup_length c domain).1 contained
  have mapped := sum_map_mono_on (fun x => f.weight (c x)) f.weight domain cheaper
  rw [List.map_map] at deduplicated
  exact Nat.le_trans deduplicated mapped

/-- Terminal closed-domain result: exact output, exact representative call
count, and nonincrease of both counters relative to the direct weighted pass. -/
theorem compressedPass_closed_spec [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.test.keep)
    (closed : ClosedOn c domain) :
    (compressedPass c f domain).output = (WeightedPredicateCost.pass f domain).output ∧
      (compressedPass c f domain).calls = (representatives c domain).length ∧
      (compressedPass c f domain).calls ≤ (WeightedPredicateCost.pass f domain).calls ∧
      (compressedPass c f domain).work ≤ (WeightedPredicateCost.pass f domain).work := by
  refine ⟨?_, compressedPass_calls c f domain, ?_,
    compressedPass_work_le_of_closed c f domain closed⟩
  · rw [compressedPass_output c f domain idem respects, WeightedPredicateCost.pass_output]
  · rw [WeightedPredicateCost.pass_calls]
    exact compressedPass_calls_le c f domain

/-- The same terminal guarantee can use the pointwise charge condition instead
of closure, allowing an external representative with a justified smaller charge. -/
theorem compressedPass_pointwise_spec [BEq α] [LawfulBEq α] (c : α → α)
    (f : WeightedPredicateCost.WeightedFilter Good) (domain : List α)
    (idem : IdempotentOn c domain) (respects : Respects c f.test.keep)
    (cheaper : ∀ x, x ∈ domain → f.weight (c x) ≤ f.weight x) :
    (compressedPass c f domain).output = (WeightedPredicateCost.pass f domain).output ∧
      (compressedPass c f domain).calls ≤ (WeightedPredicateCost.pass f domain).calls ∧
      (compressedPass c f domain).work ≤ (WeightedPredicateCost.pass f domain).work := by
  refine ⟨?_, ?_, compressedPass_work_le_of_pointwise c f domain cheaper⟩
  · rw [compressedPass_output c f domain idem respects, WeightedPredicateCost.pass_output]
  · rw [WeightedPredicateCost.pass_calls]
    exact compressedPass_calls_le c f domain

/-- A sound all-accepting test with an expensive outside label. -/
def expensiveOutside : WeightedPredicateCost.WeightedFilter
    (fun x : Nat => x = 1 ∨ x = 2) where
  test := acceptAll
  weight x := if x = 0 then 1000 else 1

/-- Without either cost condition, correct reconstruction and fewer calls can
coexist with a larger work counter: two unit charges become one charge of 1000. -/
theorem external_representative_counterexample :
    IdempotentOn (fun _ : Nat => 0) [1, 2] ∧
    Respects (fun _ : Nat => 0) expensiveOutside.test.keep ∧
    ¬ ClosedOn (fun _ : Nat => 0) [1, 2] ∧
    ¬ (∀ x : Nat, x ∈ [1, 2] → expensiveOutside.weight 0 ≤ expensiveOutside.weight x) ∧
    (compressedPass (fun _ => 0) expensiveOutside [1, 2]).output = [1, 2] ∧
    (WeightedPredicateCost.pass expensiveOutside [1, 2]).output = [1, 2] ∧
    (WeightedPredicateCost.pass expensiveOutside [1, 2]).calls = 2 ∧
    (compressedPass (fun _ => 0) expensiveOutside [1, 2]).calls = 1 ∧
    (WeightedPredicateCost.pass expensiveOutside [1, 2]).work = 2 ∧
    (compressedPass (fun _ => 0) expensiveOutside [1, 2]).work = 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro _ _ _
    rfl
  · intro closed
    have member := closed 1 (by decide)
    exact (by decide : ¬ ((0 : Nat) ∈ [1, 2])) member
  · intro cheaper
    have bound := cheaper 1 (by decide)
    exact (by decide : ¬ expensiveOutside.weight 0 ≤ expensiveOutside.weight 1) bound
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end RSA.WeightedCompression
