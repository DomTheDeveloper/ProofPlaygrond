import Std

/-!
# Exact finite aggregation from a supplied period

Repeated blocks are aggregated with their multiplicity, followed by a prefix
tail. `List.take` truncates an oversized tail; empty blocks are allowed. For a
sequence with a proved positive period, quotient and remainder give its exact
finite range representation. No period-finding procedure is supplied.

The compressed evaluator samples a supplied sequence at exactly `min n d`
indices and reuses those cached values. Its counter charges one supplied-value
evaluation per sample. Period discovery, proof construction, predicate internals,
list traversal, arithmetic bit complexity, and elapsed time are not counted.
-/

namespace RSA.PeriodicAggregate

universe u

/-- Expand q copies of a block and then at most r entries of that block. -/
def expand {α : Type u} (block : List α) (q r : Nat) : List α :=
  (List.replicate q block).flatten ++ block.take r

@[simp] theorem expand_empty {α : Type u} (q r : Nat) :
    expand ([] : List α) q r = [] := by
  simp [expand]

theorem expand_length {α : Type u} (block : List α) (q r : Nat) :
    (expand block q r).length = q * block.length + min r block.length := by
  simp [expand, List.sum_replicate_nat]

/-- Exact weighted aggregation; the tail is automatically truncated. -/
theorem weighted_sum_expand {α : Type u} (weight : α → Nat)
    (block : List α) (q r : Nat) :
    ((expand block q r).map weight).sum =
      q * (block.map weight).sum + ((block.take r).map weight).sum := by
  have repeated (k : Nat) :
      (((List.replicate k block).flatten).map weight).sum =
        k * (block.map weight).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.map_append,
        List.sum_append, ih, Nat.succ_mul]
      omega
  simp only [expand, List.map_append, List.sum_append, repeated]

theorem count_expand {α : Type u} (test : α → Bool)
    (block : List α) (q r : Nat) :
    (expand block q r).countP test =
      q * block.countP test + (block.take r).countP test := by
  have repeated (k : Nat) :
      ((List.replicate k block).flatten).countP test = k * block.countP test := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.countP_append,
        ih, Nat.succ_mul]
      omega
  simp only [expand, List.countP_append, repeated]

/-- Periodicity is supplied as a mathematical premise, not discovered. -/
def Periodic {α : Type u} (f : Nat → α) (d : Nat) : Prop :=
  ∀ i : Nat, f (i + d) = f i

theorem periodic_multiple {α : Type u} (f : Nat → α) (d : Nat)
    (periodic : Periodic f d) (i q : Nat) : f (i + q * d) = f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, periodic, ih]

private theorem periodic_range_shift {α : Type u} (f : Nat → α) (d : Nat)
    (periodic : Periodic f d) (q r : Nat) :
    ((List.range r).map (fun i => q * d + i)).map f = (List.range r).map f := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  change f (q * d + i) = f i
  rw [Nat.add_comm (q * d) i]
  exact periodic_multiple f d periodic i q

private theorem periodic_range_copies {α : Type u} (f : Nat → α) (d : Nat)
    (periodic : Periodic f d) (q : Nat) :
    (List.range (q * d)).map f =
      (List.replicate q ((List.range d).map f)).flatten := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append,
      periodic_range_shift f d periodic, ih, List.replicate_succ']
    simp

/-- The exact list representation, including order and multiplicity. -/
theorem periodic_range_expand {α : Type u} (f : Nat → α) (d n : Nat)
    (positive : 0 < d) (periodic : Periodic f d) :
    (List.range n).map f =
      expand ((List.range d).map f) (n / d) (n % d) := by
  have decomposition : n = n / d * d + n % d := (Nat.div_add_mod' n d).symm
  have tail : (((List.range d).map f).take (n % d)) =
      (List.range (n % d)).map f := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt n positive))]
  conv => lhs; rw [decomposition]
  rw [List.range_add, List.map_append, periodic_range_shift f d periodic,
    periodic_range_copies f d periodic]
  exact congrArg ((List.replicate (n / d) ((List.range d).map f)).flatten ++ ·) tail.symm

/-- A cached one-period block suffices for the weighted finite sum. -/
theorem periodic_sum (f : Nat → Nat) (d n : Nat)
    (positive : 0 < d) (periodic : Periodic f d) :
    ((List.range n).map f).sum =
      (n / d) * ((List.range d).map f).sum +
        (((List.range d).map f).take (n % d)).sum := by
  rw [periodic_range_expand f d n positive periodic]
  simpa only [List.map_id'] using
    weighted_sum_expand (fun x : Nat => x) ((List.range d).map f) (n / d) (n % d)

theorem periodic_count (test : Nat → Bool) (d n : Nat)
    (positive : 0 < d) (periodic : Periodic test d) :
    (List.range n).countP test =
      (n / d) * (List.range d).countP test +
        (((List.range d).map test).take (n % d)).countP (fun b => b) := by
  have h := congrArg (fun xs : List Bool => xs.countP (fun b => b))
    (periodic_range_expand test d n positive periodic)
  simpa only [List.countP_map, count_expand, Function.comp_def] using h

/-- Cached values and an explicit counter of supplied function evaluations. -/
structure Samples (α : Type u) where
  values : List α
  calls : Nat

/-- Each input index invokes the supplied function once, at this call site. -/
def sample {α : Type u} (f : Nat → α) : List Nat → Samples α
  | [] => ⟨[], 0⟩
  | i :: indices =>
    let value := f i
    let tail := sample f indices
    ⟨value :: tail.values, tail.calls + 1⟩

theorem sample_spec {α : Type u} (f : Nat → α) (indices : List Nat) :
    (sample f indices).values = indices.map f ∧
      (sample f indices).calls = indices.length := by
  induction indices with
  | nil => exact ⟨rfl, rfl⟩
  | cons i indices ih => simp [sample, ih.1, ih.2]

/-- An aggregate and the number of supplied-value evaluations used. -/
structure Aggregate where
  value : Nat
  calls : Nat

/-- The direct reference evaluator samples all n indices. -/
def directSum (f : Nat → Nat) (n : Nat) : Aggregate :=
  let sampled := sample f (List.range n)
  ⟨sampled.values.sum, sampled.calls⟩

theorem directSum_spec (f : Nat → Nat) (n : Nat) :
    (directSum f n).value = ((List.range n).map f).sum ∧
      (directSum f n).calls = n := by
  have sampled := sample_spec f (List.range n)
  simp [directSum, sampled.1, sampled.2]

/-- Sample one period once, reusing its cached prefix for the remainder.
When n < d, the direct short prefix avoids evaluating an unused full period.
The expansion list appears only in the correctness proof, never here. -/
def compressedSum (f : Nat → Nat) (d n : Nat) : Aggregate :=
  if n < d then directSum f n
  else
    let block := sample f (List.range d)
    ⟨(n / d) * block.values.sum + (block.values.take (n % d)).sum, block.calls⟩

/-- The call count is independent of periodicity; only correctness needs it. -/
theorem compressedSum_calls (f : Nat → Nat) (d n : Nat) :
    (compressedSum f d n).calls = min n d := by
  unfold compressedSum
  split
  · rename_i short
    rw [(directSum_spec f n).2, Nat.min_eq_left (Nat.le_of_lt short)]
  · rename_i long
    have sampled := (sample_spec f (List.range d)).2
    simp only [sampled, List.length_range, Nat.min_eq_right (by omega : d ≤ n)]

/-- Terminal weighted-sum result: exact value and exact callback accounting.
The bound is in supplied-value evaluations, not total running time. -/
theorem compressedSum_spec (f : Nat → Nat) (d n : Nat)
    (positive : 0 < d) (periodic : Periodic f d) :
    (compressedSum f d n).value = (directSum f n).value ∧
      (compressedSum f d n).calls = min n d ∧
      (compressedSum f d n).calls ≤ (directSum f n).calls := by
  constructor
  · unfold compressedSum
    split
    · rfl
    · have sampled := (sample_spec f (List.range d)).1
      rw [(directSum_spec f n).1]
      simpa only [sampled] using (periodic_sum f d n positive periodic).symm
  · constructor
    · exact compressedSum_calls f d n
    · rw [compressedSum_calls, (directSum_spec f n).2]
      exact Nat.min_le_left n d

private theorem indicator_sum (test : Nat → Bool) (indices : List Nat) :
    (indices.map (fun i => if test i then 1 else 0)).sum = indices.countP test := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases test i <;> simp <;> omega

/-- One predicate evaluation supplies one cached zero-or-one value. -/
def compressedCount (test : Nat → Bool) (d n : Nat) : Aggregate :=
  compressedSum (fun i => if test i then 1 else 0) d n

/-- Terminal Boolean-count result, with no enumeration of the expanded range
inside the compressed evaluator. The full range appears in the specification. -/
theorem compressedCount_spec (test : Nat → Bool) (d n : Nat)
    (positive : 0 < d) (periodic : Periodic test d) :
    (compressedCount test d n).value = (List.range n).countP test ∧
      (compressedCount test d n).calls = min n d ∧
      (compressedCount test d n).calls ≤ n := by
  have indicatorPeriodic : Periodic (fun i => if test i then 1 else 0) d := by
    intro i
    change (if test (i + d) then 1 else 0) = (if test i then 1 else 0)
    rw [periodic i]
  have specification := compressedSum_spec (fun i => if test i then 1 else 0)
    d n positive indicatorPeriodic
  have direct := directSum_spec (fun i => if test i then 1 else 0) n
  exact ⟨specification.1.trans (direct.1.trans (indicator_sum test (List.range n))),
    specification.2.1, by simpa only [compressedCount, direct.2] using specification.2.2⟩

end RSA.PeriodicAggregate
