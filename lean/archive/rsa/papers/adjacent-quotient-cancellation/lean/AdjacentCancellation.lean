import QuotientBlocks

/-!
# Exact adjacent-quotient cancellation

By Dom the Developer.

This module certifies adjacent floor increments, the unique possible divisor
inside each quotient block, and the actual endpoint-guard sum. The supplied
function is arbitrary; a complete totient implementation is outside its scope.
-/

namespace CertifiedCollision.AdjacentCancellation

open CertifiedCollision.QuotientBlocks

theorem adjacent_floor (n k : Nat) (positive : 0 < n) :
    n / k = (n - 1) / k + if k ∣ n then 1 else 0 := by
  have predecessor : n - 1 + 1 = n := by omega
  simpa only [predecessor] using (Nat.succ_div (a := n - 1) (b := k))

theorem adjacent_floor_dvd (n k : Nat) (positive : 0 < n) (divides : k ∣ n) :
    (n - 1) / k = n / k - 1 := by
  have equation := adjacent_floor n k positive
  simp only [if_pos divides] at equation
  rw [equation]
  simp only [Nat.add_sub_cancel]

theorem adjacent_floor_not_dvd (n k : Nat) (positive : 0 < n) (notDivides : ¬ k ∣ n) :
    n / k = (n - 1) / k := by
  simpa only [if_neg notDivides, Nat.add_zero] using adjacent_floor n k positive

/-- An additive statement avoids any truncated-subtraction assumption. -/
theorem adjacent_prefix_increment (S f : Nat → Nat)
    (increments : ∀ q, 0 < q → S q = S (q - 1) + f q)
    (n k : Nat) (positive : 0 < n) :
    S (n / k) = S ((n - 1) / k) + if k ∣ n then f (n / k) else 0 := by
  by_cases divides : k ∣ n
  · have equation := adjacent_floor n k positive
    simp only [if_pos divides] at equation ⊢
    have qpos : 0 < n / k := by
      rw [equation]
      exact Nat.zero_lt_succ _
    have previous := adjacent_floor_dvd n k positive divides
    rw [previous]
    exact increments _ qpos
  · simp only [if_neg divides, Nat.add_zero]
    rw [adjacent_floor_not_dvd n k positive divides]

theorem block_divisor_iff (n left k : Nat)
    (positive : 1 ≤ left) (within : left ≤ n)
    (lower : left ≤ k) (upper : k ≤ n / (n / left)) :
    k ∣ n ↔ k = n / (n / left) ∧
      (n / left) * (n / (n / left)) = n := by
  have bounds := block_bounds n left positive within
  have quotient := block_quotient n left k positive within lower upper
  constructor
  · intro divides
    have product : (n / left) * k = n := by
      rw [← quotient]
      exact Nat.div_mul_cancel divides
    have endpoint : n / (n / left) = k := by
      calc
        n / (n / left) = ((n / left) * k) / (n / left) :=
          congrArg (fun m => m / (n / left)) product.symm
        _ = k := Nat.mul_div_cancel_left k bounds.1
    exact ⟨endpoint.symm, by simpa only [endpoint] using product⟩
  · rintro ⟨endpoint, product⟩
    refine ⟨n / left, ?_⟩
    simpa only [endpoint, Nat.mul_comm] using product.symm

def divisorTerm (n : Nat) (f : Nat → Nat) (k : Nat) : Nat :=
  if k ∣ n then f (n / k) else 0

theorem sumOn_congr (f g : Nat → Nat) (xs : List Nat)
    (same : ∀ x, x ∈ xs → f x = g x) : sumOn f xs = sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have head := same x (by simp)
      have tail : ∀ y, y ∈ xs → f y = g y := fun y hy => same y (by simp [hy])
      simp only [sumOn, head, ih tail]

theorem range_single_endpoint (left right value : Nat) (ordered : left ≤ right) :
    sumOn (fun k => if k = right then value else 0)
      (List.range' left (right - left + 1)) = value := by
  have ending : left + (right - left) = right := by omega
  have prefixZero : sumOn (fun k => if k = right then value else 0)
      (List.range' left (right - left)) = 0 := by
    have constant := sumOn_constant (fun k => if k = right then value else 0)
      (List.range' left (right - left)) 0 (by
        intro k member
        obtain ⟨i, hi, hk⟩ := List.mem_range'.mp member
        have different : k ≠ right := by omega
        simp only [if_neg different])
    simpa only [Nat.mul_zero] using constant
  rw [← List.range'_append_1, ending, sumOn_append, prefixZero]
  simp [List.range', sumOn]

theorem block_cancellation (n left : Nat) (f : Nat → Nat)
    (positive : 1 ≤ left) (within : left ≤ n) :
    sumOn (divisorTerm n f)
      (List.range' left (n / (n / left) - left + 1)) =
      if (n / left) * (n / (n / left)) = n then f (n / left) else 0 := by
  have bounds := block_bounds n left positive within
  have pointwise : ∀ k, k ∈ List.range' left (n / (n / left) - left + 1) →
      divisorTerm n f k =
        if k = n / (n / left) then
          (if (n / left) * (n / (n / left)) = n then f (n / left) else 0)
        else 0 := by
    intro k member
    obtain ⟨i, hi, hk⟩ := List.mem_range'.mp member
    have lower : left ≤ k := by omega
    have upper : k ≤ n / (n / left) := by omega
    have divisor := block_divisor_iff n left k positive within lower upper
    have quotient := block_quotient n left k positive within lower upper
    unfold divisorTerm
    simp only [divisor, quotient]
    by_cases endpoint : k = n / (n / left) <;>
      by_cases guard : (n / left) * (n / (n / left)) = n <;>
      simp only [endpoint, guard, and_true, and_false, true_and, false_and, if_true, if_false]
  rw [sumOn_congr _ _ _ pointwise]
  exact range_single_endpoint _ _ _ bounds.2.1

def blockValue (n : Nat) (f : Nat → Nat) (block : Block) : Nat :=
  if block.quotient * block.right = n then f block.quotient else 0

def sumBlocks (g : Block → Nat) : List Block → Nat
  | [] => 0
  | block :: blocks => g block + sumBlocks g blocks

theorem sumBlocks_expand (n : Nat) (f : Nat → Nat) (blocks : List Block)
    (localSum : ∀ block, block ∈ blocks →
      sumOn (divisorTerm n f) (List.range' block.left (block.right - block.left + 1)) =
        blockValue n f block) :
    sumOn (divisorTerm n f) (expand blocks) = sumBlocks (blockValue n f) blocks := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      have head := localSum block (by simp)
      have tail : ∀ b, b ∈ blocks →
          sumOn (divisorTerm n f) (List.range' b.left (b.right - b.left + 1)) =
            blockValue n f b := fun b hb => localSum b (by simp [hb])
      simp only [expand, sumBlocks, sumOn_append, head, ih tail]

structure EndpointResult where
  value : Nat
  guardTests : Nat
  functionEvals : Nat
  calls : Nat
  deriving Repr

/-- One guard is tested per record; f is evaluated only at a surviving endpoint. -/
def endpointFold (n : Nat) (f : Nat → Nat) : List Block → EndpointResult
  | [] => ⟨0, 0, 0, 1⟩
  | block :: blocks =>
      let tail := endpointFold n f blocks
      if block.quotient * block.right = n then
        ⟨f block.quotient + tail.value, tail.guardTests + 1,
          tail.functionEvals + 1, tail.calls + 1⟩
      else
        ⟨tail.value, tail.guardTests + 1, tail.functionEvals, tail.calls + 1⟩

theorem endpointFold_value (n : Nat) (f : Nat → Nat) (blocks : List Block) :
    (endpointFold n f blocks).value = sumBlocks (blockValue n f) blocks := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
      by_cases guard : block.quotient * block.right = n
      · simp only [endpointFold, blockValue, sumBlocks, if_pos guard, ih]
      · simp only [endpointFold, blockValue, sumBlocks, if_neg guard, Nat.zero_add, ih]

theorem endpointFold_counters (n : Nat) (f : Nat → Nat) (blocks : List Block) :
    (endpointFold n f blocks).guardTests = blocks.length ∧
    (endpointFold n f blocks).calls = blocks.length + 1 ∧
    (endpointFold n f blocks).functionEvals =
      blocks.countP (fun block => block.quotient * block.right == n) := by
  induction blocks with
  | nil => simp [endpointFold]
  | cons block blocks ih =>
      obtain ⟨guards, calls, evals⟩ := ih
      by_cases guard : block.quotient * block.right = n
      · simp [endpointFold, guard, guards, calls, evals]
      · simp [endpointFold, guard, guards, calls, evals]

def endpoint (n : Nat) (f : Nat → Nat) (left : Nat) : EndpointResult :=
  endpointFold n f (grouped n (fun _ => 0) left).blocks

theorem endpoint_correct (n : Nat) (f : Nat → Nat) (left : Nat) (positive : 1 ≤ left) :
    (endpoint n f left).value =
      sumOn (divisorTerm n f) (List.range' left (n + 1 - left)) := by
  have localSum : ∀ block, block ∈ (grouped n (fun _ => 0) left).blocks →
      sumOn (divisorTerm n f) (List.range' block.left (block.right - block.left + 1)) =
        blockValue n f block := by
    intro block member
    have valid := groupedAux_blocks_valid (n + 1 - left) n (fun _ => 0) left block member
    obtain ⟨pos, lower, upper, quotient, right, _⟩ := valid
    have within : block.left ≤ n := Nat.le_trans lower upper
    have identity := block_cancellation n block.left f pos within
    simpa only [blockValue, right, quotient] using identity
  unfold endpoint
  rw [endpointFold_value, ← sumBlocks_expand n f _ localSum,
    grouped_partition n (fun _ => 0) left positive]

theorem endpoint_from_two (n : Nat) (f : Nat → Nat) :
    (endpoint n f 2).value = sumOn (divisorTerm n f) (List.range' 2 (n - 1)) := by
  rw [endpoint_correct n f 2 (by decide)]
  congr 2

theorem sumOn_add (f g : Nat → Nat) (xs : List Nat) :
    sumOn (fun k => f k + g k) xs = sumOn f xs + sumOn g xs := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
      simp only [sumOn, ih]
      omega

/-- The actual endpoint routine accounts for the entire adjacent-root change. -/
theorem adjacent_sum_additive (S f : Nat → Nat)
    (increments : ∀ q, 0 < q → S q = S (q - 1) + f q)
    (n left : Nat) (nPositive : 0 < n) (leftPositive : 1 ≤ left) :
    sumOn (fun k => S (n / k)) (List.range' left (n + 1 - left)) =
      sumOn (fun k => S ((n - 1) / k)) (List.range' left (n + 1 - left)) +
        (endpoint n f left).value := by
  have pointwise : ∀ k, k ∈ List.range' left (n + 1 - left) →
      S (n / k) = S ((n - 1) / k) + divisorTerm n f k := by
    intro k _
    exact adjacent_prefix_increment S f increments n k nPositive
  rw [sumOn_congr _ _ _ pointwise, sumOn_add,
    ← endpoint_correct n f left leftPositive]

theorem adjacent_sum_difference (S f : Nat → Nat)
    (increments : ∀ q, 0 < q → S q = S (q - 1) + f q)
    (n left : Nat) (nPositive : 0 < n) (leftPositive : 1 ≤ left) :
    sumOn (fun k => S (n / k)) (List.range' left (n + 1 - left)) -
      sumOn (fun k => S ((n - 1) / k)) (List.range' left (n + 1 - left)) =
        (endpoint n f left).value := by
  rw [adjacent_sum_additive S f increments n left nPositive leftPositive]
  exact Nat.add_sub_cancel_left _ _

end CertifiedCollision.AdjacentCancellation

#print axioms CertifiedCollision.AdjacentCancellation.adjacent_floor
#print axioms CertifiedCollision.AdjacentCancellation.adjacent_floor_dvd
#print axioms CertifiedCollision.AdjacentCancellation.adjacent_floor_not_dvd
#print axioms CertifiedCollision.AdjacentCancellation.adjacent_prefix_increment
#print axioms CertifiedCollision.AdjacentCancellation.block_divisor_iff
#print axioms CertifiedCollision.AdjacentCancellation.sumOn_congr
#print axioms CertifiedCollision.AdjacentCancellation.range_single_endpoint
#print axioms CertifiedCollision.AdjacentCancellation.block_cancellation
#print axioms CertifiedCollision.AdjacentCancellation.sumBlocks_expand
#print axioms CertifiedCollision.AdjacentCancellation.endpointFold_value
#print axioms CertifiedCollision.AdjacentCancellation.endpointFold_counters
#print axioms CertifiedCollision.AdjacentCancellation.endpoint_correct
#print axioms CertifiedCollision.AdjacentCancellation.endpoint_from_two
#print axioms CertifiedCollision.AdjacentCancellation.sumOn_add
#print axioms CertifiedCollision.AdjacentCancellation.adjacent_sum_additive
#print axioms CertifiedCollision.AdjacentCancellation.adjacent_sum_difference
