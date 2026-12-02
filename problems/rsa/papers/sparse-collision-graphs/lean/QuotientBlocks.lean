import Std

/-!
# Certified quotient-grouped finite sums

Public byline: Dom the Developer.

The executable grouper replaces each maximal constant-quotient block by its
length times the supplied function value. Structural fuel is initialized to
the number of remaining indices; the proof establishes that it is sufficient.
The emitted blocks expand to the complete original interval in its original
order. The module does not assume or prove a totient recurrence and does not
formalize a separate Python cache or its arithmetic costs.
-/

namespace CertifiedCollision.QuotientBlocks

theorem floor_nesting (n i j : Nat) : (n / i) / j = n / (i * j) :=
  Nat.div_div_eq_div_mul n i j

theorem block_bounds (n left : Nat) (positive : 1 ≤ left) (within : left ≤ n) :
    0 < n / left ∧ left ≤ n / (n / left) ∧ n / (n / left) ≤ n := by
  have qpos : 0 < n / left :=
    (Nat.le_div_iff_mul_le positive).mpr (by simpa only [Nat.one_mul] using within)
  refine ⟨qpos, ?_, Nat.div_le_self _ _⟩
  apply (Nat.le_div_iff_mul_le qpos).mpr
  exact Nat.mul_div_le n left

theorem block_quotient (n left k : Nat) (positive : 1 ≤ left) (within : left ≤ n)
    (lower : left ≤ k) (upper : k ≤ n / (n / left)) : n / k = n / left := by
  have qpos := (block_bounds n left positive within).1
  have kpos : 0 < k := by omega
  have atMost : n / k ≤ n / left := Nat.div_le_div_left lower positive
  have product : k * (n / left) ≤ n := (Nat.le_div_iff_mul_le qpos).mp upper
  have atLeast : n / left ≤ n / k := by
    apply (Nat.le_div_iff_mul_le kpos).mpr
    simpa only [Nat.mul_comm] using product
  exact Nat.le_antisymm atMost atLeast

/-- The next index has strictly smaller quotient, even when it is past n. -/
theorem block_next_quotient (n left : Nat) (positive : 1 ≤ left) (within : left ≤ n) :
    n / (n / (n / left) + 1) < n / left := by
  have qpos := (block_bounds n left positive within).1
  have product : n < (n / (n / left) + 1) * (n / left) :=
    (Nat.div_lt_iff_lt_mul qpos).mp (Nat.lt_succ_self _)
  apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mpr
  simpa only [Nat.mul_comm] using product

/-- Inversion of a positive quotient is self-dual on the quotient set. -/
theorem quotient_self_dual (n i : Nat) (positive : 0 < n / i) :
    n / (n / (n / i)) = n / i := by
  have ipos : 1 ≤ i := by
    by_cases hi : 1 ≤ i
    · exact hi
    · have zero : i = 0 := by omega
      simp only [zero, Nat.div_zero] at positive
      omega
  have within : i ≤ n := by
    by_cases hi : i ≤ n
    · exact hi
    · have zero := Nat.div_eq_of_lt (by omega : n < i)
      omega
  have bounds := block_bounds n i ipos within
  exact block_quotient n i (n / (n / i)) ipos within bounds.2.1 (Nat.le_refl _)

/-- Distinct positive quotients cannot alias under the inverse-quotient index. -/
theorem quotient_index_injective (n i j : Nat)
    (positiveI : 0 < n / i) (positiveJ : 0 < n / j)
    (sameIndex : n / (n / i) = n / (n / j)) : n / i = n / j := by
  calc
    n / i = n / (n / (n / i)) := (quotient_self_dual n i positiveI).symm
    _ = n / (n / (n / j)) := congrArg (fun index => n / index) sameIndex
    _ = n / j := quotient_self_dual n j positiveJ

def sumOn (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumOn f xs

theorem sumOn_append (f : Nat → Nat) (xs ys : List Nat) :
    sumOn f (xs ++ ys) = sumOn f xs + sumOn f ys := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn, ih, Nat.add_assoc]

theorem sumOn_constant (f : Nat → Nat) (xs : List Nat) (value : Nat)
    (constant : ∀ x, x ∈ xs → f x = value) : sumOn f xs = xs.length * value := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
      have head : f x = value := constant x (by simp)
      have tail : ∀ y, y ∈ xs → f y = value := fun y hy => constant y (by simp [hy])
      simp only [sumOn, head, ih tail, List.length_cons, Nat.succ_mul]
      omega

theorem range_partition (left right n : Nat) (lower : left ≤ right) (upper : right ≤ n) :
    List.range' left (right - left + 1) ++ List.range' (right + 1) (n - right) =
      List.range' left (n + 1 - left) := by
  have next : left + (right - left + 1) = right + 1 := by omega
  have size : (right - left + 1) + (n - right) = n + 1 - left := by omega
  rw [← next, List.range'_append_1, size]

theorem block_sum (n left : Nat) (f : Nat → Nat)
    (positive : 1 ≤ left) (within : left ≤ n) :
    sumOn (fun k => f (n / k)) (List.range' left (n / (n / left) - left + 1)) =
      (n / (n / left) - left + 1) * f (n / left) := by
  have summed := sumOn_constant (fun k => f (n / k))
    (List.range' left (n / (n / left) - left + 1)) (f (n / left)) (by
      intro k member
      obtain ⟨i, hi, hk⟩ := List.mem_range'.mp member
      have bounds := block_bounds n left positive within
      have lower : left ≤ k := by omega
      have upper : k ≤ n / (n / left) := by omega
      change f (n / k) = f (n / left)
      rw [block_quotient n left k positive within lower upper])
  simpa only [List.length_range'] using summed

structure Block where
  left : Nat
  right : Nat
  quotient : Nat
  deriving Repr, BEq

def expand : List Block → List Nat
  | [] => []
  | block :: blocks =>
      List.range' block.left (block.right - block.left + 1) ++ expand blocks

structure Result where
  value : Nat
  blocks : List Block
  coveredTerms : Nat
  functionEvals : Nat
  calls : Nat
  deriving Repr

/--
Each active step evaluates f once and recurses at right+1. The public wrapper
supplies enough structural fuel, as proved below; empty intervals stop at once.
-/
def groupedAux : Nat → Nat → (Nat → Nat) → Nat → Result
  | 0, _, _, _ => ⟨0, [], 0, 0, 1⟩
  | fuel + 1, n, f, left =>
      if 1 ≤ left ∧ left ≤ n then
        let q := n / left
        let right := n / q
        let tail := groupedAux fuel n f (right + 1)
        ⟨(right - left + 1) * f q + tail.value,
          ⟨left, right, q⟩ :: tail.blocks,
          right - left + 1 + tail.coveredTerms,
          tail.functionEvals + 1, tail.calls + 1⟩
      else ⟨0, [], 0, 0, 1⟩

def grouped (n : Nat) (f : Nat → Nat) (left : Nat) : Result :=
  groupedAux (n + 1 - left) n f left

def direct (n : Nat) (f : Nat → Nat) (left : Nat) : Nat :=
  sumOn (fun k => f (n / k)) (List.range' left (n + 1 - left))

/-- Every emitted record has valid bounds and its actual floor-division labels. -/
theorem groupedAux_blocks_valid (fuel n : Nat) (f : Nat → Nat) (left : Nat) :
    ∀ block, block ∈ (groupedAux fuel n f left).blocks →
      1 ≤ block.left ∧ block.left ≤ block.right ∧ block.right ≤ n ∧
      block.quotient = n / block.left ∧ block.right = n / block.quotient ∧
      0 < block.quotient := by
  induction fuel generalizing left with
  | zero => simp [groupedAux]
  | succ fuel ih =>
      by_cases active : 1 ≤ left ∧ left ≤ n
      · intro block member
        simp only [groupedAux, if_pos active, List.mem_cons] at member
        rcases member with same | later
        · subst block
          have bounds := block_bounds n left active.1 active.2
          exact ⟨active.1, bounds.2.1, bounds.2.2, rfl, rfl, bounds.1⟩
        · exact ih _ block later
      · simp [groupedAux, active]

/-- Simultaneously certify the value, exact interval partition, and counters. -/
theorem groupedAux_spec (fuel n : Nat) (f : Nat → Nat) (left : Nat)
    (positive : 1 ≤ left) (enough : n + 1 - left ≤ fuel) :
    let result := groupedAux fuel n f left
    result.value = direct n f left ∧
    expand result.blocks = List.range' left (n + 1 - left) ∧
    result.coveredTerms = n + 1 - left ∧
    result.functionEvals = result.blocks.length ∧
    result.calls = result.functionEvals + 1 := by
  induction fuel generalizing left with
  | zero =>
      have empty : n + 1 - left = 0 := by omega
      simp [groupedAux, direct, empty, sumOn, expand]
  | succ fuel ih =>
      by_cases within : left ≤ n
      · have active : 1 ≤ left ∧ left ≤ n := ⟨positive, within⟩
        have bounds := block_bounds n left positive within
        have nextFuel : n + 1 - (n / (n / left) + 1) ≤ fuel := by omega
        have nextPositive : 1 ≤ n / (n / left) + 1 := by omega
        obtain ⟨tailValue, tailExpand, tailCovered, tailEvals, tailCalls⟩ :=
          ih (n / (n / left) + 1) nextPositive nextFuel
        have tailLength : n + 1 - (n / (n / left) + 1) = n - n / (n / left) := by omega
        have ranges := range_partition left (n / (n / left)) n bounds.2.1 bounds.2.2
        have valueSplit : direct n f left =
            (n / (n / left) - left + 1) * f (n / left) +
              direct n f (n / (n / left) + 1) := by
          unfold direct
          rw [← ranges, sumOn_append, block_sum n left f positive within, tailLength]
        simp only [groupedAux, if_pos active]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [tailValue]
          exact valueSplit.symm
        · simp only [expand]
          rw [tailExpand, tailLength]
          exact ranges
        · rw [tailCovered]
          omega
        · simp only [List.length_cons, tailEvals]
        · rw [tailCalls]
      · have empty : n + 1 - left = 0 := by omega
        have inactive : ¬ (1 ≤ left ∧ left ≤ n) := fun active => within active.2
        simp [groupedAux, inactive, direct, empty, sumOn, expand]

theorem grouped_correct (n : Nat) (f : Nat → Nat) (left : Nat) (positive : 1 ≤ left) :
    (grouped n f left).value = direct n f left :=
  (groupedAux_spec (n + 1 - left) n f left positive (Nat.le_refl _)).1

/-- Expanding the returned blocks visits every original index exactly in order. -/
theorem grouped_partition (n : Nat) (f : Nat → Nat) (left : Nat) (positive : 1 ≤ left) :
    expand (grouped n f left).blocks = List.range' left (n + 1 - left) :=
  (groupedAux_spec (n + 1 - left) n f left positive (Nat.le_refl _)).2.1

theorem grouped_counters (n : Nat) (f : Nat → Nat) (left : Nat) (positive : 1 ≤ left) :
    (grouped n f left).coveredTerms = n + 1 - left ∧
    (grouped n f left).functionEvals = (grouped n f left).blocks.length ∧
    (grouped n f left).calls = (grouped n f left).functionEvals + 1 :=
  (groupedAux_spec (n + 1 - left) n f left positive (Nat.le_refl _)).2.2

/-- The requested sum over k = 2, ..., n, including n = 0 and n = 1. -/
theorem grouped_from_two (n : Nat) (f : Nat → Nat) :
    (grouped n f 2).value = sumOn (fun k => f (n / k)) (List.range' 2 (n - 1)) := by
  rw [grouped_correct n f 2 (by decide)]
  unfold direct
  congr 2

end CertifiedCollision.QuotientBlocks

#print axioms CertifiedCollision.QuotientBlocks.floor_nesting
#print axioms CertifiedCollision.QuotientBlocks.block_bounds
#print axioms CertifiedCollision.QuotientBlocks.block_quotient
#print axioms CertifiedCollision.QuotientBlocks.block_next_quotient
#print axioms CertifiedCollision.QuotientBlocks.quotient_self_dual
#print axioms CertifiedCollision.QuotientBlocks.quotient_index_injective
#print axioms CertifiedCollision.QuotientBlocks.sumOn_append
#print axioms CertifiedCollision.QuotientBlocks.sumOn_constant
#print axioms CertifiedCollision.QuotientBlocks.range_partition
#print axioms CertifiedCollision.QuotientBlocks.block_sum
#print axioms CertifiedCollision.QuotientBlocks.groupedAux_blocks_valid
#print axioms CertifiedCollision.QuotientBlocks.groupedAux_spec
#print axioms CertifiedCollision.QuotientBlocks.grouped_correct
#print axioms CertifiedCollision.QuotientBlocks.grouped_partition
#print axioms CertifiedCollision.QuotientBlocks.grouped_counters
#print axioms CertifiedCollision.QuotientBlocks.grouped_from_two
