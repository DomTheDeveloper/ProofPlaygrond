import Std

/-!
# A uniformity requirement for a growing family of stages

All costs in this module are abstract natural-valued functions. There is no
factor search, sieve, or actual algorithm-runtime interpretation. No list at a
large concrete input is evaluated.

Every fixed stage is eventually constant, but the first `input + 1` stages
have total cost `2 ^ input + input`. Thus pointwise asymptotic bounds over
stages cannot replace a bound uniform over all stages used at the given input.
-/

namespace UniformComposition

def stageCost (input stage : Nat) : Nat :=
  if stage = input then 2 ^ input else 1

def combinedCost (input : Nat) : Nat :=
  ((List.range (input + 1)).map (stageCost input)).sum

/-- Each fixed stage has only one exceptional input and is eventually one. -/
theorem fixed_stage_eventually_one (stage : Nat) :
    ∃ threshold, ∀ input, threshold ≤ input → stageCost input stage = 1 := by
  refine ⟨stage + 1, ?_⟩
  intro input hinput
  have hne : stage ≠ input := by omega
  simp [stageCost, hne]

/-- The newly included stage has exponential declared cost. -/
theorem diagonal_cost (input : Nat) : stageCost input input = 2 ^ input := by
  simp [stageCost]

/-- The expensive stage is included in the stated growing family. -/
theorem diagonal_member (input : Nat) : input ∈ List.range (input + 1) := by
  simp

/-- The growing sum has an exact exponential-plus-linear formula. -/
theorem combined_exact (input : Nat) : combinedCost input = 2 ^ input + input := by
  have hmap : (List.range input).map (stageCost input) = List.replicate input 1 := by
    have h : (List.range input).map (stageCost input) =
        List.replicate (List.range input).length 1 := by
      apply List.map_eq_replicate_iff.mpr
      intro stage hstage
      have hlt : stage < input := List.mem_range.mp hstage
      have hne : stage ≠ input := by omega
      simp [stageCost, hne]
    simpa using h
  have hsumAppend : ∀ left right : List Nat,
      (left ++ right).sum = left.sum + right.sum := by
    intro left right
    induction left with
    | nil => simp
    | cons a rest ih => simp [ih, Nat.add_assoc]
  unfold combinedCost
  rw [List.range_succ, List.map_append, hsumAppend, hmap]
  simp [stageCost, Nat.add_comm]

/-- The exact cost is at least the included diagonal stage cost. -/
theorem combined_exponential_lower_bound (input : Nat) :
    2 ^ input ≤ combinedCost input := by
  rw [combined_exact]
  omega

/--
The two properties coexist: each fixed stage is eventually constant, while
the growing family is exponentially costly in the declared sum model.
-/
theorem pointwise_bounds_allow_exponential_composition :
    (∀ stage, ∃ threshold, ∀ input,
      threshold ≤ input → stageCost input stage = 1) ∧
    (∀ input, combinedCost input = 2 ^ input + input) := by
  exact ⟨fixed_stage_eventually_one, combined_exact⟩

end UniformComposition

#print axioms UniformComposition.fixed_stage_eventually_one
#print axioms UniformComposition.diagonal_cost
#print axioms UniformComposition.diagonal_member
#print axioms UniformComposition.combined_exact
#print axioms UniformComposition.combined_exponential_lower_bound
#print axioms UniformComposition.pointwise_bounds_allow_exponential_composition
