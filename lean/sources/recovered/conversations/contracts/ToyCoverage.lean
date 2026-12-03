import PipelineContracts

/-!
# A coverage bridge for bounded educational divisor enumeration

The candidate constructor uses only a supplied integer bound. A checked
N-only inequality `N < (bound + 1)^2` proves that this constructor contains
the smaller factor of every product `N = a*b` with `2 ≤ a ≤ b`.

The experiment is limited separately to inputs below 2^24. This module proves
elementary arithmetic and finite-search contracts; it neither defines nor
claims an efficient cryptographic factor-recovery algorithm. It does not
formalize Python's square-root implementation. Predicate-call counts exclude
candidate construction and predicate internals.
-/

namespace ToyCoverage

def candidates (bound : Nat) : List Nat := List.range' 2 (bound - 1)

def ProperDivisor (n d : Nat) : Prop := 2 ≤ d ∧ d < n ∧ n % d = 0

def check (n d : Nat) : Bool := decide (2 ≤ d ∧ d < n ∧ n % d = 0)

def keep (n modulus d : Nat) : Bool := decide (n % modulus = 0 ∨ d % modulus ≠ 0)

def filters (n : Nat) (moduli : List Nat) : List (Nat → Bool) :=
  moduli.map (keep n)

theorem checker_exact (n d : Nat) : check n d = true ↔ ProperDivisor n d := by
  simp [check, ProperDivisor]

theorem candidate_mem_iff (bound d : Nat) :
    d ∈ candidates bound ↔ 2 ≤ d ∧ d ≤ bound := by
  unfold candidates
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, hd⟩
    omega
  · rintro ⟨lower, upper⟩
    exact ⟨d - 2, by omega, by omega⟩

theorem candidate_length (bound : Nat) :
    (candidates bound).length = bound - 1 := by
  simp [candidates]

theorem small_factor_le_bound (n a b bound : Nat)
    (ordered : a ≤ b) (product : n = a * b)
    (upper : n < (bound + 1) * (bound + 1)) : a ≤ bound := by
  apply Nat.le_of_not_gt
  intro tooLarge
  have step : bound + 1 ≤ a := tooLarge
  have squared : (bound + 1) * (bound + 1) ≤ a * a := Nat.mul_le_mul step step
  have paired : a * a ≤ a * b := Nat.mul_le_mul_left a ordered
  have bad := Nat.le_trans squared paired
  rw [← product] at bad
  exact Nat.not_le_of_gt upper bad

theorem smaller_factor_proper (n a b : Nat) (lower : 2 ≤ a)
    (ordered : a ≤ b) (product : n = a * b) : ProperDivisor n a := by
  have positive : 0 < a := by omega
  have second : 1 < b := by omega
  have strict := Nat.mul_lt_mul_of_pos_left second positive
  have less : a < n := by simpa only [Nat.mul_one, ← product] using strict
  refine ⟨lower, less, ?_⟩
  rw [product]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right a b)

theorem product_has_coverage (n a b bound : Nat) (lower : 2 ≤ a)
    (ordered : a ≤ b) (product : n = a * b)
    (upper : n < (bound + 1) * (bound + 1)) :
    CoverageContracts.Covers (check n) (candidates bound) := by
  refine ⟨a, (candidate_mem_iff bound a).mpr ?_, ?_⟩
  · exact ⟨lower, small_factor_le_bound n a b bound ordered product upper⟩
  · exact (checker_exact n a).mpr (smaller_factor_proper n a b lower ordered product)

theorem residue_keep_preserves (n modulus : Nat) (xs : List Nat) :
    CoverageContracts.Preserves (check n) (keep n modulus) xs := by
  intro d _ valid
  have proper := (checker_exact n d).mp valid
  simp only [keep, decide_eq_true_eq]
  by_cases divisible : d % modulus = 0
  · left
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero divisible)
        (Nat.dvd_of_mod_eq_zero proper.2.2))
  · exact Or.inr divisible

theorem direct_product_contract (n a b bound : Nat) (lower : 2 ≤ a)
    (ordered : a ≤ b) (product : n = a * b)
    (upper : n < (bound + 1) * (bound + 1)) :
    ∃ d ∈ candidates bound,
      (CoverageContracts.counted (check n) (candidates bound)).1 = some d ∧
      ProperDivisor n d ∧
      (CoverageContracts.counted (check n) (candidates bound)).2 ≤ bound - 1 := by
  have covered := product_has_coverage n a b bound lower ordered product upper
  rcases (CoverageContracts.search_complete_iff (check n) (candidates bound)).mpr
      covered with ⟨d, found⟩
  have sound := CoverageContracts.search_some_sound (check n) (candidates bound) d found
  refine ⟨d, sound.1, ?_, (checker_exact n d).mp sound.2, ?_⟩
  · rw [CoverageContracts.counted_value]
    exact found
  · simpa only [candidate_length] using
      CoverageContracts.counted_calls_le (check n) (candidates bound)

theorem filtered_product_contract (n a b bound : Nat) (moduli : List Nat)
    (lower : 2 ≤ a) (ordered : a ≤ b) (product : n = a * b)
    (upper : n < (bound + 1) * (bound + 1)) :
    ∃ d ∈ candidates bound,
      (PipelineContracts.countedSearch (filters n moduli) (check n) (candidates bound)).1 = some d ∧
      ProperDivisor n d ∧
      (PipelineContracts.countedSearch (filters n moduli) (check n) (candidates bound)).2 ≤
        (bound - 1) * (moduli.length + 1) := by
  have preserves : ∀ f ∈ filters n moduli,
      CoverageContracts.Preserves (check n) f (candidates bound) := by
    intro f member
    rcases List.mem_map.mp member with ⟨modulus, _, rfl⟩
    exact residue_keep_preserves n modulus (candidates bound)
  have covered := product_has_coverage n a b bound lower ordered product upper
  rcases PipelineContracts.pipeline_contract (filters n moduli) (check n)
      (candidates bound) preserves covered with ⟨d, member, found, valid, cost⟩
  refine ⟨d, member, found, (checker_exact n d).mp valid, ?_⟩
  simpa only [candidate_length, filters, List.length_map] using cost

theorem fixed_24_bit_coverage (n a b : Nat) (lower : 2 ≤ a)
    (ordered : a ≤ b) (product : n = a * b) (small : n < 16777216) :
    CoverageContracts.Covers (check n) (candidates 4095) := by
  apply product_has_coverage n a b 4095 lower ordered product
  exact small

end ToyCoverage

#print axioms ToyCoverage.checker_exact
#print axioms ToyCoverage.candidate_mem_iff
#print axioms ToyCoverage.candidate_length
#print axioms ToyCoverage.small_factor_le_bound
#print axioms ToyCoverage.smaller_factor_proper
#print axioms ToyCoverage.product_has_coverage
#print axioms ToyCoverage.residue_keep_preserves
#print axioms ToyCoverage.direct_product_contract
#print axioms ToyCoverage.filtered_product_contract
#print axioms ToyCoverage.fixed_24_bit_coverage
