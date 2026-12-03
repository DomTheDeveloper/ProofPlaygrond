import Std

/-!
# Exact finite restart accounting

This is a finite probability/counting model, not a search implementation.
`outcomes` is a list of equiprobable outcome occurrences; `true` means success.
Repeated entries represent distinct occurrences with the same success flag.
`paths outcomes r` lists all independent length-r outcome strings with their
multiplicities. No random source or actual algorithm is assumed to realize it.

The stopping cost counts attempts through the first success, capped at r.
All expectation inequalities below are stated with denominators cleared, over
natural numbers. Reading them as expectations requires a nonempty outcome list
and the specified uniform product distribution. Setup is charged once; perTry
is a chosen common cost for each attempt. Runtime refinement is separate.
-/

namespace FiniteRestart

def paths (outcomes : List Bool) : Nat → List (List Bool)
  | 0 => [[]]
  | r + 1 => outcomes.flatMap fun flag => (paths outcomes r).map (flag :: ·)

def attempts : List Bool → Nat
  | [] => 0
  | flag :: rest => if flag then 1 else 1 + attempts rest

def failedPath : List Bool → Bool
  | [] => true
  | flag :: rest => !flag && failedPath rest

def weightedAttempts (total failed : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => total ^ (r + 1) + failed * weightedAttempts total failed r

def costNumerator (total failed rounds setup perTry : Nat) : Nat :=
  setup * total ^ rounds + perTry * weightedAttempts total failed rounds

theorem sum_append (left right : List Nat) :
    (left ++ right).sum = left.sum + right.sum := by
  induction left with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_assoc]

theorem sum_map_constant (xs : List α) (value : Nat) :
    (xs.map (fun _ => value)).sum = xs.length * value := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem sum_map_one_add (xs : List α) (f : α → Nat) :
    (xs.map (fun x => 1 + f x)).sum = xs.length + (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      omega

theorem paths_length (outcomes : List Bool) (rounds : Nat) :
    (paths outcomes rounds).length = outcomes.length ^ rounds := by
  induction rounds with
  | zero => simp [paths]
  | succ r ih =>
      simp only [paths, List.length_flatMap, List.length_map]
      rw [sum_map_constant, ih, Nat.pow_succ]
      exact Nat.mul_comm _ _

theorem attempts_sum_prepend (tails : List (List Bool)) (flag : Bool) :
    ((tails.map (flag :: ·)).map attempts).sum =
      tails.length + if flag then 0 else (tails.map attempts).sum := by
  cases flag with
  | false => simpa [List.map_map, attempts] using sum_map_one_add tails attempts
  | true =>
      rw [List.map_map]
      change (tails.map (fun _ => 1)).sum = tails.length + 0
      simpa using sum_map_constant tails 1

theorem attempts_sum_branches (outcomes : List Bool) (tails : List (List Bool)) :
    ((outcomes.flatMap fun flag => tails.map (flag :: ·)).map attempts).sum =
      outcomes.length * tails.length +
        (outcomes.filter (fun flag => !flag)).length * (tails.map attempts).sum := by
  induction outcomes with
  | nil => simp
  | cons flag rest ih =>
      simp only [List.flatMap_cons, List.map_append, sum_append, attempts_sum_prepend, ih]
      cases flag <;>
        simp [List.filter_cons, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The recurrence is exactly the sum of capped attempt counts over all paths. -/
theorem weightedAttempts_eq_path_sum (outcomes : List Bool) (rounds : Nat) :
    weightedAttempts outcomes.length
      (outcomes.filter (fun flag => !flag)).length rounds =
      ((paths outcomes rounds).map attempts).sum := by
  induction rounds with
  | zero => simp [weightedAttempts, paths, attempts]
  | succ r ih =>
      rw [paths, attempts_sum_branches, paths_length, ← ih]
      simp only [weightedAttempts, Nat.pow_succ]
      rw [Nat.mul_comm outcomes.length (outcomes.length ^ r)]

/-- Success and failure multiplicities partition the outcome occurrences. -/
theorem outcome_partition (outcomes : List Bool) :
    (outcomes.filter id).length +
      (outcomes.filter (fun flag => !flag)).length = outcomes.length := by
  induction outcomes with
  | nil => simp
  | cons flag rest ih =>
      cases flag <;> simp [List.filter_cons] <;> omega

/-- A full path fails exactly when each of its flags is a failure. -/
theorem failure_count_branches (outcomes : List Bool) (tails : List (List Bool)) :
    ((outcomes.flatMap fun flag => tails.map (flag :: ·)).filter failedPath).length =
      (outcomes.filter (fun flag => !flag)).length * (tails.filter failedPath).length := by
  induction outcomes with
  | nil => simp
  | cons flag rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ih]
      cases flag <;>
        simp [List.filter_map, Function.comp_def, failedPath, List.filter_cons,
          Nat.add_mul, Nat.add_comm]

/-- The exact all-failure multiplicity in the finite product space. -/
theorem failure_paths_count (outcomes : List Bool) (rounds : Nat) :
    ((paths outcomes rounds).filter failedPath).length =
      (outcomes.filter (fun flag => !flag)).length ^ rounds := by
  induction rounds with
  | zero => simp [paths, failedPath]
  | succ r ih =>
      rw [paths, failure_count_branches, ih, Nat.pow_succ, Nat.mul_comm]

/-- The exact finite geometric identity with all denominators cleared. -/
theorem weightedAttempts_identity (total successful failed rounds : Nat)
    (partition : successful + failed = total) :
    successful * weightedAttempts total failed rounds + total * failed ^ rounds =
      total ^ (rounds + 1) := by
  induction rounds with
  | zero => simp [weightedAttempts]
  | succ r ih =>
      calc
        successful * weightedAttempts total failed (r + 1) + total * failed ^ (r + 1) =
            successful * total ^ (r + 1) +
              failed * (successful * weightedAttempts total failed r + total * failed ^ r) := by
                simp only [weightedAttempts, Nat.pow_succ, Nat.mul_add]
                ac_rfl
        _ = successful * total ^ (r + 1) + failed * total ^ (r + 1) := by rw [ih]
        _ = (successful + failed) * total ^ (r + 1) := by rw [Nat.add_mul]
        _ = total ^ ((r + 1) + 1) := by
          simp only [partition, Nat.pow_succ]
          ac_rfl

/-- For positive total and success count this means E[attempts] <= total/successful. -/
theorem weightedAttempts_bound (total successful failed rounds : Nat)
    (partition : successful + failed = total) :
    successful * weightedAttempts total failed rounds ≤ total ^ (rounds + 1) := by
  have exactCount := weightedAttempts_identity total successful failed rounds partition
  omega

/-- Setup is charged once on every full outcome string, not once per attempt. -/
theorem expected_cost_bound (total successful failed rounds setup perTry : Nat)
    (partition : successful + failed = total) :
    successful * costNumerator total failed rounds setup perTry ≤
      (setup * successful + perTry * total) * total ^ rounds := by
  have bound := Nat.mul_le_mul_left perTry
    (weightedAttempts_bound total successful failed rounds partition)
  calc
    successful * costNumerator total failed rounds setup perTry =
        setup * successful * total ^ rounds +
          perTry * (successful * weightedAttempts total failed rounds) := by
            simp only [costNumerator, Nat.mul_add]
            ac_rfl
    _ ≤ setup * successful * total ^ rounds + perTry * total ^ (rounds + 1) :=
      Nat.add_le_add_left bound _
    _ = (setup * successful + perTry * total) * total ^ rounds := by
      simp only [Nat.pow_succ, Nat.add_mul]
      ac_rfl

/-- An integer certificate bounds finite expected cost after clearing total^rounds. -/
theorem finite_expected_budget (total successful failed rounds setup perTry budget : Nat)
    (partition : successful + failed = total) (positive : 0 < successful)
    (certificate : setup * successful + perTry * total ≤ budget * successful) :
    costNumerator total failed rounds setup perTry ≤ budget * total ^ rounds := by
  have first := expected_cost_bound total successful failed rounds setup perTry partition
  have second := Nat.mul_le_mul_right (total ^ rounds) certificate
  have joined := Nat.le_trans first second
  have rearranged :
      successful * costNumerator total failed rounds setup perTry ≤
        successful * (budget * total ^ rounds) := by
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using joined
  exact Nat.le_of_mul_le_mul_left rearranged positive

/-- A reciprocal success-probability cap bounds the finite expected attempt count. -/
theorem weightedAttempts_le_ratio (total successful failed rounds ratio : Nat)
    (partition : successful + failed = total) (positive : 0 < successful)
    (ratioBound : total ≤ successful * ratio) :
    weightedAttempts total failed rounds ≤ ratio * total ^ rounds := by
  have first : successful * weightedAttempts total failed rounds ≤ total * total ^ rounds := by
    simpa [Nat.pow_succ, Nat.mul_comm] using
      weightedAttempts_bound total successful failed rounds partition
  have second := Nat.mul_le_mul_right (total ^ rounds) ratioBound
  have joined := Nat.le_trans first second
  have rearranged : successful * weightedAttempts total failed rounds ≤
      successful * (ratio * total ^ rounds) := by
    simpa [Nat.mul_assoc] using joined
  exact Nat.le_of_mul_le_mul_left rearranged positive

/-- Per-attempt and reciprocal-success exponents add in the finite expected-work bound. -/
theorem finite_expected_exponent_bound
    (total successful failed rounds ratio perTry perExponent ratioExponent : Nat)
    (partition : successful + failed = total) (positive : 0 < successful)
    (ratioBound : total ≤ successful * ratio)
    (perTryBound : perTry ≤ 2 ^ perExponent)
    (ratioCap : ratio ≤ 2 ^ ratioExponent) :
    perTry * weightedAttempts total failed rounds ≤
      2 ^ (perExponent + ratioExponent) * total ^ rounds := by
  have attemptBound := weightedAttempts_le_ratio total successful failed rounds ratio
    partition positive ratioBound
  calc
    perTry * weightedAttempts total failed rounds ≤ perTry * (ratio * total ^ rounds) :=
      Nat.mul_le_mul_left perTry attemptBound
    _ = (perTry * ratio) * total ^ rounds := by rw [Nat.mul_assoc]
    _ ≤ (2 ^ perExponent * 2 ^ ratioExponent) * total ^ rounds :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul perTryBound ratioCap)
    _ = 2 ^ (perExponent + ratioExponent) * total ^ rounds := by rw [Nat.pow_add]

end FiniteRestart

#print axioms FiniteRestart.sum_append
#print axioms FiniteRestart.sum_map_constant
#print axioms FiniteRestart.sum_map_one_add
#print axioms FiniteRestart.paths_length
#print axioms FiniteRestart.attempts_sum_prepend
#print axioms FiniteRestart.attempts_sum_branches
#print axioms FiniteRestart.weightedAttempts_eq_path_sum
#print axioms FiniteRestart.outcome_partition
#print axioms FiniteRestart.failure_count_branches
#print axioms FiniteRestart.failure_paths_count
#print axioms FiniteRestart.weightedAttempts_identity
#print axioms FiniteRestart.weightedAttempts_bound
#print axioms FiniteRestart.expected_cost_bound
#print axioms FiniteRestart.finite_expected_budget
#print axioms FiniteRestart.weightedAttempts_le_ratio
#print axioms FiniteRestart.finite_expected_exponent_bound
