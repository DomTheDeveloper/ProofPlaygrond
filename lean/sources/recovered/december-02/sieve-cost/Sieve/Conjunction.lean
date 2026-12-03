import Sieve.Optimizer

/-!
# Conjunction-aware congruence compilation

All tests compare the same two natural-number expressions. Their conjunction
is exactly congruence modulo the least common multiple of their moduli. The
empty conjunction has modulus one; modulus zero means exact equality.

The executable checker is complete for implications over all natural-number
pairs. It does not decide arbitrary predicate implication. Counts below charge
LCM or divisibility invocations, not their bit cost, allocation, or wall time.
-/

namespace CertifiedSieve.Conjunction

theorem congruent_dvd_sub {m a b : Nat} (h : Instances.Congruent m a b) :
    m ∣ a - b := by
  have eq : a - b = m * (a / m) - m * (b / m) := by
    calc
      a - b = (a % m + m * (a / m)) - (b % m + m * (b / m)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = m * (a / m) - m * (b / m) := by
        rw [h, Nat.add_sub_add_left]
  rw [eq]
  exact Nat.dvd_sub (Nat.dvd_mul_right m (a / m)) (Nat.dvd_mul_right m (b / m))

theorem congruent_of_dvd_sub {m a b : Nat} (order : b ≤ a) (h : m ∣ a - b) :
    Instances.Congruent m a b := by
  unfold Instances.Congruent
  calc
    a % m = ((a - b) + b) % m := by rw [Nat.sub_add_cancel order]
    _ = ((a - b) % m + b % m) % m := Nat.add_mod _ _ _
    _ = b % m := by simp [Nat.mod_eq_zero_of_dvd h]

theorem congruent_lcm_iff (m n a b : Nat) :
    Instances.Congruent (Nat.lcm m n) a b ↔
      Instances.Congruent m a b ∧ Instances.Congruent n a b := by
  constructor
  · intro h
    exact ⟨Instances.modulus_refinement (Nat.dvd_lcm_left m n) h,
      Instances.modulus_refinement (Nat.dvd_lcm_right m n) h⟩
  · rintro ⟨hm, hn⟩
    by_cases order : b ≤ a
    · exact congruent_of_dvd_sub order
        (Nat.lcm_dvd (congruent_dvd_sub hm) (congruent_dvd_sub hn))
    · have swapped := congruent_of_dvd_sub (Nat.le_of_not_ge order)
        (Nat.lcm_dvd (congruent_dvd_sub hm.symm) (congruent_dvd_sub hn.symm))
      exact swapped.symm

def combinedModulus : List Nat → Nat
  | [] => 1
  | m :: ms => Nat.lcm m (combinedModulus ms)

theorem combinedModulus_congruent_iff (moduli : List Nat) (a b : Nat) :
    Instances.Congruent (combinedModulus moduli) a b ↔
      ∀ m, m ∈ moduli → Instances.Congruent m a b := by
  induction moduli with
  | nil => simp [combinedModulus, Instances.Congruent, Nat.mod_one]
  | cons m ms ih => simp [combinedModulus, congruent_lcm_iff, ih]

theorem combinedModulus_nil : combinedModulus [] = 1 := rfl

theorem combinedModulus_singleton (m : Nat) : combinedModulus [m] = m := by
  simp [combinedModulus]

theorem zero_modulus_is_equality (a b : Nat) :
    Instances.Congruent 0 a b ↔ a = b := by
  simp [Instances.Congruent]

theorem modulus_dvd_combined {moduli : List Nat} {m : Nat} (member : m ∈ moduli) :
    m ∣ combinedModulus moduli := by
  induction moduli with
  | nil => simp at member
  | cons n ns ih =>
    rcases List.mem_cons.mp member with rfl | hm
    · exact Nat.dvd_lcm_left _ (combinedModulus ns)
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_lcm_right n (combinedModulus ns))

theorem lcm_eq_zero_iff (m n : Nat) : Nat.lcm m n = 0 ↔ m = 0 ∨ n = 0 := by
  constructor
  · intro h
    by_cases hm : m = 0
    · exact Or.inl hm
    · by_cases hn : n = 0
      · exact Or.inr hn
      · exact False.elim (Nat.lcm_ne_zero hm hn h)
  · rintro (hm | hn)
    · simp [hm]
    · simp [hn]

theorem combinedModulus_eq_zero_iff (moduli : List Nat) :
    combinedModulus moduli = 0 ↔ 0 ∈ moduli := by
  induction moduli with
  | nil => simp [combinedModulus]
  | cons m ms ih =>
    rw [combinedModulus, lcm_eq_zero_iff, ih]
    simp only [List.mem_cons, eq_comm]

def conjunctionChecker (known : List Nat) (next : Nat) : Bool :=
  decide (next ∣ combinedModulus known)

theorem conjunctionChecker_sound {α : Type} (left right : α → Nat) :
    Optimizer.CheckerSound (fun m => Instances.modularEqualityTest m left right)
      conjunctionChecker := by
  intro known next checked x satisfies
  have divides : next ∣ combinedModulus known := of_decide_eq_true checked
  apply (Instances.modularEqualityTest_spec next left right x).mpr
  apply Instances.modulus_refinement divides
  apply (combinedModulus_congruent_iff known (left x) (right x)).mpr
  intro m hm
  exact (Instances.modularEqualityTest_spec m left right x).mp (satisfies m hm)

/-- Completeness quantifies over all pairs, not only the image of fixed expressions. -/
theorem conjunctionChecker_complete (known : List Nat) (next : Nat) :
    conjunctionChecker known next = true ↔
      ∀ a b, (∀ m, m ∈ known → Instances.Congruent m a b) →
        Instances.Congruent next a b := by
  constructor
  · intro checked a b h
    exact Instances.modulus_refinement (of_decide_eq_true checked)
      ((combinedModulus_congruent_iff known a b).mpr h)
  · intro implication
    have h := implication (combinedModulus known) 0
      ((combinedModulus_congruent_iff known _ _).mp (by simp [Instances.Congruent]))
    apply decide_eq_true
    exact Nat.dvd_of_mod_eq_zero (by simpa [Instances.Congruent] using h)

/-- A negative answer comes with the explicit counterexample pair (LCM, 0). -/
theorem conjunctionChecker_false_witness (known : List Nat) (next : Nat)
    (negative : conjunctionChecker known next = false) :
    (∀ m, m ∈ known → Instances.Congruent m (combinedModulus known) 0) ∧
      ¬ Instances.Congruent next (combinedModulus known) 0 := by
  constructor
  · exact (combinedModulus_congruent_iff known _ _).mp (by simp [Instances.Congruent])
  · intro congruent
    have divides : next ∣ combinedModulus known :=
      Nat.dvd_of_mod_eq_zero (by simpa [Instances.Congruent] using congruent)
    have positive : conjunctionChecker known next = true := decide_eq_true divides
    rw [negative] at positive
    cases positive

theorem conjunction_pipeline_certificate {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    let eval := fun m => Instances.modularEqualityTest m left right
    (Cost.pipeline ((Optimizer.optimize conjunctionChecker moduli).map eval) xs).1 =
      (Cost.pipeline (moduli.map eval) xs).1 ∧
    (Cost.pipeline (moduli.map eval) xs).2 =
      (Cost.pipeline ((Optimizer.optimize conjunctionChecker moduli).map eval) xs).2 +
        Optimizer.savedCalls eval conjunctionChecker [] moduli xs :=
  Optimizer.optimize_certificate _ _ (conjunctionChecker_sound left right) moduli xs

def combinedModulusCounted : List Nat → Nat × Nat
  | [] => (1, 0)
  | m :: ms =>
      let rest := combinedModulusCounted ms
      (Nat.lcm m rest.1, rest.2 + 1)

theorem combinedModulusCounted_spec (moduli : List Nat) :
    combinedModulusCounted moduli = (combinedModulus moduli, moduli.length) := by
  induction moduli with
  | nil => rfl
  | cons m ms ih => simp [combinedModulusCounted, combinedModulus, ih]

/-- The aggregate is maintained incrementally; no retained-prefix fold is rerun. -/
def cachedOptimize (aggregate : Nat) : List Nat → List Nat
  | [] => []
  | m :: ms =>
      if decide (m ∣ aggregate) then cachedOptimize aggregate ms
      else m :: cachedOptimize (Nat.lcm m aggregate) ms

theorem cachedOptimize_eq_optimizeFrom (known tests : List Nat) :
    cachedOptimize (combinedModulus known) tests =
      Optimizer.optimizeFrom conjunctionChecker known tests := by
  induction tests generalizing known with
  | nil => rfl
  | cons m ms ih =>
    cases checked : decide (m ∣ combinedModulus known) with
    | false =>
      have next := ih (m :: known)
      simpa [cachedOptimize, Optimizer.optimizeFrom, conjunctionChecker,
        combinedModulus, checked] using congrArg (fun tail => m :: tail) next
    | true =>
      simpa [cachedOptimize, Optimizer.optimizeFrom, conjunctionChecker, checked]
        using ih known

/-- Output labels, top-level divisibility invocations, and LCM invocations. -/
def cachedCompile (aggregate : Nat) : List Nat → List Nat × Nat × Nat
  | [] => ([], 0, 0)
  | m :: ms =>
      if decide (m ∣ aggregate) then
        let rest := cachedCompile aggregate ms
        (rest.1, rest.2.1 + 1, rest.2.2)
      else
        let rest := cachedCompile (Nat.lcm m aggregate) ms
        (m :: rest.1, rest.2.1 + 1, rest.2.2 + 1)

theorem cachedCompile_spec (aggregate : Nat) (tests : List Nat) :
    cachedCompile aggregate tests =
      (cachedOptimize aggregate tests, tests.length,
        (cachedOptimize aggregate tests).length) := by
  induction tests generalizing aggregate with
  | nil => rfl
  | cons m ms ih =>
    cases checked : decide (m ∣ aggregate) <;>
      simp [cachedCompile, cachedOptimize, checked, ih]

theorem cached_pipeline_certificate {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    let eval := fun m => Instances.modularEqualityTest m left right
    (Cost.pipeline ((cachedOptimize 1 moduli).map eval) xs).1 =
      (Cost.pipeline (moduli.map eval) xs).1 ∧
    (Cost.pipeline (moduli.map eval) xs).2 =
      (Cost.pipeline ((cachedOptimize 1 moduli).map eval) xs).2 +
        Optimizer.savedCalls eval conjunctionChecker [] moduli xs := by
  have eq : cachedOptimize 1 moduli = Optimizer.optimize conjunctionChecker moduli :=
    cachedOptimize_eq_optimizeFrom [] moduli
  rw [eq]
  exact conjunction_pipeline_certificate left right moduli xs

theorem merged_sameAcceptance {α : Type} (left right : α → Nat) (moduli : List Nat) :
    SameAcceptance (moduli.map (fun m => Instances.modularEqualityTest m left right))
      [Instances.modularEqualityTest (combinedModulus moduli) left right] := by
  intro x
  simp [Accept, Instances.modularEqualityTest_spec, combinedModulus_congruent_iff]

theorem merged_run_eq {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    run (moduli.map (fun m => Instances.modularEqualityTest m left right)) xs =
      run [Instances.modularEqualityTest (combinedModulus moduli) left right] xs :=
  run_congr (merged_sameAcceptance left right moduli) xs

/-- Preserve the empty pipeline without introducing a vacuous modulo-one pass. -/
def fusedModuli : List Nat → List Nat
  | [] => []
  | m :: ms => [combinedModulus (m :: ms)]

theorem fused_pipeline_output {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    (Cost.pipeline ((fusedModuli moduli).map
      (fun m => Instances.modularEqualityTest m left right)) xs).1 =
    (Cost.pipeline (moduli.map (fun m => Instances.modularEqualityTest m left right)) xs).1 := by
  cases moduli with
  | nil => rfl
  | cons m ms =>
    simp only [fusedModuli, List.map_cons, List.map_nil,
      Bridge.pipeline_result_eq_run]
    exact (merged_run_eq left right (m :: ms) xs).symm

/-- Counts modular predicate calls only; the fused modulus may have more bits. -/
theorem fused_pipeline_calls_le {α : Type} (left right : α → Nat)
    (moduli : List Nat) (xs : List α) :
    (Cost.pipeline ((fusedModuli moduli).map
      (fun m => Instances.modularEqualityTest m left right)) xs).2 ≤
    (Cost.pipeline (moduli.map (fun m => Instances.modularEqualityTest m left right)) xs).2 := by
  cases moduli with
  | nil => exact Nat.le_refl _
  | cons m ms =>
    simp [fusedModuli, Cost.pipeline_cons, Cost.pipeline]

def productModuli : List Nat → Nat
  | [] => 1
  | m :: ms => m * productModuli ms

theorem combinedModulus_dvd_product (moduli : List Nat) :
    combinedModulus moduli ∣ productModuli moduli := by
  induction moduli with
  | nil => exact Nat.dvd_refl _
  | cons m ms ih =>
    apply Nat.lcm_dvd
    · exact ⟨productModuli ms, rfl⟩
    · exact Nat.dvd_trans ih ⟨m, Nat.mul_comm _ _⟩

theorem combinedModulus_le_product (moduli : List Nat)
    (positive : 0 < productModuli moduli) :
    combinedModulus moduli ≤ productModuli moduli :=
  Nat.le_of_dvd positive (combinedModulus_dvd_product moduli)

theorem genuine_conjunction_example :
    Optimizer.optimize (Optimizer.anyImplies Optimizer.modulusImplies) [2, 3, 6] =
      [2, 3, 6] ∧
    Optimizer.optimize conjunctionChecker [2, 3, 6] = [2, 3] ∧
    conjunctionChecker [2, 3] 6 = true ∧
    Optimizer.modulusImplies 2 6 = false ∧ Optimizer.modulusImplies 3 6 = false := by
  decide

theorem cached_and_fused_example :
    cachedCompile 1 [2, 3, 6, 1, 2, 3, 6] = ([2, 3], 7, 2) ∧
    fusedModuli [2, 3, 6, 1, 2, 3, 6] = [6] ∧
    Cost.pipeline
      ([2, 3, 6, 1, 2, 3, 6].map
        (fun m => Instances.modularEqualityTest m id (fun _ => 1))) (List.range 12) =
      ([1, 7], 28) ∧
    Cost.pipeline
      ([2, 3].map (fun m => Instances.modularEqualityTest m id (fun _ => 1)))
      (List.range 12) = ([1, 7], 18) ∧
    Cost.pipeline
      ([6].map (fun m => Instances.modularEqualityTest m id (fun _ => 1)))
      (List.range 12) = ([1, 7], 12) := by
  decide

theorem zero_and_empty_examples :
    combinedModulus [] = 1 ∧
    combinedModulus [2, 0, 3] = 0 ∧
    cachedCompile 1 [1, 0, 2, 0, 3] = ([0], 5, 1) ∧
    fusedModuli [] = [] ∧ fusedModuli [2, 0, 3] = [0] := by
  decide

end CertifiedSieve.Conjunction

#print axioms CertifiedSieve.Conjunction.congruent_dvd_sub
#print axioms CertifiedSieve.Conjunction.congruent_of_dvd_sub
#print axioms CertifiedSieve.Conjunction.congruent_lcm_iff
#print axioms CertifiedSieve.Conjunction.combinedModulus_congruent_iff
#print axioms CertifiedSieve.Conjunction.combinedModulus_nil
#print axioms CertifiedSieve.Conjunction.combinedModulus_singleton
#print axioms CertifiedSieve.Conjunction.zero_modulus_is_equality
#print axioms CertifiedSieve.Conjunction.modulus_dvd_combined
#print axioms CertifiedSieve.Conjunction.lcm_eq_zero_iff
#print axioms CertifiedSieve.Conjunction.combinedModulus_eq_zero_iff
#print axioms CertifiedSieve.Conjunction.conjunctionChecker_sound
#print axioms CertifiedSieve.Conjunction.conjunctionChecker_complete
#print axioms CertifiedSieve.Conjunction.conjunctionChecker_false_witness
#print axioms CertifiedSieve.Conjunction.conjunction_pipeline_certificate
#print axioms CertifiedSieve.Conjunction.combinedModulusCounted_spec
#print axioms CertifiedSieve.Conjunction.cachedOptimize_eq_optimizeFrom
#print axioms CertifiedSieve.Conjunction.cachedCompile_spec
#print axioms CertifiedSieve.Conjunction.cached_pipeline_certificate
#print axioms CertifiedSieve.Conjunction.merged_sameAcceptance
#print axioms CertifiedSieve.Conjunction.merged_run_eq
#print axioms CertifiedSieve.Conjunction.fused_pipeline_output
#print axioms CertifiedSieve.Conjunction.fused_pipeline_calls_le
#print axioms CertifiedSieve.Conjunction.combinedModulus_dvd_product
#print axioms CertifiedSieve.Conjunction.combinedModulus_le_product
#print axioms CertifiedSieve.Conjunction.genuine_conjunction_example
#print axioms CertifiedSieve.Conjunction.cached_and_fused_example
#print axioms CertifiedSieve.Conjunction.zero_and_empty_examples
