import Sieve.Generator
import Sieve.Conjunction
import Sieve.ResourceCost

/-!
# A universally sound generated arithmetic-progression sieve family

The target property is `x % M = target % M`. Offered moduli are admitted by the
arithmetic condition `d ∣ M`, and every positional sublist of that catalog is
generated. Preservation is proved over all natural numbers; construction never
learns valid-point labels from a finite reference table.

Natural modulus zero means exact equality. Every natural number divides zero,
and zero divides only zero. The empty conjunction has aggregate modulus one.
An arbitrary finite domain is covered only as supplied; `range bound` covers
precisely the natural numbers below `bound`.

Divisibility invocations and list cons events are counted separately from
predicate calls and declared weighted work. Arithmetic bit costs, counter
arithmetic, allocation internals, and planning of an optimal order are excluded.
-/

namespace CertifiedSieve.ResidueFamily

def Good (modulus target x : Nat) : Prop := x % modulus = target % modulus

def keep (target modulus x : Nat) : Bool := decide (x % modulus = target % modulus)

theorem keep_spec (target modulus x : Nat) :
    keep target modulus x = true ↔ Good modulus target x := by simp [keep, Good]

theorem zero_target_property (target x : Nat) : Good 0 target x ↔ x = target := by
  simp [Good]

def catalog (modulus : Nat) (offered : List Nat) : List Nat :=
  offered.filter (fun d => decide (d ∣ modulus))

theorem mem_catalog (modulus : Nat) (offered : List Nat) (d : Nat) :
    d ∈ catalog modulus offered ↔ d ∈ offered ∧ d ∣ modulus := by simp [catalog]

theorem zero_catalog (offered : List Nat) : catalog 0 offered = offered := by
  simp [catalog]

theorem zero_mem_catalog_iff (modulus : Nat) (offered : List Nat) :
    0 ∈ catalog modulus offered ↔ 0 ∈ offered ∧ modulus = 0 := by
  simp [mem_catalog]

def generate (modulus : Nat) (offered : List Nat) : List (List Nat) :=
  Generator.selections (catalog modulus offered)

theorem generated_iff_catalog_sublist (modulus : Nat) (offered selected : List Nat) :
    selected ∈ generate modulus offered ↔ selected.Sublist (catalog modulus offered) :=
  Generator.mem_selections_iff _ _

theorem generated_cardinality (modulus : Nat) (offered : List Nat) :
    (generate modulus offered).length = 2 ^ (catalog modulus offered).length :=
  Generator.selections_length _

def Supported (modulus : Nat) (selected : List Nat) : Prop :=
  ∀ d, d ∈ selected → d ∣ modulus

theorem generated_supported (modulus : Nat) (offered selected : List Nat)
    (generated : selected ∈ generate modulus offered) : Supported modulus selected := by
  intro d hd
  exact ((mem_catalog modulus offered d).mp
    (((generated_iff_catalog_sublist modulus offered selected).mp generated).subset hd)).2

theorem generated_iff_supported_sublist (modulus : Nat) (offered selected : List Nat) :
    selected ∈ generate modulus offered ↔ selected.Sublist offered ∧ Supported modulus selected := by
  constructor
  · intro h
    exact ⟨((generated_iff_catalog_sublist modulus offered selected).mp h).trans
      List.filter_sublist, generated_supported modulus offered selected h⟩
  · rintro ⟨sublist, supported⟩
    have self : selected.filter (fun d => decide (d ∣ modulus)) = selected := by
      apply List.filter_eq_self.mpr
      intro d hd
      exact decide_eq_true (supported d hd)
    apply (generated_iff_catalog_sublist modulus offered selected).mpr
    exact self ▸ sublist.filter (fun d => decide (d ∣ modulus))

theorem supported_permutation (modulus : Nat) (selected order : List Nat)
    (supported : Supported modulus selected) (permuted : order.Perm selected) :
    Supported modulus order := by
  intro d hd
  exact supported d ((permuted.mem_iff).mp hd)

theorem primitive_preserves (modulus target d x : Nat)
    (divides : d ∣ modulus) (good : Good modulus target x) : keep target d x = true := by
  exact (keep_spec target d x).mpr (Instances.modulus_refinement divides good)

theorem supported_preserves (modulus target : Nat) (selected : List Nat)
    (supported : Supported modulus selected) (x : Nat) (good : Good modulus target x) :
    Generator.test (keep target) selected x = true := by
  apply (Generator.test_accepts_iff _ _ _).mpr
  intro d hd
  exact primitive_preserves modulus target d x (supported d hd) good

theorem every_generated_sieve_preserves (modulus target : Nat) (offered selected : List Nat)
    (generated : selected ∈ generate modulus offered) (x : Nat)
    (good : Good modulus target x) : Generator.test (keep target) selected x = true :=
  supported_preserves modulus target selected (generated_supported modulus offered selected generated)
    x good

theorem supported_aggregate_divides (modulus : Nat) (selected : List Nat)
    (supported : Supported modulus selected) : Conjunction.combinedModulus selected ∣ modulus := by
  induction selected with
  | nil => simp [Conjunction.combinedModulus]
  | cons d ds ih =>
    exact Nat.lcm_dvd (supported d (by simp))
      (ih (by intro e he; exact supported e (by simp [he])))

theorem generated_test_aggregate (target : Nat) (selected : List Nat) (x : Nat) :
    Generator.test (keep target) selected x = true ↔
      Good (Conjunction.combinedModulus selected) target x := by
  rw [Generator.test_accepts_iff]
  simp only [keep_spec]
  exact (Conjunction.combinedModulus_congruent_iff selected x target).symm

theorem good_add_period (modulus target : Nat) : Good modulus target (target + modulus) := by
  simp [Good]

theorem primitive_universally_sound_iff_divides (modulus target d : Nat) :
    (∀ x, Good modulus target x → keep target d x = true) ↔ d ∣ modulus := by
  constructor
  · intro sound
    have h := (keep_spec target d (target + modulus)).mp
      (sound (target + modulus) (good_add_period modulus target))
    simpa only [Nat.add_sub_cancel_left] using Conjunction.congruent_dvd_sub h
  · intro divides x good
    exact primitive_preserves modulus target d x divides good

/-- Completeness is within positional subsets of the offered congruence language. -/
theorem generation_universal_soundness_complete (modulus target : Nat)
    (offered selected : List Nat) :
    selected ∈ generate modulus offered ↔ selected.Sublist offered ∧
      ∀ x, Good modulus target x → Generator.test (keep target) selected x = true := by
  rw [generated_iff_supported_sublist]
  constructor
  · rintro ⟨sublist, supported⟩
    exact ⟨sublist, supported_preserves modulus target selected supported⟩
  · rintro ⟨sublist, sound⟩
    refine ⟨sublist, ?_⟩
    intro d hd
    apply (primitive_universally_sound_iff_divides modulus target d).mp
    intro x good
    exact (Generator.test_accepts_iff _ _ _).mp (sound x good) d hd

/-- A fixed natural residue class determines its period, including period zero. -/
theorem residue_classes_equal_iff (a b target : Nat) :
    (∀ x, Good a target x ↔ Good b target x) ↔ a = b := by
  constructor
  · intro same
    have hb : Good b target (target + a) := (same _).mp (good_add_period a target)
    have ha : Good a target (target + b) := (same _).mpr (good_add_period b target)
    have ba : b ∣ a := by
      simpa only [Nat.add_sub_cancel_left] using (Conjunction.congruent_dvd_sub hb)
    have ab : a ∣ b := by
      simpa only [Nat.add_sub_cancel_left] using (Conjunction.congruent_dvd_sub ha)
    exact Nat.dvd_antisymm ab ba
  · rintro rfl x
    rfl

theorem universal_exactness_iff_aggregate (modulus target : Nat) (selected : List Nat) :
    (∀ x, Generator.test (keep target) selected x = true ↔ Good modulus target x) ↔
      Conjunction.combinedModulus selected = modulus := by
  simp only [generated_test_aggregate]
  exact residue_classes_equal_iff _ _ target

theorem predicate_exact_of_aggregate (modulus target : Nat) (selected : List Nat)
    (aggregate : Conjunction.combinedModulus selected = modulus) :
    Generator.test (keep target) selected = keep target modulus := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [generated_test_aggregate, keep_spec, aggregate]

def execute (target : Nat) (selected domain : List Nat) : List Nat × Nat :=
  Generator.execute (keep target) selected domain

theorem execute_output (target : Nat) (selected domain : List Nat) :
    (execute target selected domain).1 = domain.filter (Generator.test (keep target) selected) := by
  rw [execute, Generator.execute_spec, Bridge.pipeline_result_eq_run]
  rfl

theorem execute_call_bound (target : Nat) (selected domain : List Nat) :
    (execute target selected domain).2 ≤ selected.length * domain.length := by
  rw [execute, Generator.execute_spec]
  simpa only [List.length_map] using Cost.pipeline_work_bound (selected.map (keep target)) domain

theorem execute_exact_of_aggregate (modulus target : Nat) (selected domain : List Nat)
    (aggregate : Conjunction.combinedModulus selected = modulus) :
    (execute target selected domain).1 = domain.filter (keep target modulus) := by
  rw [execute_output, predicate_exact_of_aggregate modulus target selected aggregate]

theorem range_covers_good (modulus target bound : Nat) (offered selected : List Nat)
    (generated : selected ∈ generate modulus offered) (x : Nat)
    (covered : x < bound) (good : Good modulus target x) :
    x ∈ (execute target selected (List.range bound)).1 := by
  rw [execute_output]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr covered,
    every_generated_sieve_preserves modulus target offered selected generated x good⟩

theorem range_exact_of_aggregate (modulus target bound : Nat) (selected : List Nat)
    (aggregate : Conjunction.combinedModulus selected = modulus) (x : Nat) :
    x ∈ (execute target selected (List.range bound)).1 ↔
      x < bound ∧ Good modulus target x := by
  rw [execute_exact_of_aggregate modulus target selected _ aggregate]
  simp [keep_spec]

theorem final_verifier_exact (modulus target : Nat) (selected domain : List Nat)
    (supported : Supported modulus selected) :
    ((execute target selected domain).1).filter (keep target modulus) =
      domain.filter (keep target modulus) := by
  rw [execute_output]
  apply ResourceCost.filter_before_verifier_exact
  intro x _ good
  exact supported_preserves modulus target selected supported x ((keep_spec _ _ _).mp good)

def weightedTests (target : Nat) (tariff : Nat → Nat) (selected : List Nat) :
    List (Order.WeightedTest Nat) := selected.map (fun d => (keep target d, tariff d))

def weightedRun (target : Nat) (tariff : Nat → Nat) (selected domain : List Nat) :
    List Nat × Nat := Order.weightedPipeline (weightedTests target tariff selected) domain

theorem weightedRun_output (target : Nat) (tariff : Nat → Nat) (selected domain : List Nat) :
    (weightedRun target tariff selected domain).1 = (execute target selected domain).1 := by
  rw [execute, Generator.execute_spec]
  induction selected generalizing domain with
  | nil => rfl
  | cons d ds ih =>
    simp [weightedRun, weightedTests, Order.weightedPipeline, Cost.pipeline_cons] at *
    exact ih _

theorem weighted_profile_faithful (target : Nat) (tariff : Nat → Nat)
    (selected domain : List Nat) :
    ResourceCost.profileWork (ResourceCost.stageProfile (weightedTests target tariff selected) domain) =
      (weightedRun target tariff selected domain).2 :=
  ResourceCost.stageProfile_work _ _

def verifiedRun (modulus target : Nat) (tariff : Nat → Nat) (verifyWeight : Nat)
    (selected domain : List Nat) : List Nat × Nat :=
  let result := weightedRun target tariff selected domain
  (result.1.filter (keep target modulus), result.2 + verifyWeight * result.1.length)

theorem verifiedRun_exact (modulus target : Nat) (tariff : Nat → Nat) (verifyWeight : Nat)
    (selected domain : List Nat) (supported : Supported modulus selected) :
    (verifiedRun modulus target tariff verifyWeight selected domain).1 =
      domain.filter (keep target modulus) := by
  simp only [verifiedRun, weightedRun_output]
  exact final_verifier_exact modulus target selected domain supported

theorem verifiedRun_cost (modulus target : Nat) (tariff : Nat → Nat) (verifyWeight : Nat)
    (selected domain : List Nat) :
    (verifiedRun modulus target tariff verifyWeight selected domain).2 =
      ResourceCost.verificationCost (weightedTests target tariff selected) domain verifyWeight := rfl

def prefixCounted (label : Nat) : List (List Nat) → List (List Nat) × Nat
  | [] => ([], 0)
  | selected :: rest =>
      let (tail, count) := prefixCounted label rest
      ((label :: selected) :: tail, count + 1)

theorem prefixCounted_spec (label : Nat) (family : List (List Nat)) :
    prefixCounted label family = (family.map (List.cons label), family.length) := by
  induction family with
  | nil => rfl
  | cons selected rest ih => simp [prefixCounted, ih]

def appendCounted {α : Type} : List α → List α → List α × Nat
  | [], right => (right, 0)
  | first :: rest, right =>
      let (tail, count) := appendCounted rest right
      (first :: tail, count + 1)

theorem appendCounted_spec {α : Type} (left right : List α) :
    appendCounted left right = (left ++ right, left.length) := by
  induction left with
  | nil => rfl
  | cons first rest ih => simp [appendCounted, ih]

structure GenerationCost where
  plans : Nat
  labelCons : Nat
  familyCons : Nat
  deriving Repr, DecidableEq

def selectionsCounted : List Nat → List (List Nat) × GenerationCost
  | [] => ([[]], ⟨1, 0, 1⟩)
  | label :: rest =>
      let (previous, cost) := selectionsCounted rest
      let (tagged, prefixes) := prefixCounted label previous
      let (family, copies) := appendCounted previous tagged
      (family, ⟨cost.plans + prefixes, cost.labelCons + prefixes,
        cost.familyCons + prefixes + copies⟩)

theorem selectionsCounted_spec (labels : List Nat) :
    (selectionsCounted labels).1 = Generator.selections labels ∧
    (selectionsCounted labels).2.plans = 2 ^ labels.length ∧
    (selectionsCounted labels).2.labelCons + 1 = 2 ^ labels.length ∧
    (selectionsCounted labels).2.familyCons + 1 = 2 * 2 ^ labels.length := by
  induction labels with
  | nil => simp [selectionsCounted, Generator.selections]
  | cons label rest ih =>
    rcases ih with ⟨out, plans, labels, family⟩
    simp only [selectionsCounted, out, prefixCounted_spec, appendCounted_spec,
      Generator.selections_length, List.length_cons, Nat.pow_succ]
    refine ⟨rfl, by omega, by omega, by omega⟩

def generateCounted (modulus : Nat) (offered : List Nat) :
    List (List Nat) × Nat × GenerationCost :=
  let admitted := Cost.countedFilter (fun d => decide (d ∣ modulus)) offered
  let generated := selectionsCounted admitted.1
  (generated.1, admitted.2, generated.2)

theorem generateCounted_spec (modulus : Nat) (offered : List Nat) :
    let result := generateCounted modulus offered
    result.1 = generate modulus offered ∧ result.2.1 = offered.length ∧
    result.2.2.plans = 2 ^ (catalog modulus offered).length ∧
    result.2.2.labelCons + 1 = 2 ^ (catalog modulus offered).length ∧
    result.2.2.familyCons + 1 = 2 * 2 ^ (catalog modulus offered).length := by
  have h := selectionsCounted_spec (catalog modulus offered)
  dsimp only [generateCounted]
  rw [Cost.countedFilter_spec]
  exact ⟨h.1, rfl, h.2⟩

def fixtureOffered : List Nat := [1, 2, 3, 5, 6, 10, 15]
def fixtureOrder : List Nat := [3, 5, 2]
def fixtureAnswer : List Nat := [7, 37, 67, 97, 127, 157]

set_option maxRecDepth 8192 in
theorem fixture_generated_catalog :
    catalog 30 fixtureOffered = fixtureOffered ∧
    (generate 30 fixtureOffered).length = 128 ∧
    [2, 3, 5] ∈ generate 30 fixtureOffered ∧
    fixtureOrder.Perm [2, 3, 5] ∧
    (generateCounted 30 fixtureOffered).2 = (7, ⟨128, 127, 255⟩) := by
  decide

theorem fixture_aggregate_exact : Conjunction.combinedModulus fixtureOrder = 30 := by decide

set_option maxRecDepth 8192 in
theorem fixture_execution_certificate :
    execute 7 fixtureOrder (List.range 180) = (fixtureAnswer, 252) ∧
    weightedRun 7 ResourceCost.bitWidth fixtureOrder (List.range 180) = (fixtureAnswer, 564) ∧
    verifiedRun 30 7 ResourceCost.bitWidth 10 fixtureOrder (List.range 180) =
      (fixtureAnswer, 624) := by
  have h2 : ResourceCost.bitWidth 2 = 2 := by simp [ResourceCost.bitWidth]
  have h3 : ResourceCost.bitWidth 3 = 2 := by simp [ResourceCost.bitWidth]
  have h5 : ResourceCost.bitWidth 5 = 3 := by simp [ResourceCost.bitWidth]
  simp only [verifiedRun, weightedRun, weightedTests, fixtureOrder,
    List.map_cons, List.map_nil, h2, h3, h5]
  decide

theorem fixture_universal_preservation (x : Nat) (good : Good 30 7 x) :
    Generator.test (keep 7) fixtureOrder x = true := by
  apply supported_preserves 30 7 fixtureOrder ?_ x good
  intro d hd
  simp only [fixtureOrder, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide

theorem fixture_bounded_answer_complete (x : Nat) :
    x ∈ (execute 7 fixtureOrder (List.range 180)).1 ↔ x < 180 ∧ Good 30 7 x :=
  range_exact_of_aggregate 30 7 180 fixtureOrder fixture_aggregate_exact x

end CertifiedSieve.ResidueFamily

#print axioms CertifiedSieve.ResidueFamily.keep_spec
#print axioms CertifiedSieve.ResidueFamily.zero_target_property
#print axioms CertifiedSieve.ResidueFamily.mem_catalog
#print axioms CertifiedSieve.ResidueFamily.zero_catalog
#print axioms CertifiedSieve.ResidueFamily.zero_mem_catalog_iff
#print axioms CertifiedSieve.ResidueFamily.generated_iff_catalog_sublist
#print axioms CertifiedSieve.ResidueFamily.generated_cardinality
#print axioms CertifiedSieve.ResidueFamily.generated_supported
#print axioms CertifiedSieve.ResidueFamily.generated_iff_supported_sublist
#print axioms CertifiedSieve.ResidueFamily.supported_permutation
#print axioms CertifiedSieve.ResidueFamily.primitive_preserves
#print axioms CertifiedSieve.ResidueFamily.supported_preserves
#print axioms CertifiedSieve.ResidueFamily.every_generated_sieve_preserves
#print axioms CertifiedSieve.ResidueFamily.supported_aggregate_divides
#print axioms CertifiedSieve.ResidueFamily.generated_test_aggregate
#print axioms CertifiedSieve.ResidueFamily.good_add_period
#print axioms CertifiedSieve.ResidueFamily.primitive_universally_sound_iff_divides
#print axioms CertifiedSieve.ResidueFamily.generation_universal_soundness_complete
#print axioms CertifiedSieve.ResidueFamily.residue_classes_equal_iff
#print axioms CertifiedSieve.ResidueFamily.universal_exactness_iff_aggregate
#print axioms CertifiedSieve.ResidueFamily.predicate_exact_of_aggregate
#print axioms CertifiedSieve.ResidueFamily.execute_output
#print axioms CertifiedSieve.ResidueFamily.execute_call_bound
#print axioms CertifiedSieve.ResidueFamily.execute_exact_of_aggregate
#print axioms CertifiedSieve.ResidueFamily.range_covers_good
#print axioms CertifiedSieve.ResidueFamily.range_exact_of_aggregate
#print axioms CertifiedSieve.ResidueFamily.final_verifier_exact
#print axioms CertifiedSieve.ResidueFamily.weightedRun_output
#print axioms CertifiedSieve.ResidueFamily.weighted_profile_faithful
#print axioms CertifiedSieve.ResidueFamily.verifiedRun_exact
#print axioms CertifiedSieve.ResidueFamily.verifiedRun_cost
#print axioms CertifiedSieve.ResidueFamily.prefixCounted_spec
#print axioms CertifiedSieve.ResidueFamily.appendCounted_spec
#print axioms CertifiedSieve.ResidueFamily.selectionsCounted_spec
#print axioms CertifiedSieve.ResidueFamily.generateCounted_spec
#print axioms CertifiedSieve.ResidueFamily.fixture_generated_catalog
#print axioms CertifiedSieve.ResidueFamily.fixture_aggregate_exact
#print axioms CertifiedSieve.ResidueFamily.fixture_execution_certificate
#print axioms CertifiedSieve.ResidueFamily.fixture_universal_preservation
#print axioms CertifiedSieve.ResidueFamily.fixture_bounded_answer_complete
