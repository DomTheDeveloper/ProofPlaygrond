import GraphConsolidation.ModelUpperBound
/-!
# Executable sparse construction and structural operation bounds

Byline: Dom the Developer

The supplied words are indexed arrays of Boolean values. A recursive scan
compares their bits once per coordinate and records an Inspect event. Recursive
star and pairing builders emit one Emit event for each output scope. These
events are produced by the actual branches of the algorithm; there is no
independently declared cost field.

The proved operation model counts bit-pair inspections and emitted constant-
arity clauses. A final pass fills the two- or four-bit truth table of every
clause. Such operations have bounded cost in a RAM model with word-sized
indices and direct access to the supplied bit arrays. This is a linear
construction bound from supplied words, not an N-only factoring bound or a
claim about bit-level Turing-machine constants.
-/

namespace BuildWork

open ExhaustiveModel GeneralOptimality ModelLowerBound ModelUpperBound

inductive Event (n : Nat) where
  | inspect (i : Fin n)
  | emit (scope : Scope n)
deriving DecidableEq

def isInspection {n : Nat} : Event n → Bool
  | .inspect _ => true
  | .emit _ => false

def isEmission {n : Nat} : Event n → Bool
  | .inspect _ => false
  | .emit _ => true

structure ScanResult (n : Nat) where
  different : List (Fin n)
  shared : List (Fin n)
  events : List (Event n)

/-- One actual bit comparison and one recorded inspection per recursive cell. -/
def scan {n : Nat} (u v : Word n) : List (Fin n) → ScanResult n
  | [] => ⟨[], [], []⟩
  | i :: rest =>
    let tail := scan u v rest
    if u i = v i then
      ⟨tail.different, i :: tail.shared, .inspect i :: tail.events⟩
    else
      ⟨i :: tail.different, tail.shared, .inspect i :: tail.events⟩

theorem scan_spec {n : Nat} (u v : Word n) (indices : List (Fin n)) :
    (scan u v indices).different = indices.filter (fun i => decide (u i ≠ v i)) ∧
    (scan u v indices).shared = indices.filter (fun i => decide (u i = v i)) ∧
    (scan u v indices).events = indices.map Event.inspect := by
  induction indices with
  | nil => simp [scan]
  | cons i rest ih =>
    by_cases hi : u i = v i <;> simp [scan, hi, ih.1, ih.2.1, ih.2.2]

structure BuildResult (n : Nat) where
  scopes : List (Scope n)
  events : List (Event n)

def emitStar {n : Nat} (pivot : Fin n) : List (Fin n) → BuildResult n
  | [] => ⟨[], []⟩
  | i :: rest =>
    let tail := emitStar pivot rest
    let scope := pairScope pivot i
    ⟨scope :: tail.scopes, .emit scope :: tail.events⟩

theorem emit_star_spec {n : Nat} (pivot : Fin n) (indices : List (Fin n)) :
    (emitStar pivot indices).scopes = indices.map (pairScope pivot) ∧
    (emitStar pivot indices).events = (indices.map (pairScope pivot)).map Event.emit := by
  induction indices with
  | nil => simp [emitStar]
  | cons i rest ih => simp [emitStar, ih.1, ih.2]

def emitPairs {n : Nat} : List (Fin n) → BuildResult n
  | [] => ⟨[], []⟩
  | [i] => ⟨[.unary i], [.emit (.unary i)]⟩
  | i :: j :: rest =>
    let tail := emitPairs rest
    let scope := pairScope i j
    ⟨scope :: tail.scopes, .emit scope :: tail.events⟩

theorem emit_pairs_spec {n : Nat} (indices : List (Fin n)) :
    (emitPairs indices).scopes = pairedScopes indices ∧
    (emitPairs indices).events = (pairedScopes indices).map Event.emit := by
  cases indices with
  | nil => simp [emitPairs, pairedScopes]
  | cons i tail =>
    cases tail with
    | nil => simp [emitPairs, pairedScopes]
    | cons j rest =>
      have ih := emit_pairs_spec rest
      simp [emitPairs, pairedScopes, ih.1, ih.2]
termination_by indices.length

/-- Complete sparse plan builder, with inspections and emissions instrumented. -/
def build {n : Nat} (u v : Word n) : BuildResult n :=
  let scanned := scan u v (List.finRange n)
  let pins := emitPairs scanned.shared
  match scanned.different with
  | [] => ⟨pins.scopes, scanned.events ++ pins.events⟩
  | pivot :: rest =>
    let star := emitStar pivot rest
    ⟨star.scopes ++ pins.scopes, scanned.events ++ star.events ++ pins.events⟩

def planScopes {n : Nat} (u v : Word n) : List (Scope n) :=
  match differing u v with
  | [] => pairedScopes (common u v)
  | pivot :: rest => rest.map (pairScope pivot) ++ pairedScopes (common u v)

theorem build_spec {n : Nat} (u v : Word n) :
    (build u v).scopes = planScopes u v ∧
    (build u v).events = (List.finRange n).map Event.inspect ++
      (planScopes u v).map Event.emit := by
  have hs := scan_spec u v (List.finRange n)
  change (scan u v (List.finRange n)).different = differing u v ∧
    (scan u v (List.finRange n)).shared = common u v ∧
    (scan u v (List.finRange n)).events = (List.finRange n).map Event.inspect at hs
  cases hd : differing u v with
  | nil =>
    simp [build, hs.1, hs.2.1, hs.2.2, hd, planScopes,
      (emit_pairs_spec (common u v)).1, (emit_pairs_spec (common u v)).2]
  | cons pivot rest =>
    simp [build, hs.1, hs.2.1, hs.2.2, hd, planScopes,
      (emit_pairs_spec (common u v)).1, (emit_pairs_spec (common u v)).2,
      (emit_star_spec pivot rest).1, (emit_star_spec pivot rest).2, List.map_append,
      List.append_assoc]

theorem plan_scope_count {n : Nat} (u v : Word n) :
    (planScopes u v).length = optimalCost (differing u v).length (common u v).length := by
  cases hd : differing u v <;> simp [planScopes, hd, optimalCost, pairedScopes_length]

theorem plan_exact {n : Nat} (u v : Word n) :
    ExactSolutions (listSystem u v (planScopes u v)) u v := by
  cases hd : differing u v with
  | nil =>
    have he : u = v := by
      funext i
      by_cases hi : u i = v i
      · exact hi
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hi⟩
        simp [hd] at hm
    subst v
    simpa [planScopes] using singleton_pairing_exact u
  | cons pivot rest =>
    simpa [planScopes, hd] using star_pairing_exact u v pivot rest hd

def builtSystem {n : Nat} (u v : Word n) : System n :=
  listSystem u v (build u v).scopes

/-- The executable builder, rather than an unspecified existential witness,
produces an exact system attaining the universal minimum. -/
theorem built_system_exact_and_optimal {n : Nat} (u v : Word n) :
    ExactSolutions (builtSystem u v) u v ∧
    activeCount (builtSystem u v) =
      optimalCost (differing u v).length (common u v).length ∧
    ∀ T : System n, ExactSolutions T u v →
      activeCount (builtSystem u v) ≤ activeCount T := by
  have he : builtSystem u v = listSystem u v (planScopes u v) := by
    simp only [builtSystem, (build_spec u v).1]
  have hexact : ExactSolutions (builtSystem u v) u v := by rw [he]; exact plan_exact u v
  have hupper := listSystem_cost_le u v (planScopes u v)
  have hlower := universal_table_lower_bound (builtSystem u v) u v hexact
  have hcost : activeCount (builtSystem u v) =
      optimalCost (differing u v).length (common u v).length := by
    apply Nat.le_antisymm
    · rw [he]
      simpa [plan_scope_count] using hupper
    · exact hlower
  refine ⟨hexact, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

theorem emitted_scope_count {n : Nat} (u v : Word n) :
    (build u v).scopes.length =
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).1, plan_scope_count]

theorem inspection_count {n : Nat} (u v : Word n) :
    (build u v).events.countP isInspection = n := by
  rw [(build_spec u v).2]
  simp [List.countP_map, Function.comp_def, isInspection]

theorem emission_count {n : Nat} (u v : Word n) :
    (build u v).events.countP isEmission =
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).2]
  simp [List.countP_map, Function.comp_def, isEmission, plan_scope_count]

theorem event_count {n : Nat} (u v : Word n) :
    (build u v).events.length = n +
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).2]
  simp [plan_scope_count]

theorem optimal_count_le_width {n : Nat} (u v : Word n) :
    optimalCost (differing u v).length (common u v).length ≤ n := by
  have hpartition := differing_common_partition u v
  unfold optimalCost
  omega

/-- At most 2n structural work events: n inspections and at most n emissions. -/
theorem structural_work_le_twice_width {n : Nat} (u v : Word n) :
    (build u v).events.length ≤ 2 * n := by
  rw [event_count]
  have h := optimal_count_le_width u v
  omega

/-- The actual two- or four-bit truth table stored with an output scope. -/
def tableRows {n : Nat} (u v : Word n) : Scope n → List Bool
  | .unary i => [projection u v (.unary i false), projection u v (.unary i true)]
  | .binary p => [projection u v (.binary p false false), projection u v (.binary p false true),
      projection u v (.binary p true false), projection u v (.binary p true true)]

def materialize {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    List (Scope n × List Bool) := scopes.map (fun s => (s, tableRows u v s))

theorem table_rows_length_le_four {n : Nat} (u v : Word n) (s : Scope n) :
    (tableRows u v s).length ≤ 4 := by cases s <;> simp [tableRows]

theorem materialization_count {n : Nat} (u v : Word n) :
    (materialize u v (build u v).scopes).length =
      optimalCost (differing u v).length (common u v).length := by
  simp [materialize, emitted_scope_count]

/-- Including one constant-size truth-table materialization per emitted scope,
the structural accounting is at most 3n bounded-work units. -/
theorem materialized_work_le_thrice_width {n : Nat} (u v : Word n) :
    (build u v).events.length + (materialize u v (build u v).scopes).length ≤ 3 * n := by
  rw [event_count, materialization_count]
  have h := optimal_count_le_width u v
  omega

theorem table_bit_count {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    (scopes.flatMap (tableRows u v)).length ≤ 4 * scopes.length := by
  induction scopes with
  | nil => simp
  | cons s rest ih =>
    have hs := table_rows_length_le_four u v s
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem stored_table_bits_le_four_width {n : Nat} (u v : Word n) :
    ((build u v).scopes.flatMap (tableRows u v)).length ≤ 4 * n := by
  have h := table_bit_count u v (build u v).scopes
  rw [emitted_scope_count] at h
  have hc := optimal_count_le_width u v
  omega

#print axioms build_spec
#print axioms built_system_exact_and_optimal
#print axioms inspection_count
#print axioms materialized_work_le_thrice_width

end BuildWork
