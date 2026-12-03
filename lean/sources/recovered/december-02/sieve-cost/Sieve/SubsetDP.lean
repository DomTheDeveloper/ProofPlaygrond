import Sieve.Schedule

/-!
# Certifying subset dynamic programming

`buildTable` is an executable bottom-up subset planner. It visits sublists of a
positional label list, using stored child entries instead of permutations.
`checkPlan` independently checks every Bellman lower-bound edge, the terminal
value, a feasible order, and equality with its realized path cost. Soundness
can be checked independently of table generation. A topological-enumeration
invariant also proves the actual builder's correctness and universal checker
acceptance. The weighted specialization accepts exactly unique position lists.

The weighted specialization requires unique position labels. Repeated predicate
contents and zero weights are allowed. Row and transition counts do not include
linear list lookup, survivor computation, allocation, arithmetic, or checking.
This is a certifying reference implementation, not a polynomial-time scheduler.
-/
namespace CertifiedSieve.SubsetDP

def subsets {ι : Type} : List ι → List (List ι)
  | [] => [[]]
  | i :: rest => subsets rest ++ (subsets rest).map (List.cons i)

theorem mem_subsets_iff {ι : Type} (whole state : List ι) :
    state ∈ subsets whole ↔ state.Sublist whole := by
  induction whole generalizing state with
  | nil => simp [subsets]
  | cons i rest ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨s, hs, rfl⟩)
      · exact Or.inl ((ih state).mp h)
      · exact Or.inr ⟨s, rfl, (ih s).mp hs⟩
    · rintro (h | ⟨s, rfl, hs⟩)
      · exact Or.inl ((ih state).mpr h)
      · exact Or.inr ⟨s, (ih s).mpr hs, rfl⟩

theorem subsets_length {ι : Type} (whole : List ι) :
    (subsets whole).length = 2 ^ whole.length := by
  induction whole with
  | nil => simp [subsets]
  | cons i rest ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

def transitionCount {ι : Type} (whole : List ι) : Nat :=
  ((subsets whole).map List.length).sum

theorem sum_map_succ {ι : Type} (states : List (List ι)) :
    (states.map (fun state => state.length + 1)).sum =
      (states.map List.length).sum + states.length := by
  induction states with
  | nil => rfl
  | cons s ss ih => simp [ih]; omega

theorem sum_append_nat (left right : List Nat) :
    (left ++ right).sum = left.sum + right.sum := by
  induction left with
  | nil => simp
  | cons n ns ih => simp [ih, Nat.add_assoc]

theorem transitionCount_cons {ι : Type} (i : ι) (rest : List ι) :
    transitionCount (i :: rest) = 2 * transitionCount rest + 2 ^ rest.length := by
  simp only [transitionCount, subsets, List.map_append, sum_append_nat,
    List.map_map, Function.comp_def, List.length_cons]
  rw [sum_map_succ, subsets_length]
  omega

theorem transitionCount_double {ι : Type} (whole : List ι) :
    2 * transitionCount whole = whole.length * 2 ^ whole.length := by
  induction whole with
  | nil => simp [transitionCount, subsets]
  | cons i rest ih =>
    rw [transitionCount_cons]
    simp only [List.length_cons, Nat.pow_succ, Nat.add_mul]
    calc
      2 * (2 * transitionCount rest + 2 ^ rest.length) =
          (2 * transitionCount rest) * 2 + 2 ^ rest.length * 2 := by omega
      _ = (rest.length * 2 ^ rest.length) * 2 + 2 ^ rest.length * 2 := by rw [ih]
      _ = rest.length * (2 ^ rest.length * 2) + 1 * (2 ^ rest.length * 2) := by
        simp [Nat.mul_assoc]

structure Entry where
  state : List Nat
  order : List Nat
  cost : Nat
  deriving Repr, BEq

abbrev Table := List Entry

def lookup (table : Table) (state : List Nat) : Entry :=
  match table.find? (fun entry => entry.state == state) with
  | none => ⟨state, [], 0⟩
  | some entry => entry

def value (table : Table) (state : List Nat) : Nat := (lookup table state).cost

abbrev EdgeCost := List Nat → Nat → Nat

def pathCost (edge : EdgeCost) : List Nat → List Nat → Nat
  | _, [] => 0
  | state, i :: order => edge state i + pathCost edge (state.erase i) order

def BellmanLower (whole : List Nat) (edge : EdgeCost) (table : Table) : Prop :=
  value table [] = 0 ∧
  ∀ state, state.Sublist whole → ∀ i, i ∈ state →
    value table state ≤ edge state i + value table (state.erase i)

def checkLower (whole : List Nat) (edge : EdgeCost) (table : Table) : Bool :=
  decide (value table [] = 0) &&
  (subsets whole).all (fun state => state.all (fun i =>
    decide (value table state ≤ edge state i + value table (state.erase i))))

theorem checkLower_iff (whole : List Nat) (edge : EdgeCost) (table : Table) :
    checkLower whole edge table = true ↔ BellmanLower whole edge table := by
  simp [checkLower, BellmanLower, List.all_eq_true, mem_subsets_iff]

theorem bellman_lower_bounds_paths (whole : List Nat) (edge : EdgeCost) (table : Table)
    (lower : BellmanLower whole edge table) (state order : List Nat)
    (included : state.Sublist whole) (permuted : order.Perm state) :
    value table state ≤ pathCost edge state order := by
  induction order generalizing state with
  | nil =>
    have empty : state = [] := (List.Perm.nil_eq permuted).symm
    subst state
    simp [lower.1, pathCost]
  | cons i order ih =>
    have hp := List.cons_perm_iff_perm_erase.mp permuted
    have child : (state.erase i).Sublist whole := List.erase_sublist.trans included
    have tail := ih (state.erase i) child hp.2
    have step := lower.2 state included i hp.1
    simp only [pathCost]
    omega

def checkPlan (whole : List Nat) (edge : EdgeCost) (table : Table)
    (order : List Nat) : Bool :=
  checkLower whole edge table && decide (order.Perm whole) &&
    decide (pathCost edge whole order = value table whole)

theorem checkPlan_iff (whole : List Nat) (edge : EdgeCost) (table : Table)
    (order : List Nat) :
    checkPlan whole edge table order = true ↔
      BellmanLower whole edge table ∧ order.Perm whole ∧
        pathCost edge whole order = value table whole := by
  simp [checkPlan, checkLower_iff, and_assoc]

theorem checked_plan_globally_optimal (whole : List Nat) (edge : EdgeCost) (table : Table)
    (order : List Nat) (checked : checkPlan whole edge table order = true)
    (other : List Nat) (permuted : other.Perm whole) :
    pathCost edge whole order ≤ pathCost edge whole other := by
  have cert := (checkPlan_iff whole edge table order).mp checked
  rw [cert.2.2]
  exact bellman_lower_bounds_paths whole edge table cert.1 whole other
    (List.Sublist.refl _) permuted

def candidate (edge : EdgeCost) (table : Table) (state : List Nat) (i : Nat) : Entry :=
  let child := lookup table (state.erase i)
  ⟨state, i :: child.order, edge state i + child.cost⟩

def minEntry (best : Entry) : List Entry → Entry
  | [] => best
  | next :: rest => minEntry (if next.cost < best.cost then next else best) rest

def buildEntry (edge : EdgeCost) (table : Table) (state : List Nat) : Entry :=
  match state with
  | [] => ⟨[], [], 0⟩
  | i :: rest => minEntry (candidate edge table state i)
      (rest.map (candidate edge table state))

def fillTable (edge : EdgeCost) : List (List Nat) → Table → Table
  | [], table => table
  | state :: states, table => fillTable edge states (buildEntry edge table state :: table)

def buildTable (whole : List Nat) (edge : EdgeCost) : Table :=
  fillTable edge (subsets whole) []

/-- Each step evaluates one candidate transition and increments its counter. -/
def scanCandidatesCounted (edge : EdgeCost) (table : Table) (state : List Nat)
    (best : Entry) : List Nat → Entry × Nat
  | [] => (best, 0)
  | i :: rest =>
      let next := candidate edge table state i
      let tail := scanCandidatesCounted edge table state
        (if next.cost < best.cost then next else best) rest
      (tail.1, tail.2 + 1)

theorem scanCandidatesCounted_spec (edge : EdgeCost) (table : Table)
    (state : List Nat) (best : Entry) (labels : List Nat) :
    scanCandidatesCounted edge table state best labels =
      (minEntry best (labels.map (candidate edge table state)), labels.length) := by
  induction labels generalizing best with
  | nil => rfl
  | cons i rest ih => simp [scanCandidatesCounted, ih, minEntry]

def buildEntryCounted (edge : EdgeCost) (table : Table) (state : List Nat) : Entry × Nat :=
  match state with
  | [] => (⟨[], [], 0⟩, 0)
  | i :: rest =>
      let tail := scanCandidatesCounted edge table state (candidate edge table state i) rest
      (tail.1, tail.2 + 1)

theorem buildEntryCounted_spec (edge : EdgeCost) (table : Table) (state : List Nat) :
    buildEntryCounted edge table state = (buildEntry edge table state, state.length) := by
  cases state with
  | nil => rfl
  | cons i rest => simp [buildEntryCounted, scanCandidatesCounted_spec, buildEntry]

def fillTableCounted (edge : EdgeCost) : List (List Nat) → Table → Table × Nat
  | [], table => (table, 0)
  | state :: states, table =>
      let entry := buildEntryCounted edge table state
      let tail := fillTableCounted edge states (entry.1 :: table)
      (tail.1, entry.2 + tail.2)

theorem fillTableCounted_spec (edge : EdgeCost) (states : List (List Nat)) (table : Table) :
    fillTableCounted edge states table =
      (fillTable edge states table, (states.map List.length).sum) := by
  induction states generalizing table with
  | nil => rfl
  | cons s ss ih => simp [fillTableCounted, buildEntryCounted_spec, ih, fillTable]

theorem fillTable_length (edge : EdgeCost) (states : List (List Nat)) (table : Table) :
    (fillTable edge states table).length = table.length + states.length := by
  induction states generalizing table with
  | nil => simp [fillTable]
  | cons s ss ih => simp [fillTable, ih]; omega

theorem buildTable_length (whole : List Nat) (edge : EdgeCost) :
    (buildTable whole edge).length = 2 ^ whole.length := by
  simp [buildTable, fillTable_length, subsets_length]

structure Plan where
  order : List Nat
  cost : Nat
  table : Table
  accepted : Bool
  rows : Nat
  transitions : Nat
  deriving Repr

/-- Only an accepted result activates the theorem; rejection is explicit. -/
def plan (whole : List Nat) (edge : EdgeCost) : Plan :=
  let counted := fillTableCounted edge (subsets whole) []
  let table := counted.1
  let best := lookup table whole
  ⟨best.order, best.cost, table, checkPlan whole edge table best.order,
    table.length, counted.2⟩

theorem plan_rows (whole : List Nat) (edge : EdgeCost) :
    (plan whole edge).rows = 2 ^ whole.length := by
  simp [plan, fillTableCounted_spec, fillTable_length, subsets_length]

theorem plan_transitions (whole : List Nat) (edge : EdgeCost) :
    2 * (plan whole edge).transitions = whole.length * 2 ^ whole.length :=
  by simpa only [plan, fillTableCounted_spec] using transitionCount_double whole

theorem plan_sound (whole : List Nat) (edge : EdgeCost)
    (accepted : (plan whole edge).accepted = true) :
    (plan whole edge).order.Perm whole ∧
    (plan whole edge).cost = pathCost edge whole (plan whole edge).order ∧
    ∀ other, other.Perm whole →
      (plan whole edge).cost ≤ pathCost edge whole other := by
  have cert := (checkPlan_iff whole edge (plan whole edge).table
    (plan whole edge).order).mp accepted
  refine ⟨cert.2.1, cert.2.2.symm, ?_⟩
  intro other hp
  exact bellman_lower_bounds_paths whole edge (plan whole edge).table cert.1
    whole other (List.Sublist.refl _) hp

def active (whole state : List Nat) (eval : Nat → α → Bool) (x : α) : Bool :=
  whole.all (fun i => state.contains i || eval i x)

def population (whole state : List Nat) (eval : Nat → α → Bool) (xs : List α) : List α :=
  xs.filter (active whole state eval)

theorem active_iff (whole state : List Nat) (eval : Nat → α → Bool) (x : α) :
    active whole state eval x = true ↔
      ∀ i, i ∈ whole → i ∈ state ∨ eval i x = true := by
  simp [active, List.all_eq_true]

theorem population_initial (whole : List Nat) (eval : Nat → α → Bool) (xs : List α) :
    population whole whole eval xs = xs := by
  apply List.filter_eq_self.mpr
  intro x _
  exact (active_iff whole whole eval x).mpr (fun i hi => Or.inl hi)

theorem active_erase (whole state : List Nat) (eval : Nat → α → Bool)
    (x : α) (i : Nat) (nodup : state.Nodup) (included : state.Sublist whole)
    (present : i ∈ state) :
    active whole (state.erase i) eval x = (active whole state eval x && eval i x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, active_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases h j hj with he | hv
      · exact Or.inl (List.mem_of_mem_erase he)
      · exact Or.inr hv
    · rcases h i (included.subset present) with he | hv
      · exact False.elim (nodup.not_mem_erase he)
      · exact hv
  · rintro ⟨h, hi⟩ j hj
    by_cases same : j = i
    · exact Or.inr (same ▸ hi)
    · rcases h j hj with hm | hv
      · exact Or.inl (nodup.mem_erase_iff.mpr ⟨same, hm⟩)
      · exact Or.inr hv

theorem population_erase (whole state : List Nat) (eval : Nat → α → Bool)
    (xs : List α) (i : Nat) (nodup : state.Nodup) (included : state.Sublist whole)
    (present : i ∈ state) :
    population whole (state.erase i) eval xs =
      (population whole state eval xs).filter (eval i) := by
  simp only [population, List.filter_filter]
  congr 1
  funext x
  simpa only [Bool.and_comm] using active_erase whole state eval x i nodup included present

def weightedEdge (whole : List Nat) (eval : Nat → α → Bool)
    (weight : Nat → Nat) (xs : List α) : EdgeCost :=
  fun state i => weight i * (population whole state eval xs).length

theorem pathCost_eq_weighted (whole state order : List Nat)
    (eval : Nat → α → Bool) (weight : Nat → Nat) (xs : List α)
    (nodup : state.Nodup) (included : state.Sublist whole)
    (permuted : order.Perm state) :
    pathCost (weightedEdge whole eval weight xs) state order =
      (Schedule.runLabels eval weight order (population whole state eval xs)).2 := by
  induction order generalizing state with
  | nil => rfl
  | cons i order ih =>
    have hp := List.cons_perm_iff_perm_erase.mp permuted
    have child : (state.erase i).Sublist whole := List.erase_sublist.trans included
    have ht := ih (state.erase i) (nodup.erase i) child hp.2
    simp only [pathCost, weightedEdge, Schedule.runLabels, Schedule.weightedTests,
      List.map_cons, Order.weightedPipeline]
    rw [ht, population_erase whole state eval xs i nodup included hp.1]
    rfl

def weightedPlan (whole : List Nat) (eval : Nat → α → Bool)
    (weight : Nat → Nat) (xs : List α) : Plan :=
  let p := plan whole (weightedEdge whole eval weight xs)
  { p with accepted := decide whole.Nodup && p.accepted }

theorem weightedPlan_certificate (whole : List Nat) (eval : Nat → α → Bool)
    (weight : Nat → Nat) (xs : List α)
    (accepted : (weightedPlan whole eval weight xs).accepted = true) :
    let p := weightedPlan whole eval weight xs
    p.order.Perm whole ∧
    p.cost = (Schedule.runLabels eval weight p.order xs).2 ∧
    (∀ other, other.Perm whole →
      p.cost ≤ (Schedule.runLabels eval weight other xs).2) ∧
    (Schedule.runLabels eval weight p.order xs).1 =
      (Schedule.runLabels eval weight whole xs).1 := by
  have h : whole.Nodup ∧ (plan whole (weightedEdge whole eval weight xs)).accepted = true := by
    simpa only [weightedPlan, Bool.and_eq_true, decide_eq_true_eq] using accepted
  have cert := plan_sound whole (weightedEdge whole eval weight xs) h.2
  have realize (order : List Nat) (hp : order.Perm whole) :
      pathCost (weightedEdge whole eval weight xs) whole order =
        (Schedule.runLabels eval weight order xs).2 := by
    simpa only [population_initial] using pathCost_eq_weighted whole whole order
      eval weight xs h.1 (List.Sublist.refl _) hp
  refine ⟨cert.1, cert.2.1.trans (realize _ cert.1), ?_, ?_⟩
  · intro other hp
    rw [← realize other hp]
    exact cert.2.2 other hp
  · rw [Schedule.runLabels_result, Schedule.runLabels_result]
    exact permutation_invariant (cert.1.map eval) xs

def exampleEval (i x : Nat) : Bool :=
  if i = 0 then Order.commonA x else if i = 1 then Order.commonB x else Order.commonC x

theorem checked_subset_example :
    let p := weightedPlan [0, 1, 2] exampleEval (fun _ => 1) (List.range 11)
    p.accepted = true ∧ p.order = [1, 2, 0] ∧ p.cost = 18 ∧
      p.rows = 8 ∧ p.transitions = 12 := by
  decide

theorem empty_subset_example :
    let p := weightedPlan ([] : List Nat) (fun _ _ : Nat => false)
      (fun _ => 0) [0, 0, 1]
    p.accepted = true ∧ p.order = [] ∧ p.cost = 0 ∧
      p.rows = 1 ∧ p.transitions = 0 := by
  decide

/-- Repeated predicate contents require distinct positions, not duplicated IDs. -/
theorem duplicate_positions_rejected :
    (weightedPlan [0, 0] (fun _ _ : Nat => true) (fun _ => 1) [0]).accepted = false := by
  decide

theorem forged_root_cost_rejected :
    checkPlan [0] (fun _ _ => 1) [⟨[0], [0], 0⟩, ⟨[], [], 0⟩] [0] = false := by
  decide

theorem forged_terminal_cost_rejected :
    checkPlan [0] (fun _ _ => 1) [⟨[0], [0], 2⟩, ⟨[], [], 1⟩] [0] = false := by
  decide

theorem invalid_order_rejected :
    checkPlan [0, 1] (fun _ _ => 0) [] [0, 0] = false := by
  decide


/-- States are visited after every one-position-deletion child is known. -/
inductive Topological : (List Nat → Prop) → List (List Nat) → Prop where
  | nil {known : List Nat → Prop} : Topological known []
  | cons {known : List Nat → Prop} {s : List Nat} {rest : List (List Nat)}
      (ready : ∀ i, i ∈ s → known (s.erase i))
      (tail : Topological (fun t => t = s ∨ known t) rest) :
      Topological known (s :: rest)

theorem topological_mono {known more : List Nat → Prop} {states : List (List Nat)}
    (h : Topological known states) (widen : ∀ s, known s → more s) :
    Topological more states := by
  induction h generalizing more with
  | nil => exact .nil
  | @cons known s rest ready tail ih =>
    apply Topological.cons
    · intro i hi
      exact widen _ (ready i hi)
    · apply ih
      intro t ht
      exact ht.elim Or.inl (fun hm => Or.inr (widen _ hm))

theorem topological_append {known : List Nat → Prop} {left right : List (List Nat)}
    (hl : Topological known left)
    (hr : Topological (fun s => s ∈ left ∨ known s) right) :
    Topological known (left ++ right) := by
  induction hl with
  | nil =>
    apply topological_mono hr
    intro s hs
    simpa using hs
  | @cons known s rest ready tail ih =>
    apply Topological.cons ready
    apply ih
    apply topological_mono hr
    intro t ht
    rcases ht with hm | hk
    · rcases List.mem_cons.mp hm with he | hm
      · exact Or.inr (Or.inl he)
      · exact Or.inl hm
    · exact Or.inr (Or.inr hk)

theorem topological_map_cons (a : Nat) (all : List (List Nat))
    {known more : List Nat → Prop} {states : List (List Nat)}
    (h : Topological known states)
    (allPresent : ∀ s, s ∈ states → s ∈ all)
    (allKnown : ∀ s, s ∈ all → more s)
    (mapKnown : ∀ s, known s → more (a :: s)) :
    Topological more (states.map (List.cons a)) := by
  induction h generalizing more with
  | nil => exact .nil
  | @cons known s rest ready tail ih =>
    apply Topological.cons
    · intro i hi
      by_cases same : i = a
      · subst i
        simp only [List.erase_cons_head]
        exact allKnown s (allPresent s (by simp))
      · have him : i ∈ s := by simpa [List.mem_cons, same] using hi
        have hne : ¬ (a == i) = true := by simp [Ne.symm same]
        simp only [List.erase_cons_tail hne]
        exact mapKnown _ (ready i him)
    · apply ih
      · intro t ht
        exact allPresent t (by simp [ht])
      · intro t ht
        exact Or.inr (allKnown t ht)
      · intro t ht
        rcases ht with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr (mapKnown t hk)

theorem subsets_topological (whole : List Nat) :
    Topological (fun _ => False) (subsets whole) := by
  induction whole with
  | nil =>
    apply Topological.cons
    · simp
    · exact .nil
  | cons a rest ih =>
    apply topological_append ih
    apply topological_map_cons a (subsets rest) ih
    · exact fun _ h => h
    · exact fun _ h => Or.inl h
    · exact fun _ h => False.elim h

def RowCertificate (edge : EdgeCost) (state : List Nat) (entry : Entry) : Prop :=
  entry.state = state ∧ entry.order.Perm state ∧
  entry.cost = pathCost edge state entry.order ∧
  ∀ other, other.Perm state → entry.cost ≤ pathCost edge state other

theorem minEntry_spec (best : Entry) (entries : List Entry) :
    minEntry best entries ∈ best :: entries ∧
      ∀ entry, entry ∈ best :: entries → (minEntry best entries).cost ≤ entry.cost := by
  induction entries generalizing best with
  | nil => simp [minEntry]
  | cons next rest ih =>
    by_cases better : next.cost < best.cost
    · have h := ih next
      simp only [minEntry, better, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · exact List.mem_cons_of_mem _ h.1
      · intro entry he
        rcases List.mem_cons.mp he with rfl | ht
        · exact Nat.le_trans (h.2 next (by simp)) (Nat.le_of_lt better)
        · exact h.2 entry ht
    · have h := ih best
      simp only [minEntry, better, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp h.1 with he | hr
        · simp [he]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
      · intro entry he
        rcases List.mem_cons.mp he with rfl | ht
        · exact h.2 _ (by simp)
        · rcases List.mem_cons.mp ht with rfl | hr
          · exact Nat.le_trans (h.2 best (by simp)) (Nat.le_of_not_gt better)
          · exact h.2 entry (List.mem_cons_of_mem _ hr)

theorem candidate_feasible (edge : EdgeCost) (table : Table) (state : List Nat)
    (i : Nat) (present : i ∈ state)
    (child : RowCertificate edge (state.erase i) (lookup table (state.erase i))) :
    (candidate edge table state i).state = state ∧
    (candidate edge table state i).order.Perm state ∧
    (candidate edge table state i).cost =
      pathCost edge state (candidate edge table state i).order := by
  refine ⟨rfl, ?_, ?_⟩
  · exact List.cons_perm_iff_perm_erase.mpr ⟨present, child.2.1⟩
  · simp only [candidate, pathCost]
    rw [child.2.2.1]

theorem buildEntry_certificate (edge : EdgeCost) (table : Table) (state : List Nat)
    (children : ∀ i, i ∈ state →
      RowCertificate edge (state.erase i) (lookup table (state.erase i))) :
    RowCertificate edge state (buildEntry edge table state) := by
  cases state with
  | nil =>
    refine ⟨rfl, .refl _, rfl, ?_⟩
    intro other hp
    simp [buildEntry]
  | cons i rest =>
    have h := minEntry_spec (candidate edge table (i :: rest) i)
      (rest.map (candidate edge table (i :: rest)))
    have hh : buildEntry edge table (i :: rest) ∈
        (i :: rest).map (candidate edge table (i :: rest)) := h.1
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hh
    have feasible := candidate_feasible edge table (i :: rest) j hj (children j hj)
    rw [heq] at feasible
    refine ⟨feasible.1, feasible.2.1, feasible.2.2, ?_⟩
    intro other hp
    cases other with
    | nil => have bad := hp.length_eq; simp at bad
    | cons j others =>
      have parts := List.cons_perm_iff_perm_erase.mp hp
      have hc := children j parts.1
      have hmin := h.2 (candidate edge table (i :: rest) j)
        (List.mem_map.mpr ⟨j, parts.1, rfl⟩)
      have htail := hc.2.2.2 others parts.2
      change (buildEntry edge table (i :: rest)).cost ≤
        edge (i :: rest) j + pathCost edge ((i :: rest).erase j) others
      change (buildEntry edge table (i :: rest)).cost ≤
        edge (i :: rest) j + (lookup table ((i :: rest).erase j)).cost at hmin
      omega

theorem lookup_cons_eq (entry : Entry) (table : Table) (state : List Nat) :
    lookup (entry :: table) state = if entry.state = state then entry else lookup table state := by
  by_cases h : entry.state = state <;> simp [lookup, List.find?_cons, h]

theorem lookup_extend_certificate (edge : EdgeCost) (table : Table)
    (known : List Nat → Prop) (state : List Nat) (entry : Entry)
    (previous : ∀ s, known s → RowCertificate edge s (lookup table s))
    (fresh : RowCertificate edge state entry) :
    ∀ s, s = state ∨ known s → RowCertificate edge s (lookup (entry :: table) s) := by
  intro s hs
  rw [lookup_cons_eq]
  by_cases heq : entry.state = s
  · simp only [heq, ↓reduceIte]
    have eq : state = s := fresh.1.symm.trans heq
    exact eq ▸ fresh
  · simp only [heq, ↓reduceIte]
    rcases hs with rfl | hk
    · exact False.elim (heq fresh.1)
    · exact previous s hk

theorem fillTable_certificate (edge : EdgeCost) (known : List Nat → Prop)
    (states : List (List Nat)) (table : Table)
    (topological : Topological known states)
    (initial : ∀ s, known s → RowCertificate edge s (lookup table s)) :
    ∀ s, s ∈ states ∨ known s →
      RowCertificate edge s (lookup (fillTable edge states table) s) := by
  induction topological generalizing table with
  | nil =>
    intro s hs
    exact initial s (by simpa using hs)
  | @cons known state states ready tail ih =>
    have fresh := buildEntry_certificate edge table state (fun i hi => initial _ (ready i hi))
    have extended := lookup_extend_certificate edge table known state
      (buildEntry edge table state) initial fresh
    have next := ih (buildEntry edge table state :: table) extended
    intro s hs
    apply next
    rcases hs with hm | hk
    · rcases List.mem_cons.mp hm with he | hm
      · exact Or.inr (Or.inl he)
      · exact Or.inl hm
    · exact Or.inr (Or.inr hk)

theorem buildTable_certificate (whole : List Nat) (edge : EdgeCost)
    (state : List Nat) (included : state.Sublist whole) :
    RowCertificate edge state (lookup (buildTable whole edge) state) := by
  apply fillTable_certificate edge (fun _ => False) (subsets whole) []
    (subsets_topological whole) (fun _ h => False.elim h)
  exact Or.inl ((mem_subsets_iff whole state).mpr included)

theorem buildTable_bellman (whole : List Nat) (edge : EdgeCost) :
    BellmanLower whole edge (buildTable whole edge) := by
  constructor
  · have h := buildTable_certificate whole edge [] (List.nil_sublist whole)
    have empty : (lookup (buildTable whole edge) []).order = [] :=
      (List.Perm.nil_eq h.2.1.symm).symm
    change (lookup (buildTable whole edge) []).cost = 0
    rw [h.2.2.1, empty]
    rfl
  · intro state included i present
    have parent := buildTable_certificate whole edge state included
    have child := buildTable_certificate whole edge (state.erase i)
      (List.erase_sublist.trans included)
    have hp : (i :: (lookup (buildTable whole edge) (state.erase i)).order).Perm state :=
      List.cons_perm_iff_perm_erase.mpr ⟨present, child.2.1⟩
    have h := parent.2.2.2 _ hp
    simp only [pathCost] at h
    rw [← child.2.2.1] at h
    exact h

theorem plan_always_accepts (whole : List Nat) (edge : EdgeCost) :
    (plan whole edge).accepted = true := by
  simp only [plan, fillTableCounted_spec]
  change checkPlan whole edge (buildTable whole edge)
    (lookup (buildTable whole edge) whole).order = true
  apply (checkPlan_iff whole edge (buildTable whole edge) _).mpr
  have h := buildTable_certificate whole edge whole (List.Sublist.refl _)
  exact ⟨buildTable_bellman whole edge, h.2.1, h.2.2.1.symm⟩

theorem plan_unconditional_certificate (whole : List Nat) (edge : EdgeCost) :
    (plan whole edge).order.Perm whole ∧
    (plan whole edge).cost = pathCost edge whole (plan whole edge).order ∧
    ∀ other, other.Perm whole → (plan whole edge).cost ≤ pathCost edge whole other :=
  plan_sound whole edge (plan_always_accepts whole edge)

theorem weightedPlan_accepts_iff (whole : List Nat) (eval : Nat → α → Bool)
    (weight : Nat → Nat) (xs : List α) :
    (weightedPlan whole eval weight xs).accepted = true ↔ whole.Nodup := by
  simp [weightedPlan, plan_always_accepts]

theorem weightedPlan_unconditional_certificate (whole : List Nat)
    (eval : Nat → α → Bool) (weight : Nat → Nat) (xs : List α)
    (positions_unique : whole.Nodup) :
    let p := weightedPlan whole eval weight xs
    p.order.Perm whole ∧ p.cost = (Schedule.runLabels eval weight p.order xs).2 ∧
    (∀ other, other.Perm whole → p.cost ≤ (Schedule.runLabels eval weight other xs).2) ∧
    (Schedule.runLabels eval weight p.order xs).1 =
      (Schedule.runLabels eval weight whole xs).1 :=
  weightedPlan_certificate whole eval weight xs
    ((weightedPlan_accepts_iff whole eval weight xs).mpr positions_unique)

end CertifiedSieve.SubsetDP

#print axioms CertifiedSieve.SubsetDP.mem_subsets_iff
#print axioms CertifiedSieve.SubsetDP.subsets_length
#print axioms CertifiedSieve.SubsetDP.sum_map_succ
#print axioms CertifiedSieve.SubsetDP.sum_append_nat
#print axioms CertifiedSieve.SubsetDP.transitionCount_cons
#print axioms CertifiedSieve.SubsetDP.transitionCount_double
#print axioms CertifiedSieve.SubsetDP.checkLower_iff
#print axioms CertifiedSieve.SubsetDP.bellman_lower_bounds_paths
#print axioms CertifiedSieve.SubsetDP.checkPlan_iff
#print axioms CertifiedSieve.SubsetDP.checked_plan_globally_optimal
#print axioms CertifiedSieve.SubsetDP.scanCandidatesCounted_spec
#print axioms CertifiedSieve.SubsetDP.buildEntryCounted_spec
#print axioms CertifiedSieve.SubsetDP.fillTableCounted_spec
#print axioms CertifiedSieve.SubsetDP.fillTable_length
#print axioms CertifiedSieve.SubsetDP.buildTable_length
#print axioms CertifiedSieve.SubsetDP.plan_rows
#print axioms CertifiedSieve.SubsetDP.plan_transitions
#print axioms CertifiedSieve.SubsetDP.plan_sound
#print axioms CertifiedSieve.SubsetDP.active_iff
#print axioms CertifiedSieve.SubsetDP.population_initial
#print axioms CertifiedSieve.SubsetDP.active_erase
#print axioms CertifiedSieve.SubsetDP.population_erase
#print axioms CertifiedSieve.SubsetDP.pathCost_eq_weighted
#print axioms CertifiedSieve.SubsetDP.weightedPlan_certificate
#print axioms CertifiedSieve.SubsetDP.checked_subset_example
#print axioms CertifiedSieve.SubsetDP.empty_subset_example
#print axioms CertifiedSieve.SubsetDP.duplicate_positions_rejected
#print axioms CertifiedSieve.SubsetDP.forged_root_cost_rejected
#print axioms CertifiedSieve.SubsetDP.forged_terminal_cost_rejected
#print axioms CertifiedSieve.SubsetDP.invalid_order_rejected
#print axioms CertifiedSieve.SubsetDP.topological_mono
#print axioms CertifiedSieve.SubsetDP.topological_append
#print axioms CertifiedSieve.SubsetDP.topological_map_cons
#print axioms CertifiedSieve.SubsetDP.subsets_topological
#print axioms CertifiedSieve.SubsetDP.minEntry_spec
#print axioms CertifiedSieve.SubsetDP.candidate_feasible
#print axioms CertifiedSieve.SubsetDP.buildEntry_certificate
#print axioms CertifiedSieve.SubsetDP.lookup_cons_eq
#print axioms CertifiedSieve.SubsetDP.lookup_extend_certificate
#print axioms CertifiedSieve.SubsetDP.fillTable_certificate
#print axioms CertifiedSieve.SubsetDP.buildTable_certificate
#print axioms CertifiedSieve.SubsetDP.buildTable_bellman
#print axioms CertifiedSieve.SubsetDP.plan_always_accepts
#print axioms CertifiedSieve.SubsetDP.plan_unconditional_certificate
#print axioms CertifiedSieve.SubsetDP.weightedPlan_accepts_iff
#print axioms CertifiedSieve.SubsetDP.weightedPlan_unconditional_certificate
