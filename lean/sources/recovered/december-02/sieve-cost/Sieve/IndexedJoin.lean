import Sieve.Join

/-!
# Materialized direct-address bucket joins

`Table β K` is a fixed-size array of K payload lists. Building it performs one
array read, one array write, and one payload cons per right-row occurrence.
Joining performs one array read per left-row occurrence and emits exactly the
matching triples. The table is materialized once; probes do not rescan the input.

The counters below name abstract operations. Array initialization, access, and
update, payload cons, and output cons have separate counts. These are not machine
bit-time or peak-memory certificates: reference counting, copy-on-write behavior,
recursion stacks, payload representation, and allocation remain implementation
costs. Final index storage is measured in slots and payload records.
-/

namespace CertifiedSieve.IndexedJoin

abbrev Table (β : Type) (K : Nat) := Vector (List β) K

def bucket {β : Type} {K : Nat} (table : Table β K) (key : Fin K) : List β :=
  table[key.val]

def prepend {β : Type} {K : Nat} (table : Table β K)
    (key : Fin K) (value : β) : Table β K :=
  table.set key.val (value :: bucket table key)

def build {β : Type} {K : Nat} : List (Fin K × β) → Table β K
  | [] => Vector.replicate K []
  | (key, value) :: rest => prepend (build rest) key value

theorem bucket_prepend {β : Type} {K : Nat} (table : Table β K)
    (key atKey : Fin K) (value : β) :
    bucket (prepend table key value) atKey =
      if key = atKey then value :: bucket table key else bucket table atKey := by
  simp only [bucket, prepend, Vector.getElem_set]
  simp only [Fin.val_inj]

theorem build_bucket {β : Type} {K : Nat}
    (right : List (Fin K × β)) (key : Fin K) :
    bucket (build right) key =
      (right.filter (fun row => decide (key = row.1))).map Prod.snd := by
  induction right with
  | nil => simp [build, bucket]
  | cons row rest ih =>
    rcases row with ⟨other, value⟩
    simp only [build, bucket_prepend, List.filter_cons]
    by_cases same : other = key
    · subst other
      simp [ih]
    · have different : key ≠ other := Ne.symm same
      simp [same, different, ih]

theorem build_slot_count {β : Type} {K : Nat} (right : List (Fin K × β)) :
    (build right).toArray.size = K := Vector.size_toArray _

theorem build_bucket_length {β : Type} {K : Nat}
    (right : List (Fin K × β)) (key : Fin K) :
    (bucket (build right) key).length = Join.bucketSize key right := by
  simp [build_bucket, Join.bucketSize]

theorem build_bucket_length_le {β : Type} {K : Nat}
    (right : List (Fin K × β)) (key : Fin K) :
    (bucket (build right) key).length ≤ right.length := by
  rw [build_bucket_length]
  exact Join.bucketSize_le_length key right

def payloadRecords {β : Type} {K : Nat} (table : Table β K) : Nat :=
  (table.toList.map List.length).sum

theorem list_set_cons_records {β : Type} (rows : List (List β))
    (i : Nat) (inside : i < rows.length) (value : β) :
    ((rows.set i (value :: rows[i])).map List.length).sum =
      (rows.map List.length).sum + 1 := by
  induction rows generalizing i with
  | nil => simp at inside
  | cons row rest ih =>
    cases i with
    | zero => simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    | succ i =>
      have smaller : i < rest.length := Nat.lt_of_succ_lt_succ inside
      simpa [Nat.add_assoc] using congrArg (fun n => row.length + n) (ih i smaller)

theorem prepend_payloadRecords {β : Type} {K : Nat} (table : Table β K)
    (key : Fin K) (value : β) :
    payloadRecords (prepend table key value) = payloadRecords table + 1 := by
  have inside : key.val < table.toList.length := by simp
  have h := list_set_cons_records table.toList key.val inside value
  simpa [payloadRecords, prepend, bucket, Vector.toList_set] using h

theorem build_payloadRecords {β : Type} {K : Nat} (right : List (Fin K × β)) :
    payloadRecords (build right) = right.length := by
  induction right with
  | nil => simp [build, payloadRecords]
  | cons row rest ih =>
    rcases row with ⟨key, value⟩
    simp [build, prepend_payloadRecords, ih]

structure BuildCost where
  slots : Nat
  reads : Nat
  writes : Nat
  payloadCons : Nat
  deriving Repr, DecidableEq

def buildCounted {β : Type} {K : Nat} : List (Fin K × β) → Table β K × BuildCost
  | [] => (Vector.replicate K [], ⟨K, 0, 0, 0⟩)
  | (key, value) :: rest =>
      let (table, cost) := buildCounted rest
      (prepend table key value,
       ⟨cost.slots, cost.reads + 1, cost.writes + 1, cost.payloadCons + 1⟩)

theorem buildCounted_spec {β : Type} {K : Nat} (right : List (Fin K × β)) :
    buildCounted right = (build right, ⟨K, right.length, right.length, right.length⟩) := by
  induction right with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨key, value⟩
    simp [buildCounted, build, ih]

/-- Fused map-and-prepend: each matching payload allocates one output cons. -/
def emit {α β : Type} {K : Nat} (a : α) (key : Fin K) :
    List β → List (α × Fin K × β) → List (α × Fin K × β)
  | [], tail => tail
  | b :: rest, tail => (a, key, b) :: emit a key rest tail

theorem emit_eq_map_append {α β : Type} {K : Nat} (a : α) (key : Fin K)
    (values : List β) (tail : List (α × Fin K × β)) :
    emit a key values tail = values.map (fun b => (a, key, b)) ++ tail := by
  induction values with
  | nil => rfl
  | cons b bs ih => simp [emit, ih]

theorem emit_length {α β : Type} {K : Nat} (a : α) (key : Fin K)
    (values : List β) (tail : List (α × Fin K × β)) :
    (emit a key values tail).length = values.length + tail.length := by
  simp [emit_eq_map_append]

def probe {α β : Type} {K : Nat} (table : Table β K) :
    List (α × Fin K) → List (α × Fin K × β)
  | [] => []
  | (a, key) :: rest => emit a key (bucket table key) (probe table rest)

def join {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) : List (α × Fin K × β) :=
  probe (build right) left

theorem probe_build_eq_reference {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    probe (build right) left = Join.join left right := by
  induction left with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨a, key⟩
    simp [probe, emit_eq_map_append, build_bucket, Join.join, Join.joinRow,
      List.map_map, ih, Function.comp_def]

theorem join_eq_reference {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    join left right = Join.join left right := probe_build_eq_reference left right

theorem join_length_eq_bucket_sum {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    (join left right).length = (left.map (fun row => Join.bucketSize row.2 right)).sum := by
  rw [join_eq_reference]
  exact Join.join_length_eq_bucket_sum left right

theorem join_length_le_bucket_bound {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) (bound : Nat)
    (bounded : ∀ row, row ∈ left → Join.bucketSize row.2 right ≤ bound) :
    (join left right).length ≤ left.length * bound := by
  rw [join_eq_reference]
  exact Join.join_length_le_bucket_bound left right bound bounded

def emitCounted {α β : Type} {K : Nat} (a : α) (key : Fin K) :
    List β → List (α × Fin K × β) → List (α × Fin K × β) × Nat
  | [], tail => (tail, 0)
  | b :: rest, tail =>
      let (result, count) := emitCounted a key rest tail
      ((a, key, b) :: result, count + 1)

theorem emitCounted_spec {α β : Type} {K : Nat} (a : α) (key : Fin K)
    (values : List β) (tail : List (α × Fin K × β)) :
    emitCounted a key values tail = (emit a key values tail, values.length) := by
  induction values with
  | nil => rfl
  | cons b bs ih => simp [emitCounted, emit, ih]

structure ProbeCost where
  reads : Nat
  outputCons : Nat
  deriving Repr, DecidableEq

def probeCounted {α β : Type} {K : Nat} (table : Table β K) :
    List (α × Fin K) → List (α × Fin K × β) × ProbeCost
  | [] => ([], ⟨0, 0⟩)
  | (a, key) :: rest =>
      let (tail, cost) := probeCounted table rest
      let (result, count) := emitCounted a key (bucket table key) tail
      (result, ⟨cost.reads + 1, cost.outputCons + count⟩)

theorem probeCounted_spec {α β : Type} {K : Nat} (table : Table β K)
    (left : List (α × Fin K)) :
    probeCounted table left = (probe table left, ⟨left.length, (probe table left).length⟩) := by
  induction left with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨a, key⟩
    simp [probeCounted, probe, emitCounted_spec, ih, emit_length, Nat.add_comm]

def joinCounted {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    List (α × Fin K × β) × BuildCost × ProbeCost :=
  let (table, construction) := buildCounted right
  let (result, execution) := probeCounted table left
  (result, construction, execution)

theorem joinCounted_spec {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    joinCounted left right =
      (Join.join left right,
       ⟨K, right.length, right.length, right.length⟩,
       ⟨left.length, (Join.join left right).length⟩) := by
  simp [joinCounted, buildCounted_spec, probeCounted_spec, probe_build_eq_reference]

/-- All named primitive events have unit weight in this explicit abstract model. -/
def work (construction : BuildCost) (execution : ProbeCost) : Nat :=
  construction.slots + construction.reads + construction.writes + construction.payloadCons +
    execution.reads + execution.outputCons

theorem join_work {α β : Type} {K : Nat}
    (left : List (α × Fin K)) (right : List (Fin K × β)) :
    work (joinCounted left right).2.1 (joinCounted left right).2.2 =
      K + 3 * right.length + left.length + (Join.join left right).length := by
  rw [joinCounted_spec]
  simp [work, Nat.mul_add, Nat.add_mul]
  omega

/-- Reusing a materialized index charges construction exactly once. -/
def reuseWork (construction probeWork uses : Nat) : Nat := construction + uses * probeWork

theorem reuse_break_even (construction indexed direct uses : Nat)
    (saving : Nat) (difference : direct = indexed + saving) :
    reuseWork construction indexed uses ≤ uses * direct ↔ construction ≤ uses * saving := by
  simp only [reuseWork, difference, Nat.mul_add]
  omega

theorem index_storage_records {β : Type} {K : Nat} (right : List (Fin K × β)) :
    (build right).toArray.size + payloadRecords (build right) = K + right.length := by
  rw [build_slot_count, build_payloadRecords]

theorem empty_key_domain {α β : Type}
    (left : List (α × Fin 0)) (right : List (Fin 0 × β)) :
    left = [] ∧ right = [] ∧ join left right = [] := by
  have hl : left = [] := by
    cases left with
    | nil => rfl
    | cons row rest => exact Fin.elim0 row.2
  have hr : right = [] := by
    cases right with
    | nil => rfl
    | cons row rest => exact Fin.elim0 row.1
  simp [hl, hr, join, probe]

theorem preserves_order_and_duplicates_example :
    join ([(7, 1), (8, 0), (7, 1)] : List (Nat × Fin 2))
      ([(1, 5), (0, 3), (1, 4), (1, 5)] : List (Fin 2 × Nat)) =
      [(7, 1, 5), (7, 1, 4), (7, 1, 5), (8, 0, 3),
       (7, 1, 5), (7, 1, 4), (7, 1, 5)] := by
  decide

/-! ## Arbitrary-arity combinations retain the same key throughout -/

def prependAll {β : Type} (value : β) : List (List β) → List (List β) → List (List β)
  | [], tail => tail
  | row :: rest, tail => (value :: row) :: prependAll value rest tail

theorem prependAll_eq_map_append {β : Type} (value : β)
    (rows tail : List (List β)) :
    prependAll value rows tail = rows.map (List.cons value) ++ tail := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [prependAll, ih]

def extend {β : Type} : List β → List (List β) → List (List β)
  | [], _ => []
  | value :: rest, rows => prependAll value rows (extend rest rows)

theorem extend_length {β : Type} (values : List β) (rows : List (List β)) :
    (extend values rows).length = values.length * rows.length := by
  induction values with
  | nil => simp [extend]
  | cons value rest ih =>
    simp [extend, prependAll_eq_map_append, ih, Nat.add_mul, Nat.add_comm]

theorem nil_not_mem_extend {β : Type} (values : List β) (rows : List (List β)) :
    ([] : List β) ∉ extend values rows := by
  induction values with
  | nil => simp [extend]
  | cons value rest ih => simp [extend, prependAll_eq_map_append, ih]

theorem cons_mem_extend {β : Type} (value : β) (row values : List β)
    (rows : List (List β)) :
    (value :: row) ∈ extend values rows ↔ value ∈ values ∧ row ∈ rows := by
  induction values with
  | nil => simp [extend]
  | cons head rest ih =>
    simp only [extend, prependAll_eq_map_append, List.mem_append, List.mem_map,
      List.cons.injEq, ih, List.mem_cons]
    constructor
    · rintro (⟨r, hr, hh, ht⟩ | ⟨hv, hr⟩)
      · cases hh
        cases ht
        exact ⟨Or.inl rfl, hr⟩
      · exact ⟨Or.inr hv, hr⟩
    · rintro ⟨hh | ht, hr⟩
      · subst head
        exact Or.inl ⟨row, hr, rfl, rfl⟩
      · exact Or.inr ⟨ht, hr⟩

def product : List Nat → Nat
  | [] => 1
  | n :: rest => n * product rest

def Matches {α β : Type} (relation : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: xs, b :: ys => relation a b ∧ Matches relation xs ys
  | _, _ => False

theorem matches_length {α β : Type} (relation : α → β → Prop)
    (xs : List α) (ys : List β) (h : Matches relation xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Matches]
  | cons x rest ih =>
    cases ys with
    | nil => simp [Matches] at h
    | cons y tail => exact congrArg (· + 1) (ih tail h.2)

def fiberProduct {β : Type} {K : Nat} (key : Fin K) :
    List (Table β K) → List (List β)
  | [] => [[]]
  | table :: rest => extend (bucket table key) (fiberProduct key rest)

theorem fiberProduct_length {β : Type} {K : Nat}
    (key : Fin K) (tables : List (Table β K)) :
    (fiberProduct key tables).length =
      product (tables.map (fun table => (bucket table key).length)) := by
  induction tables with
  | nil => rfl
  | cons table rest ih => simp [fiberProduct, extend_length, ih, product]

theorem mem_fiberProduct {β : Type} {K : Nat} (key : Fin K)
    (tables : List (Table β K)) (values : List β) :
    values ∈ fiberProduct key tables ↔
      Matches (fun value table => value ∈ bucket table key) values tables := by
  induction tables generalizing values with
  | nil => cases values <;> simp [fiberProduct, Matches]
  | cons table rest ih =>
    cases values with
    | nil => simp [fiberProduct, nil_not_mem_extend, Matches]
    | cons value row => simp [fiberProduct, cons_mem_extend, ih, Matches]

theorem mem_fiberProduct_built {β : Type} {K : Nat} (key : Fin K)
    (relations : List (List (Fin K × β))) (values : List β) :
    values ∈ fiberProduct key (relations.map build) ↔
      Matches (fun value relation => (key, value) ∈ relation) values relations := by
  induction relations generalizing values with
  | nil => cases values <;> simp [fiberProduct, Matches]
  | cons relation rest ih =>
    cases values with
    | nil => simp [fiberProduct, nil_not_mem_extend, Matches]
    | cons value row =>
      simp [fiberProduct, cons_mem_extend, ih, build_bucket, Matches]

def combine {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) : List (Fin K × List β) :=
  let tables := relations.map build
  (List.finRange K).flatMap (fun key =>
    (fiberProduct key tables).map (fun values => (key, values)))

theorem mem_combine {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) (key : Fin K) (values : List β) :
    (key, values) ∈ combine relations ↔
      Matches (fun value relation => (key, value) ∈ relation) values relations := by
  simp [combine, mem_fiberProduct_built, List.finRange]

theorem combine_arity {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) (key : Fin K) (values : List β)
    (present : (key, values) ∈ combine relations) :
    values.length = relations.length :=
  matches_length _ values relations ((mem_combine relations key values).mp present)

theorem combine_length {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    (combine relations).length =
      ((List.finRange K).map (fun key =>
        product (relations.map (fun relation => Join.bucketSize key relation)))).sum := by
  simp [combine, List.length_flatMap, fiberProduct_length, List.map_map,
    build_bucket_length, Function.comp_def]

/-- Every intermediate Cartesian-product list is charged, including the base singleton. -/
def fiberTupleCons {β : Type} {K : Nat} (key : Fin K) : List (Table β K) → Nat
  | [] => 1
  | table :: rest =>
      (bucket table key).length * (fiberProduct key rest).length + fiberTupleCons key rest

def prependAllCounted {β : Type} (value : β) :
    List (List β) → List (List β) → List (List β) × Nat
  | [], tail => (tail, 0)
  | row :: rest, tail =>
      let (result, count) := prependAllCounted value rest tail
      ((value :: row) :: result, count + 1)

theorem prependAllCounted_spec {β : Type} (value : β)
    (rows tail : List (List β)) :
    prependAllCounted value rows tail = (prependAll value rows tail, rows.length) := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [prependAllCounted, prependAll, ih]

def extendCounted {β : Type} : List β → List (List β) → List (List β) × Nat
  | [], _ => ([], 0)
  | value :: rest, rows =>
      let (tail, tailCount) := extendCounted rest rows
      let (result, count) := prependAllCounted value rows tail
      (result, tailCount + count)

theorem extendCounted_spec {β : Type} (values : List β) (rows : List (List β)) :
    extendCounted values rows = (extend values rows, values.length * rows.length) := by
  induction values with
  | nil => simp [extendCounted, extend]
  | cons value rest ih =>
    simp [extendCounted, extend, prependAllCounted_spec, ih, Nat.add_mul]

structure FiberCost where
  reads : Nat
  tupleCons : Nat
  payloadCons : Nat
  deriving Repr, DecidableEq

def fiberProductCounted {β : Type} {K : Nat} (key : Fin K) :
    List (Table β K) → List (List β) × FiberCost
  | [] => ([[]], ⟨0, 1, 0⟩)
  | table :: rest =>
      let (tail, tailCost) := fiberProductCounted key rest
      let (result, count) := extendCounted (bucket table key) tail
      (result, ⟨tailCost.reads + 1, tailCost.tupleCons + count,
        tailCost.payloadCons + count⟩)

theorem fiberProductCounted_spec {β : Type} {K : Nat} (key : Fin K)
    (tables : List (Table β K)) :
    (fiberProductCounted key tables).1 = fiberProduct key tables ∧
    (fiberProductCounted key tables).2.reads = tables.length ∧
    (fiberProductCounted key tables).2.tupleCons = fiberTupleCons key tables ∧
    (fiberProductCounted key tables).2.payloadCons + 1 = fiberTupleCons key tables := by
  induction tables with
  | nil => simp [fiberProductCounted, fiberProduct, fiberTupleCons]
  | cons table rest ih =>
    rcases ih with ⟨out, reads, tuples, payloads⟩
    simp only [fiberProductCounted, out, extendCounted_spec, fiberProduct,
      fiberTupleCons, List.length_cons]
    exact ⟨trivial, congrArg (· + 1) reads, by omega, by omega⟩

theorem fiber_output_le_tupleCons {β : Type} {K : Nat} (key : Fin K)
    (tables : List (Table β K)) :
    (fiberProduct key tables).length ≤ fiberTupleCons key tables := by
  cases tables with
  | nil => simp [fiberProduct, fiberTupleCons]
  | cons table rest => simp [fiberProduct, extend_length, fiberTupleCons]

theorem three_way_shared_key_example :
    combine (K := 2)
      [[(0, 10), (1, 11)], [(1, 21), (0, 20), (1, 22)], [(1, 31)]] =
      [(1, [11, 21, 31]), (1, [11, 22, 31])] := by
  decide

def buildAllCounted {β : Type} {K : Nat} :
    List (List (Fin K × β)) → List (Table β K) × BuildCost
  | [] => ([], ⟨0, 0, 0, 0⟩)
  | relation :: rest =>
      let (table, a) := buildCounted relation
      let (tail, b) := buildAllCounted rest
      (table :: tail, ⟨a.slots + b.slots, a.reads + b.reads,
        a.writes + b.writes, a.payloadCons + b.payloadCons⟩)

theorem buildAllCounted_spec {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    buildAllCounted relations =
      (relations.map build,
       ⟨relations.length * K, (relations.map List.length).sum,
        (relations.map List.length).sum, (relations.map List.length).sum⟩) := by
  induction relations with
  | nil => simp [buildAllCounted]
  | cons relation rest ih =>
    simp [buildAllCounted, buildCounted_spec, ih, Nat.add_mul, Nat.add_comm]

def tagCounted {β : Type} {K : Nat} (key : Fin K) :
    List (List β) → List (Fin K × List β) → List (Fin K × List β) × Nat
  | [], tail => (tail, 0)
  | values :: rest, tail =>
      let (result, count) := tagCounted key rest tail
      ((key, values) :: result, count + 1)

theorem tagCounted_spec {β : Type} {K : Nat} (key : Fin K)
    (rows : List (List β)) (tail : List (Fin K × List β)) :
    tagCounted key rows tail = (rows.map (fun row => (key, row)) ++ tail, rows.length) := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [tagCounted, ih]

structure CombineCost where
  reads : Nat
  tupleCons : Nat
  payloadCons : Nat
  outputCons : Nat
  deriving Repr, DecidableEq

def combineTablesCounted {β : Type} {K : Nat} (tables : List (Table β K)) :
    List (Fin K) → List (Fin K × List β) × CombineCost
  | [] => ([], ⟨0, 0, 0, 0⟩)
  | key :: rest =>
      let (rows, a) := fiberProductCounted key tables
      let (tail, b) := combineTablesCounted tables rest
      let (result, count) := tagCounted key rows tail
      (result, ⟨a.reads + b.reads, a.tupleCons + b.tupleCons,
        a.payloadCons + b.payloadCons, count + b.outputCons⟩)

theorem combineTablesCounted_spec {β : Type} {K : Nat}
    (tables : List (Table β K)) (keys : List (Fin K)) :
    let result := combineTablesCounted tables keys
    result.1 = keys.flatMap (fun key =>
      (fiberProduct key tables).map (fun values => (key, values))) ∧
    result.2.reads = keys.length * tables.length ∧
    result.2.tupleCons = (keys.map (fun key => fiberTupleCons key tables)).sum ∧
    result.2.payloadCons + keys.length = result.2.tupleCons ∧
    result.2.outputCons = result.1.length := by
  induction keys with
  | nil => simp [combineTablesCounted]
  | cons key rest ih =>
    rcases fiberProductCounted_spec key tables with ⟨fo, fr, ft, fp⟩
    rcases ih with ⟨out, reads, tuples, payloads, outputs⟩
    simp only [combineTablesCounted, fo, tagCounted_spec, List.flatMap_cons,
      List.map_cons, List.sum_cons, List.length_cons, List.length_append, List.length_map,
      Nat.add_mul, Nat.one_mul]
    refine ⟨by rw [out], by omega, by omega, by omega, ?_⟩
    rw [outputs]

def combineCounted {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    List (Fin K × List β) × BuildCost × CombineCost :=
  let (tables, construction) := buildAllCounted relations
  let (result, execution) := combineTablesCounted tables (List.finRange K)
  (result, construction, execution)

theorem combineCounted_output {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    (combineCounted relations).1 = combine relations := by
  simp only [combineCounted, buildAllCounted_spec, combine]
  exact (combineTablesCounted_spec (relations.map build) (List.finRange K)).1

theorem combineCounted_construction {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    (combineCounted relations).2.1 =
      ⟨relations.length * K, (relations.map List.length).sum,
        (relations.map List.length).sum, (relations.map List.length).sum⟩ := by
  simp [combineCounted, buildAllCounted_spec]

theorem combineCounted_execution {β : Type} {K : Nat}
    (relations : List (List (Fin K × β))) :
    let execution := (combineCounted relations).2.2
    execution.reads = K * relations.length ∧
    execution.tupleCons =
      ((List.finRange K).map (fun key => fiberTupleCons key (relations.map build))).sum ∧
    execution.payloadCons + K = execution.tupleCons ∧
    execution.outputCons = (combine relations).length := by
  have h := (combineTablesCounted_spec (relations.map build) (List.finRange K)).2
  simpa only [combineCounted, buildAllCounted_spec, List.length_finRange, List.length_map,
    combine, (combineTablesCounted_spec (relations.map build) (List.finRange K)).1] using h

end CertifiedSieve.IndexedJoin

#print axioms CertifiedSieve.IndexedJoin.bucket_prepend
#print axioms CertifiedSieve.IndexedJoin.build_bucket
#print axioms CertifiedSieve.IndexedJoin.build_slot_count
#print axioms CertifiedSieve.IndexedJoin.build_bucket_length
#print axioms CertifiedSieve.IndexedJoin.build_bucket_length_le
#print axioms CertifiedSieve.IndexedJoin.list_set_cons_records
#print axioms CertifiedSieve.IndexedJoin.prepend_payloadRecords
#print axioms CertifiedSieve.IndexedJoin.build_payloadRecords
#print axioms CertifiedSieve.IndexedJoin.buildCounted_spec
#print axioms CertifiedSieve.IndexedJoin.emit_eq_map_append
#print axioms CertifiedSieve.IndexedJoin.emit_length
#print axioms CertifiedSieve.IndexedJoin.probe_build_eq_reference
#print axioms CertifiedSieve.IndexedJoin.join_eq_reference
#print axioms CertifiedSieve.IndexedJoin.join_length_eq_bucket_sum
#print axioms CertifiedSieve.IndexedJoin.join_length_le_bucket_bound
#print axioms CertifiedSieve.IndexedJoin.emitCounted_spec
#print axioms CertifiedSieve.IndexedJoin.probeCounted_spec
#print axioms CertifiedSieve.IndexedJoin.joinCounted_spec
#print axioms CertifiedSieve.IndexedJoin.join_work
#print axioms CertifiedSieve.IndexedJoin.reuse_break_even
#print axioms CertifiedSieve.IndexedJoin.index_storage_records
#print axioms CertifiedSieve.IndexedJoin.empty_key_domain
#print axioms CertifiedSieve.IndexedJoin.preserves_order_and_duplicates_example
#print axioms CertifiedSieve.IndexedJoin.prependAll_eq_map_append
#print axioms CertifiedSieve.IndexedJoin.extend_length
#print axioms CertifiedSieve.IndexedJoin.nil_not_mem_extend
#print axioms CertifiedSieve.IndexedJoin.cons_mem_extend
#print axioms CertifiedSieve.IndexedJoin.matches_length
#print axioms CertifiedSieve.IndexedJoin.fiberProduct_length
#print axioms CertifiedSieve.IndexedJoin.mem_fiberProduct
#print axioms CertifiedSieve.IndexedJoin.mem_fiberProduct_built
#print axioms CertifiedSieve.IndexedJoin.mem_combine
#print axioms CertifiedSieve.IndexedJoin.combine_arity
#print axioms CertifiedSieve.IndexedJoin.combine_length
#print axioms CertifiedSieve.IndexedJoin.prependAllCounted_spec
#print axioms CertifiedSieve.IndexedJoin.extendCounted_spec
#print axioms CertifiedSieve.IndexedJoin.fiberProductCounted_spec
#print axioms CertifiedSieve.IndexedJoin.fiber_output_le_tupleCons
#print axioms CertifiedSieve.IndexedJoin.three_way_shared_key_example
#print axioms CertifiedSieve.IndexedJoin.buildAllCounted_spec
#print axioms CertifiedSieve.IndexedJoin.tagCounted_spec
#print axioms CertifiedSieve.IndexedJoin.combineTablesCounted_spec
#print axioms CertifiedSieve.IndexedJoin.combineCounted_output
#print axioms CertifiedSieve.IndexedJoin.combineCounted_construction
#print axioms CertifiedSieve.IndexedJoin.combineCounted_execution
