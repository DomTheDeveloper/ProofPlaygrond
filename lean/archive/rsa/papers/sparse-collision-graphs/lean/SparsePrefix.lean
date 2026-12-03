import Std

/-!
# Certified sparse weighted path aggregation

Public byline: Dom the Developer.

The executable builder consumes the low `depth` bits of each natural-number
code. Its input is a list: repeated words retain their multiplicity, and all
natural weights (including zero) are retained. One partition scans its input
once and assigns each entry to exactly one child. Empty inputs stop at once.

Theorems establish exact cached path sums, exact source-level bit visits,
exact terminal aggregation visits, and a bound on the actual nonempty trie
nodes. They do not identify this trie with a separately implemented Python
hash-consed graph, prove number-theoretic input generation, or provide a bound
on the cost of obtaining the input list or of arbitrary-precision arithmetic.
-/

namespace CertifiedCollision.SparsePrefix

/-- A natural code and its natural weight. Codes are read least-bit first. -/
abbrev Entry := Nat × Nat

def lowBit (code : Nat) : Bool := code % 2 == 1

def tailEntry (entry : Entry) : Entry := (entry.1 / 2, entry.2)

/-- Independent path predicate; only the displayed number of low bits matters. -/
def matchesPrefix : List Bool → Nat → Bool
  | [], _ => true
  | bit :: path, code =>
      if lowBit code == bit then matchesPrefix path (code / 2) else false

/-- Independent direct weighted sum over the original input list. -/
def prefixSum : List Entry → List Bool → Nat
  | [], _ => 0
  | entry :: entries, path =>
      (if matchesPrefix path entry.1 then entry.2 else 0) + prefixSum entries path

structure Partition where
  low : List Entry
  high : List Entry
  bitVisits : Nat
  deriving Repr

/-- One classification and one counter increment for each input occurrence. -/
def partition : List Entry → Partition
  | [] => ⟨[], [], 0⟩
  | entry :: entries =>
      let rest := partition entries
      if lowBit entry.1 then
        ⟨rest.low, tailEntry entry :: rest.high, rest.bitVisits + 1⟩
      else
        ⟨tailEntry entry :: rest.low, rest.high, rest.bitVisits + 1⟩

def childEntries (parts : Partition) (bit : Bool) : List Entry :=
  if bit then parts.high else parts.low

theorem partition_visits (entries : List Entry) :
    (partition entries).bitVisits = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      cases h : lowBit entry.1 <;> simp [partition, h, ih]

theorem partition_lengths (entries : List Entry) :
    (partition entries).low.length + (partition entries).high.length = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      cases h : lowBit entry.1 <;> simp only [partition, h, Bool.false_eq_true,
        if_false, if_true, List.length_cons] <;> omega

/-- Each branch has exactly the original entries matching its selected next bit. -/
theorem partition_prefix (entries : List Entry) (bit : Bool) (path : List Bool) :
    prefixSum (childEntries (partition entries) bit) path =
      prefixSum entries (bit :: path) := by
  induction entries with
  | nil => cases bit <;> rfl
  | cons entry entries ih =>
      cases bit <;> cases h : lowBit entry.1 <;>
        simp [partition, childEntries, prefixSum, matchesPrefix, tailEntry, h] at ih ⊢ <;>
        exact ih

theorem partition_weight (entries : List Entry) :
    prefixSum (partition entries).low [] + prefixSum (partition entries).high [] =
      prefixSum entries [] := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      cases h : lowBit entry.1 <;>
        simp only [partition, h, Bool.false_eq_true, if_false, if_true,
          prefixSum, matchesPrefix, tailEntry] <;> omega

theorem prefixSum_append (left right : List Entry) (path : List Bool) :
    prefixSum (left ++ right) path = prefixSum left path + prefixSum right path := by
  induction left with
  | nil => simp [prefixSum]
  | cons entry entries ih => simp [prefixSum, ih, Nat.add_assoc]

/-- Return total weight and the number of terminal weight additions performed. -/
def aggregate : List Entry → Nat × Nat
  | [] => (0, 0)
  | entry :: entries =>
      let rest := aggregate entries
      (entry.2 + rest.1, rest.2 + 1)

theorem aggregate_spec (entries : List Entry) :
    aggregate entries = (prefixSum entries [], entries.length) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih => simp [aggregate, prefixSum, matchesPrefix, ih]

inductive Trie where
  | empty
  | leaf (weight : Nat)
  | node (weight : Nat) (low high : Trie)
  deriving Repr, BEq

def weight : Trie → Nat
  | .empty => 0
  | .leaf total => total
  | .node total _ _ => total

def query (trie : Trie) : List Bool → Nat
  | [] => weight trie
  | bit :: path =>
      match trie with
      | .empty => 0
      | .leaf _ => 0
      | .node _ low high => query (if bit then high else low) path

structure Build where
  trie : Trie
  bitVisits : Nat
  terminalVisits : Nat
  branchAdds : Nat
  sparseCalls : Nat
  deriving Repr

/--
Actual sparse builder. Only a nonempty input at positive depth is partitioned.
The stored parent weight adds both child weights, even if they happen to agree.
-/
def build : Nat → List Entry → Build
  | _, [] => ⟨.empty, 0, 0, 0, 1⟩
  | 0, entry :: entries =>
      let result := aggregate (entry :: entries)
      ⟨.leaf result.1, 0, result.2, 0, 1⟩
  | depth + 1, entry :: entries =>
      let parts := partition (entry :: entries)
      let low := build depth parts.low
      let high := build depth parts.high
      ⟨.node (weight low.trie + weight high.trie) low.trie high.trie,
        parts.bitVisits + low.bitVisits + high.bitVisits,
        low.terminalVisits + high.terminalVisits,
        low.branchAdds + high.branchAdds + 1,
        low.sparseCalls + high.sparseCalls + 1⟩

theorem build_empty (depth : Nat) : build depth [] = ⟨.empty, 0, 0, 0, 1⟩ := by
  cases depth <;> rfl

theorem build_weight (depth : Nat) (entries : List Entry) :
    weight (build depth entries).trie = prefixSum entries [] := by
  induction depth generalizing entries with
  | zero =>
      cases entries with
      | nil => rfl
      | cons entry entries => simp [build, aggregate_spec, weight]
  | succ depth ih =>
      cases entries with
      | nil => rfl
      | cons entry entries =>
          change weight (build depth (partition (entry :: entries)).low).trie +
            weight (build depth (partition (entry :: entries)).high).trie = _
          rw [ih, ih]
          exact partition_weight (entry :: entries)

/-- Every cached path sum agrees with the independent original-list predicate. -/
theorem build_query (depth : Nat) (entries : List Entry) (path : List Bool)
    (within : path.length ≤ depth) :
    query (build depth entries).trie path = prefixSum entries path := by
  induction depth generalizing entries path with
  | zero =>
      cases path with
      | nil => exact build_weight 0 entries
      | cons bit path => simp at within
  | succ depth ih =>
      cases path with
      | nil => exact build_weight (depth + 1) entries
      | cons bit path =>
          have shorter : path.length ≤ depth := by simpa using within
          cases entries with
          | nil => rfl
          | cons entry entries =>
              cases bit <;> simp only [build, query, Bool.false_eq_true, if_true, if_false]
              · rw [ih _ _ shorter]
                exact partition_prefix (entry :: entries) false path
              · rw [ih _ _ shorter]
                exact partition_prefix (entry :: entries) true path

/-- Input concatenation adds every cached path weight; duplicates are not removed. -/
theorem build_query_append (depth : Nat) (left right : List Entry) (path : List Bool)
    (within : path.length ≤ depth) :
    query (build depth (left ++ right)).trie path =
      query (build depth left).trie path + query (build depth right).trie path := by
  rw [build_query _ _ _ within, build_query _ _ _ within,
    build_query _ _ _ within, prefixSum_append]

/-- Both branches contribute, including when their aggregate values are equal. -/
theorem build_child_weights (depth : Nat) (entries : List Entry) :
    weight (build (depth + 1) entries).trie =
      weight (build depth (partition entries).low).trie +
      weight (build depth (partition entries).high).trie := by
  cases entries with
  | nil => simp [partition, build_empty, weight]
  | cons entry entries => rfl

/-- Exactly one bit classification per input occurrence per selected bit. -/
theorem build_bit_visits (depth : Nat) (entries : List Entry) :
    (build depth entries).bitVisits = depth * entries.length := by
  induction depth generalizing entries with
  | zero => cases entries <;> simp [build]
  | succ depth ih =>
      cases entries with
      | nil => simp [build]
      | cons entry entries =>
          simp only [build, ih, partition_visits]
          rw [Nat.add_assoc]
          rw [← Nat.mul_add]
          rw [partition_lengths]
          simp [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Every list occurrence reaches one terminal aggregation, including duplicates. -/
theorem build_terminal_visits (depth : Nat) (entries : List Entry) :
    (build depth entries).terminalVisits = entries.length := by
  induction depth generalizing entries with
  | zero =>
      cases entries with
      | nil => rfl
      | cons entry entries => simp [build, aggregate_spec]
  | succ depth ih =>
      cases entries with
      | nil => rfl
      | cons entry entries =>
          simp only [build, ih]
          exact partition_lengths (entry :: entries)

def branchNodes : Trie → Nat
  | .empty => 0
  | .leaf _ => 0
  | .node _ low high => branchNodes low + branchNodes high + 1

theorem build_branch_adds (depth : Nat) (entries : List Entry) :
    (build depth entries).branchAdds = branchNodes (build depth entries).trie := by
  induction depth generalizing entries with
  | zero => cases entries <;> rfl
  | succ depth ih =>
      cases entries with
      | nil => rfl
      | cons entry entries => simp only [build, branchNodes, ih]

/-- Actual recursive calls, including the calls that stop at an empty child. -/
theorem build_sparse_calls (depth : Nat) (entries : List Entry) :
    (build depth entries).sparseCalls = 2 * (build depth entries).branchAdds + 1 := by
  induction depth generalizing entries with
  | zero => cases entries <;> rfl
  | succ depth ih =>
      cases entries with
      | nil => rfl
      | cons entry entries =>
          simp only [build, ih]
          omega

/-- Nonempty trie nodes at the given level; zero-weight entries remain present. -/
def width : Trie → Nat → Nat
  | .empty, _ => 0
  | .leaf _, 0 => 1
  | .leaf _, _ + 1 => 0
  | .node _ _ _, 0 => 1
  | .node _ low high, level + 1 => width low level + width high level

theorem width_binary_bound (trie : Trie) (level : Nat) :
    width trie level ≤ 2 ^ level := by
  induction level generalizing trie with
  | zero => cases trie <;> simp [width]
  | succ level ih =>
      cases trie with
      | empty => simp [width]
      | leaf total => simp [width]
      | node total low high =>
          have hl := ih low
          have hh := ih high
          simp only [width, Nat.pow_succ]
          omega

theorem build_width_length_bound (depth : Nat) (entries : List Entry) (level : Nat) :
    width (build depth entries).trie level ≤ entries.length := by
  induction depth generalizing entries level with
  | zero =>
      cases entries with
      | nil => simp [build, width]
      | cons entry entries => cases level <;> simp [build, width]
  | succ depth ih =>
      cases entries with
      | nil => simp [build, width]
      | cons entry entries =>
          cases level with
          | zero => simp [build, width]
          | succ level =>
              simp only [build, width]
              have hl := ih (partition (entry :: entries)).low level
              have hh := ih (partition (entry :: entries)).high level
              have conserved := partition_lengths (entry :: entries)
              omega

theorem build_width_bound (depth : Nat) (entries : List Entry) (level : Nat) :
    width (build depth entries).trie level ≤ min (2 ^ level) entries.length :=
  Nat.le_min.mpr ⟨width_binary_bound _ _, build_width_length_bound _ _ _⟩

def occupiedNodes : Trie → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ low high => 1 + occupiedNodes low + occupiedNodes high

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_le (f g : Nat → Nat) (n : Nat)
    (bounded : ∀ i, i < n → f i ≤ g i) : sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      exact Nat.add_le_add (ih (fun i hi => bounded i (by omega)))
        (bounded n (by omega))

theorem empty_level_sum (n : Nat) : sumRange (width .empty) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change sumRange (width .empty) n + 0 = 0
      rw [ih]

theorem leaf_level_sum (total depth : Nat) :
    sumRange (width (.leaf total)) (depth + 1) = 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change sumRange (width (.leaf total)) (depth + 1) + 0 = 1
      rw [ih]

theorem node_level_sum (total : Nat) (low high : Trie) (depth : Nat) :
    sumRange (width (.node total low high)) (depth + 1) =
      1 + sumRange (width low) depth + sumRange (width high) depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change sumRange (width (.node total low high)) (depth + 1) +
        (width low depth + width high depth) = _
      rw [ih]
      simp only [sumRange]
      omega

/-- The sum of widths counts all actual nonempty nodes in the constructed trie. -/
theorem build_occupied_levels (depth : Nat) (entries : List Entry) :
    occupiedNodes (build depth entries).trie =
      sumRange (width (build depth entries).trie) (depth + 1) := by
  induction depth generalizing entries with
  | zero =>
      cases entries with
      | nil => rfl
      | cons entry entries => rfl
  | succ depth ih =>
      cases entries with
      | nil => simp [build, occupiedNodes, empty_level_sum]
      | cons entry entries =>
          simp only [build, occupiedNodes, node_level_sum]
          rw [ih, ih]

/-- A duplicate-aware bound: k is input length, not an assumed distinct count. -/
theorem build_occupied_bound (depth : Nat) (entries : List Entry) :
    occupiedNodes (build depth entries).trie ≤
      sumRange (fun level => min (2 ^ level) entries.length) (depth + 1) := by
  rw [build_occupied_levels]
  apply sumRange_le
  intro level _
  exact build_width_bound depth entries level

end CertifiedCollision.SparsePrefix

#print axioms CertifiedCollision.SparsePrefix.partition_visits
#print axioms CertifiedCollision.SparsePrefix.partition_lengths
#print axioms CertifiedCollision.SparsePrefix.partition_prefix
#print axioms CertifiedCollision.SparsePrefix.partition_weight
#print axioms CertifiedCollision.SparsePrefix.prefixSum_append
#print axioms CertifiedCollision.SparsePrefix.aggregate_spec
#print axioms CertifiedCollision.SparsePrefix.build_empty
#print axioms CertifiedCollision.SparsePrefix.build_weight
#print axioms CertifiedCollision.SparsePrefix.build_query
#print axioms CertifiedCollision.SparsePrefix.build_query_append
#print axioms CertifiedCollision.SparsePrefix.build_child_weights
#print axioms CertifiedCollision.SparsePrefix.build_bit_visits
#print axioms CertifiedCollision.SparsePrefix.build_terminal_visits
#print axioms CertifiedCollision.SparsePrefix.build_branch_adds
#print axioms CertifiedCollision.SparsePrefix.build_sparse_calls
#print axioms CertifiedCollision.SparsePrefix.width_binary_bound
#print axioms CertifiedCollision.SparsePrefix.build_width_length_bound
#print axioms CertifiedCollision.SparsePrefix.build_width_bound
#print axioms CertifiedCollision.SparsePrefix.sumRange_le
#print axioms CertifiedCollision.SparsePrefix.empty_level_sum
#print axioms CertifiedCollision.SparsePrefix.leaf_level_sum
#print axioms CertifiedCollision.SparsePrefix.node_level_sum
#print axioms CertifiedCollision.SparsePrefix.build_occupied_levels
#print axioms CertifiedCollision.SparsePrefix.build_occupied_bound
