import Std

/-!
# Counting the predecessor's dyadic rectangle tree

By Dom the Developer.

The indices record remaining binary subdivisions in each coordinate.
Child weights add to the parent weight, expressing disjoint point partitions.
Only rectangles containing at least two points may split. These conditions
give the paper's count/witness-query budget without assuming a running time.
-/

namespace RSA.BoundedRecovery.Boxes

inductive Tree : Nat → Nat → Type
  | leaf (a b points : Nat) : Tree a b
  | splitX {a b : Nat} (left right : Tree a b) : Tree (a+1) b
  | splitY {a b : Nat} (left right : Tree a b) : Tree a (b+1)

def Tree.weight : Tree a b → Nat
  | .leaf _ _ points => points
  | .splitX left right => left.weight + right.weight
  | .splitY left right => left.weight + right.weight

def Tree.branches : Tree a b → Nat
  | .leaf _ _ _ => 0
  | .splitX left right => 1 + left.branches + right.branches
  | .splitY left right => 1 + left.branches + right.branches

def Tree.visits : Tree a b → Nat
  | .leaf _ _ _ => 1
  | .splitX left right => 1 + left.visits + right.visits
  | .splitY left right => 1 + left.visits + right.visits

def Tree.witnesses : Tree a b → Nat
  | .leaf _ _ points => if points = 1 then 1 else 0
  | .splitX left right => left.witnesses + right.witnesses
  | .splitY left right => left.witnesses + right.witnesses

def Tree.Valid : Tree a b → Prop
  | .leaf _ _ _ => True
  | .splitX left right =>
      2 ≤ left.weight + right.weight ∧ left.Valid ∧ right.Valid
  | .splitY left right =>
      2 ≤ left.weight + right.weight ∧ left.Valid ∧ right.Valid

/-- A full binary tree has one more visit than twice its branching nodes. -/
theorem visits_eq (tree : Tree a b) : tree.visits = 2*tree.branches+1 := by
  induction tree <;> simp_all [Tree.visits, Tree.branches] <;> omega

/-- Singleton witness queries cannot outnumber the disjoint stored points. -/
theorem witnesses_le_weight (tree : Tree a b) : tree.witnesses ≤ tree.weight := by
  induction tree with
  | leaf a b points => simp only [Tree.witnesses, Tree.weight]; split <;> omega
  | splitX left right ihl ihr =>
      simp only [Tree.witnesses, Tree.weight]; omega
  | splitY left right ihl ihr =>
      simp only [Tree.witnesses, Tree.weight]; omega

/-- Each subdivision consumes one coordinate level. Every branching rectangle
contains at least two points; its descendants partition those same points. -/
theorem twice_branches_le_levels_mul_weight (tree : Tree a b) (valid : tree.Valid) :
    2*tree.branches ≤ (a+b)*tree.weight := by
  induction tree with
  | leaf a b points => simp [Tree.branches]
  | @splitX a b left right ihl ihr =>
      obtain ⟨multiple, vl, vr⟩ := valid
      have hl := ihl vl
      have hr := ihr vr
      simp only [Tree.branches, Tree.weight]
      grind
  | @splitY a b left right ihl ihr =>
      obtain ⟨multiple, vl, vr⟩ := valid
      have hl := ihl vl
      have hr := ihr vr
      simp only [Tree.branches, Tree.weight]
      grind

/-- The m-by-m depth budget gives at most m*K branch expansions. -/
theorem branches_le (tree : Tree m m) (valid : tree.Valid) :
    tree.branches ≤ m*tree.weight := by
  have h := twice_branches_le_levels_mul_weight tree valid
  have e : (m+m)*tree.weight = 2*(m*tree.weight) := by grind
  rw [e] at h
  omega

/-- Exact finite count/witness query envelope used by the paper. -/
theorem queries_le (tree : Tree m m) (valid : tree.Valid) :
    tree.visits + tree.witnesses ≤ 1+(2*m+1)*tree.weight := by
  have hb := branches_le tree valid
  have hw := witnesses_le_weight tree
  rw [visits_eq]
  grind

/-- A canonical affine row has at most M points, yielding this per-prefix bound. -/
theorem prefix_budget (tree : Tree m m) (valid : tree.Valid)
    (points : tree.weight ≤ M) :
    1 + tree.visits + tree.witnesses ≤ 2+(2*m+1)*M := by
  have h := queries_le tree valid
  have hmul := Nat.mul_le_mul_left (2*m+1) points
  omega

end RSA.BoundedRecovery.Boxes
