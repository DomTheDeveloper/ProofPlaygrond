import Std

set_option autoImplicit false

/-!
# Certified small-input bit-query lookup trees

Byline: Dom the Developer

This is a separate algorithm class from constraint graphs. Runtime receives N
only, but constant leaves contain an offline factor table. Cost counts bit
queries and internal tree nodes, not table synthesis or a uniform factoring
algorithm. The universal lower bounds below quantify over every finite tree,
including adaptive queries, repeated queries, and arbitrary query indices.
-/

namespace SmallLookup

inductive Tree where
  | leaf (out : Nat × Nat)
  | query (bit : Nat) (zero one : Tree)
  deriving Repr

def eval : Tree → Nat → Nat × Nat
  | .leaf out, _ => out
  | .query bit zero one, N => if N.testBit bit then eval one N else eval zero N

def depth : Tree → Nat
  | .leaf _ => 0
  | .query _ zero one => 1 + max (depth zero) (depth one)

def nodes : Tree → Nat
  | .leaf _ => 0
  | .query _ zero one => 1 + nodes zero + nodes one

def leaves : Tree → List (Nat × Nat)
  | .leaf out => [out]
  | .query _ zero one => leaves zero ++ leaves one

def Correct (t : Tree) (samples : List (Nat × (Nat × Nat))) : Prop :=
  samples.all (fun s => decide (eval t s.1 = s.2)) = true

/-- Number of queries actually executed on this input. -/
def evalSteps : Tree → Nat → Nat
  | .leaf _, _ => 0
  | .query bit zero one, N =>
      1 + if N.testBit bit then evalSteps one N else evalSteps zero N

theorem eval_steps_le_depth (t : Tree) (N : Nat) : evalSteps t N ≤ depth t := by
  induction t with
  | leaf out => simp [evalSteps, depth]
  | query bit zero one ihz iho =>
      cases hb : N.testBit bit <;> simp [evalSteps, depth, hb] <;> omega

theorem eval_mem_leaves (t : Tree) (N : Nat) : eval t N ∈ leaves t := by
  induction t with
  | leaf out => simp [eval, leaves]
  | query bit zero one ihz iho =>
      cases hb : N.testBit bit <;> simp [eval, leaves, hb, ihz, iho]

theorem correct_outputs_subset (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hc : Correct t samples) : samples.map Prod.snd ⊆ leaves t := by
  intro out hout
  obtain ⟨sample, hsample, he⟩ := List.mem_map.mp hout
  have hv : eval t sample.1 = sample.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hc) sample hsample)
  rw [← he, ← hv]
  exact eval_mem_leaves t sample.1

theorem outputs_le_leaves (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hc : Correct t samples) (hn : (samples.map Prod.snd).Nodup) :
    samples.length ≤ (leaves t).length := by
  have h := hn.length_le_of_subset (correct_outputs_subset t samples hc)
  simpa using h

theorem leaf_count_eq_nodes_add_one (t : Tree) : (leaves t).length = nodes t + 1 := by
  induction t with
  | leaf out => rfl
  | query bit zero one ihz iho => simp [leaves, nodes, ihz, iho]; omega

theorem leaves_le_two_pow_depth (t : Tree) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | leaf out => simp [leaves, depth]
  | query bit zero one ihz iho =>
      have hz := Nat.pow_le_pow_of_le (show 1 < 2 by decide)
        (Nat.le_max_left (depth zero) (depth one))
      have ho := Nat.pow_le_pow_of_le (show 1 < 2 by decide)
        (Nat.le_max_right (depth zero) (depth one))
      have hsum : (leaves zero).length + (leaves one).length ≤
          2 * 2 ^ max (depth zero) (depth one) := by omega
      simpa [leaves, depth, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm] using hsum

/-- Every correct finite tree needs enough leaves for the distinct outputs. -/
theorem nodes_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup) :
    samples.length ≤ nodes t + 1 := by
  have h := outputs_le_leaves t samples hcorrect hnodup
  simpa [leaf_count_eq_nodes_add_one] using h

/-- If a table has more than 2^k different outputs, every correct adaptive
bit-query tree has depth greater than k. -/
theorem depth_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup)
    (k : Nat) (hcount : 2 ^ k < samples.length) : k < depth t := by
  have h1 := outputs_le_leaves t samples hcorrect hnodup
  have h2 := leaves_le_two_pow_depth t
  apply Classical.byContradiction
  intro h
  have hd : depth t ≤ k := by omega
  have hp := Nat.pow_le_pow_of_le (show 1 < 2 by decide) hd
  omega

/-- Cut off branches after k queries; reached leaves retain their outputs. -/
def truncate : Nat → Tree → Tree
  | _, .leaf out => .leaf out
  | 0, .query _ _ _ => .leaf (0, 0)
  | k + 1, .query bit zero one => .query bit (truncate k zero) (truncate k one)

theorem truncate_depth_le (k : Nat) (t : Tree) : depth (truncate k t) ≤ k := by
  induction k generalizing t with
  | zero => cases t <;> simp [truncate, depth]
  | succ k ih =>
      cases t with
      | leaf out => simp [truncate, depth]
      | query bit zero one =>
          have hz := ih zero
          have ho := ih one
          simp only [truncate, depth]
          omega

theorem truncate_preserves_eval (t : Tree) (N k : Nat)
    (hk : evalSteps t N ≤ k) : eval (truncate k t) N = eval t N := by
  induction t generalizing k with
  | leaf out => simp [truncate, eval]
  | query bit zero one ihz iho =>
      cases k with
      | zero =>
          cases hb : N.testBit bit <;> simp [evalSteps, hb] at hk
      | succ k =>
          cases hb : N.testBit bit
          · have hz : evalSteps zero N ≤ k := by simp [evalSteps, hb] at hk; omega
            simpa [truncate, eval, hb] using ihz k hz
          · have ho : evalSteps one N ≤ k := by simp [evalSteps, hb] at hk; omega
            simpa [truncate, eval, hb] using iho k ho

/-- Some promised input actually needs more than k queries, even if a
competing tree contains unreachable deep branches. -/
theorem online_query_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup)
    (k : Nat) (hcount : 2 ^ k < samples.length) :
    ∃ sample ∈ samples, k < evalSteps t sample.1 := by
  apply Classical.byContradiction
  intro hnone
  have hbounded : ∀ sample ∈ samples, evalSteps t sample.1 ≤ k := by
    intro sample hs
    have hn : ¬ k < evalSteps t sample.1 := fun h => hnone ⟨sample, hs, h⟩
    omega
  have htruncated : Correct (truncate k t) samples := by
    apply List.all_eq_true.mpr
    intro sample hs
    apply decide_eq_true
    rw [truncate_preserves_eval t sample.1 k (hbounded sample hs)]
    exact of_decide_eq_true ((List.all_eq_true.mp hcorrect) sample hs)
  have hlower := depth_lower_bound (truncate k t) samples htruncated hnodup k hcount
  have hupper := truncate_depth_le k t
  omega

end SmallLookup
