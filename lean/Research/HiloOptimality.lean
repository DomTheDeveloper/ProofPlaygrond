import Research.Hilo

/-!
# Optimality of Hilo's comparison count

By Dom the Developer.

Each internal node asks a single yes/no question about the hidden target.
Its predicate can depend on every earlier answer through its location in the
tree. Each leaf returns a fixed natural number. The lower bound counts calls
on actual targets, including for trees with unreachable branches.
-/

namespace Research.Hilo

inductive QueryTree where
  | answer (value : Nat)
  | ask (question : Nat → Bool) (yes no : QueryTree)

namespace QueryTree

/-- Output and number of calls on this target's actual execution. -/
def run : QueryTree → Nat → Nat × Nat
  | .answer value, _ => (value, 0)
  | .ask question yes no, target =>
      let child := if question target then yes.run target else no.run target
      (child.1, child.2 + 1)

/-- All leaf labels reachable in at most the supplied number of calls,
allowing arbitrary Boolean replies. Labels can occur several times. -/
def outputs : Nat → QueryTree → List Nat
  | _, .answer value => [value]
  | 0, .ask .. => []
  | d + 1, .ask _ yes no => outputs d yes ++ outputs d no

theorem outputs_length_le (d : Nat) (t : QueryTree) :
    (outputs d t).length ≤ 2 ^ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [outputs]
  | succ d ih =>
    cases t with
    | answer value =>
      have pos : 0 < 2 ^ (d + 1) := Nat.pow_pos (by decide)
      simp only [outputs, List.length_cons, List.length_nil]
      omega
    | ask question yes no =>
      have hyes := ih yes
      have hno := ih no
      simp only [outputs, List.length_append, Nat.pow_succ]
      omega

theorem mem_outputs_of_cost_le (d : Nat) (t : QueryTree) (x : Nat)
    (h : (t.run x).2 ≤ d) : (t.run x).1 ∈ outputs d t := by
  induction d generalizing t with
  | zero =>
    cases t with
    | answer => simp [run, outputs]
    | ask q yes no => simp [run] at h
  | succ d ih =>
    cases t with
    | answer => simp [run, outputs]
    | ask q yes no =>
      cases hq : q x <;> simp [run, hq, outputs] at h ⊢
      · exact Or.inr (ih no h)
      · exact Or.inl (ih yes h)

private theorem distinct_length_le (xs ys : List Nat) (distinct : xs.Nodup)
    (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have hx := covered x (by simp)
    have rem := ih (ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (covered y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at rem
    have positive := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- Any correctly decoded list of distinct targets using at most d calls per
target has at most 2^d entries. -/
theorem capacity (t : QueryTree) (targets : List Nat) (d : Nat)
    (distinct : targets.Nodup)
    (correct : ∀ x ∈ targets, (t.run x).1 = x)
    (budget : ∀ x ∈ targets, (t.run x).2 ≤ d) :
    targets.length ≤ 2 ^ d := by
  apply Nat.le_trans (distinct_length_le targets (outputs d t) distinct ?_)
    (outputs_length_le d t)
  intro x hx
  simpa only [correct x hx] using mem_outputs_of_cost_le d t x (budget x hx)

/-- At least one actual target in a dyadic interval requires b calls. -/
theorem dyadic_lower_bound (t : QueryTree) (low b : Nat)
    (correct : ∀ x, low ≤ x → x < low + 2 ^ b → (t.run x).1 = x) :
    ∃ x, low ≤ x ∧ x < low + 2 ^ b ∧ b ≤ (t.run x).2 := by
  cases b with
  | zero => exact ⟨low, by omega, by simp, by omega⟩
  | succ b =>
    let xs := List.range' low (2 ^ (b + 1))
    have bounds {x : Nat} (hx : x ∈ xs) : low ≤ x ∧ x < low + 2 ^ (b + 1) := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul]
      omega
    apply Classical.byContradiction
    intro h
    have bound := capacity t xs b (List.nodup_range') (fun x hx =>
      correct x (bounds hx).1 (bounds hx).2) (fun x hx => by
        have hcost : ¬ b + 1 ≤ (t.run x).2 := fun hc => h ⟨x, (bounds hx).1, (bounds hx).2, hc⟩
        omega)
    simp only [xs, List.length_range'] at bound
    exact (Nat.not_succ_le_self b) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound)

end QueryTree

/-- Hilo attains the uniform lower bound on comparisons. The upper bound
uses an exact threshold oracle and makes no assumption about its bit cost. -/
theorem optimal_query_count (t : QueryTree) (low b : Nat)
    (correct : ∀ x, low ≤ x → x < low + 2 ^ b → (t.run x).1 = x) :
    (∃ x, low ≤ x ∧ x < low + 2 ^ b ∧ b ≤ (t.run x).2) ∧
    (∀ x, low ≤ x → x < low + 2 ^ b →
      (search (fun m => decide (m ≤ x)) b low).1 = x ∧
      (search (fun m => decide (m ≤ x)) b low).2.length = b) := by
  refine ⟨t.dyadic_lower_bound low b correct, ?_⟩
  intro x hlow hhigh
  exact correct_with_exact_query_count _ x (by simp) b low hlow hhigh

end Research.Hilo
