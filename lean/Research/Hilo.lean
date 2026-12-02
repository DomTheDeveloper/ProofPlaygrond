import Std

/-!
# Hilo: exact interval recovery and the oracle cost boundary

Author: Dom the Developer

The fixed-length search generalizes the earlier `recoverBits_spec` in
`problems/rsa/lean/projects/query-budgets/AbundanceDirection.lean` to an
explicit query trace. The oracle is an input. Its efficient implementation
from N is a separate obligation; a short query trace does not discharge it.
-/

namespace Research.Hilo

/-- Result and ordered list of the threshold queries actually made. -/
def search (test : Nat → Bool) : Nat → Nat → Nat × List Nat
  | 0, low => (low, [])
  | j + 1, low =>
      let mid := low + 2 ^ j
      let child := search test j (if test mid then mid else low)
      (child.1, mid :: child.2)

theorem exact_queries (test : Nat → Bool) (b low : Nat) :
    (search test b low).2.length = b := by
  induction b generalizing low with
  | zero => rfl
  | succ j ih => simp [search, ih]

theorem search_correct (test : Nat → Bool) (target : Nat)
    (spec : ∀ threshold, test threshold = true ↔ threshold ≤ target)
    (b low : Nat) (lo : low ≤ target) (hi : target < low + 2 ^ b) :
    (search test b low).1 = target := by
  induction b generalizing low with
  | zero => simp only [Nat.pow_zero] at hi; simp only [search]; omega
  | succ j ih =>
      have split : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
      rw [split] at hi
      simp only [search]
      by_cases h : low + 2 ^ j ≤ target
      · rw [ite_eq_left ((spec _).mpr h)]
        exact ih _ h (by omega)
      · rw [ite_eq_right (fun ht => h ((spec _).mp ht))]
        exact ih _ lo (by omega)

theorem correct_with_exact_query_count (test : Nat → Bool) (target : Nat)
    (spec : ∀ threshold, test threshold = true ↔ threshold ≤ target)
    (b low : Nat) (lo : low ≤ target) (hi : target < low + 2 ^ b) :
    (search test b low).1 = target ∧ (search test b low).2.length = b :=
  ⟨search_correct test target spec b low lo hi, exact_queries test b low⟩

/-- A charge ledger for oracle calls only, excluding arithmetic overhead. -/
def queryCharge (cost : Nat → Nat) (trace : List Nat) : Nat :=
  (trace.map cost).sum

theorem query_charge_bound (cost : Nat → Nat) (C : Nat)
    (bound : ∀ threshold, cost threshold ≤ C) (trace : List Nat) :
    queryCharge cost trace ≤ trace.length * C := by
  induction trace with
  | nil => simp [queryCharge]
  | cons t ts ih =>
      simp only [queryCharge, List.map_cons, List.sum_cons, List.length_cons] at *
      have ht := bound t
      rw [Nat.add_mul]
      omega

theorem search_query_charge_bound (test : Nat → Bool) (cost : Nat → Nat)
    (b low C : Nat) (bound : ∀ threshold, cost threshold ≤ C) :
    queryCharge cost (search test b low).2 ≤ b * C := by
  have h := query_charge_bound cost C bound (search test b low).2
  simpa only [exact_queries] using h

/-- Linear query count is not a theorem that oracle calls have constant bit cost. -/
theorem zero_width (test : Nat → Bool) (low : Nat) :
    search test 0 low = (low, []) := rfl

end Research.Hilo
