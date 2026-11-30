module

public import Mathlib.Tactic.Linarith

/-! Exact coefficient-norm SVP for the kernel of evaluation at 8 modulo 97
in eight negacyclic coordinates. Low-energy enumeration uses kernel reduction. -/
@[expose] public section

namespace LatticeSupport.SplitPrime

def energy : List ℤ → ℕ
  | [] => 0
  | a :: xs => a.natAbs^2 + energy xs

def evaluate : List ℤ → ℤ
  | [] => 0
  | a :: xs => a + 8 * evaluate xs

/-- Signed ternary words with at most k nonzero coordinates. -/
def ball : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | n+1, k =>
    ((ball n k).map (0 :: ·)) ++
      (if k = 0 then [] else
        ((ball n (k-1)).map (1 :: ·)) ++ ((ball n (k-1)).map ((-1) :: ·)))

theorem complete_through_three (xs : List ℤ) (k : ℕ) (hk : k ≤ 3)
    (he : energy xs ≤ k) : xs ∈ ball xs.length k := by
  induction xs generalizing k with
  | nil => simp [ball]
  | cons a xs ih =>
    change a.natAbs^2 + energy xs ≤ k at he
    have hm : a.natAbs ≤ 1 := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h]
    have casesA : a = 0 ∨ a = 1 ∨ a = -1 := by omega
    rcases casesA with h | h | h <;> subst a
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, ih k hk (by simpa using he), rfl⟩)
    · simp at he
      have hpos : k ≠ 0 := by omega
      simp [ball, hpos, ih (k-1) (by omega) (by omega)]
    · simp at he
      have hpos : k ≠ 0 := by omega
      simp [ball, hpos, ih (k-1) (by omega) (by omega)]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private theorem short_check :
    (ball 8 3).all (fun v => decide (energy v = 0 ∨ evaluate v % 97 ≠ 0)) = true := by
  decide

theorem minimum_lower (xs : List ℤ) (dim : xs.length = 8)
    (nonzero : 0 < energy xs) (mem : evaluate xs % 97 = 0) : 4 ≤ energy xs := by
  by_contra! h
  have hx := complete_through_three xs 3 (by decide) (by omega)
  rw [dim] at hx
  have ok := List.all_eq_true.mp short_check xs hx
  simp [nonzero.ne', mem] at ok

def witness : List ℤ := [-1,-1,0,1,0,1,0,0]

theorem minimum_attained :
    witness.length = 8 ∧ evaluate witness % 97 = 0 ∧ energy witness = 4 := by decide

theorem negacyclic_relation : (8^8 + 1 : ℤ) % 97 = 0 := by decide

end LatticeSupport.SplitPrime
