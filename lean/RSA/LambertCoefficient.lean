import Std

/-!
# Large coefficients in a truncated Lambert series

By Dom the Developer. Source: Round XIII coefficient obstruction.
-/

namespace RSA.LambertCoefficient

/-- Coefficient of degree j in the Lambert series truncated after d=m. -/
def partialDivisorSum : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, j => partialDivisorSum m j + (if m+1 ∣ j then m+1 else 0)

theorem one_contributes (n j : Nat) : 1 ≤ partialDivisorSum (n+1) j := by
  induction n with
  | zero => simp [partialDivisorSum]
  | succ n ih =>
    change 1 ≤ partialDivisorSum (n+1) j + _
    omega

/-- One common multiple of m and m-1 in [N,2N) yields three distinct
summands 1, m-1, m. The assumption m≥3 excludes their coincidences. -/
theorem exists_large_coefficient (m N : Nat) (hm : 3 ≤ m) (hN : m*m ≤ N) :
    ∃ j, N ≤ j ∧ j < 2*N ∧ 2*m ≤ partialDivisorSum m j := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+3 := ⟨m-3, by omega⟩
  let L := (r+3)*(r+2)
  have pos : 0 < L := Nat.mul_pos (by omega) (by omega)
  have short : L < N := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (show r+2 < r+3 by omega) (show 0 < r+3 by omega)) hN
  let j := L*(N/L+1)
  have hj : j = L*(N/L)+L := by simp [j, Nat.mul_add]
  have rem := Nat.mod_lt N pos
  have div := Nat.mod_add_div N L
  have dvd : L ∣ j := ⟨N/L+1, rfl⟩
  have h₃ : r+3 ∣ j := Nat.dvd_trans (Nat.dvd_mul_right _ _) dvd
  have h₂ : r+2 ∣ j := Nat.dvd_trans (Nat.dvd_mul_left _ _) dvd
  refine ⟨j, by omega, by omega, ?_⟩
  have sum : partialDivisorSum (r+3) j = partialDivisorSum (r+1) j + (r+2) + (r+3) := by
    change (_ + (if r+2 ∣ j then r+2 else 0)) + (if r+3 ∣ j then r+3 else 0) = _
    rw [ite_eq_left h₂, ite_eq_left h₃]
  have := one_contributes r j
  omega

/-- A tail with constant coefficient m misses at least one coefficient by m. -/
theorem constant_tail_barrier (m N : Nat) (hm : 3 ≤ m) (hN : m*m ≤ N)
    (f : Nat → Nat) (tail : ∀ j, N ≤ j → f j = m) :
    ∃ j, N ≤ j ∧ j < 2*N ∧ m ≤ partialDivisorSum m j - f j := by
  obtain ⟨j,lo,hi,large⟩ := exists_large_coefficient m N hm hN
  refine ⟨j,lo,hi,?_⟩
  rw [tail j lo]
  omega

end RSA.LambertCoefficient
