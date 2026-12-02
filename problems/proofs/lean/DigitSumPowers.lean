import Std

/-! OEIS A038178 by Felice Russo classifies the fixed points of Alexandre
Wajnberg’s A113009. Ulrich Schimke gave the completeness argument.
Explicit bounds and Lean formalization by Dominic Aziz Dabish (@DomTheDeveloper), with Codex. -/
namespace DigitSumPowers

/-- Decimal length and digit sum, counting zero as one digit. -/
def digits (n : Nat) : Nat × Nat :=
  if n < 10 then (1, n)
  else ((digits (n / 10)).1 + 1, (digits (n / 10)).2 + n % 10)
termination_by n
decreasing_by all_goals omega

def term (n : Nat) : Nat := (digits n).2 ^ (digits n).1

private theorem bounds (n : Nat) :
    0 < (digits n).1 ∧ n < 10 ^ (digits n).1 ∧
      (0 < n → 10 ^ ((digits n).1 - 1) ≤ n) := by
  rw [digits.eq_def]
  split
  next h => simp; omega
  next h =>
    obtain ⟨hd, hi, hlo⟩ := bounds (n / 10)
    have low := hlo (by omega)
    have hp : 10 ^ (digits (n / 10)).1 =
        10 ^ ((digits (n / 10)).1 - 1) * 10 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    constructor
    · omega
    constructor
    · rw [Nat.pow_succ]; omega
    · simp only [Nat.add_sub_cancel]
      omega
termination_by n
decreasing_by omega

private theorem gap (k : Nat) : 9 ^ (22+k) < 10 ^ (21+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.pow_succ, Nat.pow_succ]
    omega

private theorem finiteCheck :
    ∀ (s : Fin 10) (d : Fin 22), let n := s.val ^ d.val
      (digits n).1 = d.val → (digits n).2 = s.val →
      n ≤ 9 ∨ n = 81 ∨ n = 512 ∨ n = 2401 := by decide +kernel

/-- The fixed points, with no restriction on the number of digits. -/
theorem fixed_iff (n : Nat) :
    term n = n ↔ n ≤ 9 ∨ n = 81 ∨ n = 512 ∨ n = 2401 := by
  constructor
  · intro h
    change (digits n).2 ^ (digits n).1 = n at h
    by_cases hn : n = 0
    · omega
    obtain ⟨hd, hi, hlo⟩ := bounds n
    have low := hlo (by omega)
    have hs : (digits n).2 < 10 := by
      by_cases hsmall : (digits n).2 < 10
      · exact hsmall
      have hlarge : 10 ≤ (digits n).2 := by omega
      have := Nat.pow_le_pow_left hlarge (digits n).1
      omega
    have hl : (digits n).1 < 22 := by
      by_cases hsmall : (digits n).1 < 22
      · exact hsmall
      let k := (digits n).1 - 22
      have he : (digits n).1 = 22 + k := by dsimp [k]; omega
      have he' : (digits n).1 - 1 = 21 + k := by omega
      have upper := Nat.pow_le_pow_left (show (digits n).2 ≤ 9 by omega) (digits n).1
      rw [he'] at low
      have hg := gap k
      rw [← he] at hg
      omega
    have check := finiteCheck ⟨_, hs⟩ ⟨_, hl⟩
    simpa only [h] using (check (by rw [h]) (by rw [h]))
  · intro h
    rcases h with h | rfl | rfl | rfl
    · have single : ∀ v : Fin 10, term v.val = v.val := by decide +kernel
      exact single ⟨n, by omega⟩
    all_goals decide +kernel

#print axioms fixed_iff
end DigitSumPowers
