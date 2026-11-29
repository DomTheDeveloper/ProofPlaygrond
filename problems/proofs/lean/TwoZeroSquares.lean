import RamanujanNagell.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.IntervalCases

/-!
# Positive squares with exactly two binary zeros
Binary classification: @DomTheDeveloper. The Diophantine classification is
Trygve Nagell's theorem, imported from Barinder S. Banwait's formalization.
Digits are little-endian and omit leading zeros.

Reproduction: in BarinderBanwait/ramanujan_nagell at commit
a09a05ba7cfc3b671a91bc1de8fb8576e442055d, use Lean 4.30.0 and the
committed lake-manifest.json. Run `lake build RamanujanNagell` and then
`lake env lean /path/to/TwoZeroSquares.lean`.

Related earlier work: @julianibarz, lefttosolve2/open-math-agents PR 103173,
identifies the Ramanujan–Nagell equation for odd squares with two zero bits.
-/

namespace TwoZeroSquares

private theorem allOnes (n : ℕ) (h : ((2 : ℕ).digits n).count 0 = 0) :
    n + 1 = 2 ^ ((2 : ℕ).digits n).length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hd := Nat.digits_eq_cons_digits_div (b := 2) (by decide) hn
    rw [hd] at h ⊢
    by_cases he : n % 2 = 0
    · simp [he] at h
    · have ho : n % 2 = 1 := by omega
      simp [ho] at h
      have hh := ih (n / 2) (by omega) h
      simp only [List.length_cons, pow_succ]
      omega

private theorem lowFour (s : ℕ) (hs : 16 ≤ s) :
    (2 : ℕ).digits s =
      s % 2 :: s / 2 % 2 :: s / 4 % 2 :: s / 8 % 2 :: (2 : ℕ).digits (s / 16) := by
  have h (n : ℕ) (hn : n ≠ 0) := Nat.digits_eq_cons_digits_div (b := 2) (by decide) hn
  rw [h s (by omega), h (s / 2) (by omega), Nat.div_div_eq_div_mul]
  norm_num
  rw [h (s / 4) (by omega), Nat.div_div_eq_div_mul]
  norm_num
  rw [h (s / 8) (by omega), Nat.div_div_eq_div_mul]

private theorem squareResidue (n : ℕ) :
    n^2 % 16 = 0 ∨ n^2 % 16 = 1 ∨ n^2 % 16 = 4 ∨ n^2 % 16 = 9 := by
  have hh : n^2 % 16 = (n % 16)^2 % 16 := Nat.pow_mod _ _ _
  rw [hh]
  have hb := Nat.mod_lt n (by decide : 0 < 16)
  interval_cases n % 16 <;> decide

private theorem equation (s : ℕ) (hs : 16 ≤ s)
    (hr : s % 16 = 0 ∨ s % 16 = 1 ∨ s % 16 = 4 ∨ s % 16 = 9)
    (hz : ((2 : ℕ).digits s).count 0 = 2) : ∃ k : ℕ, s + 7 = 2^k := by
  rw [lowFour s hs] at hz
  rcases hr with h | h | h | h
  all_goals
    have h0 : s % 2 = (s % 16) % 2 := by omega
    have h1 : s / 2 % 2 = (s % 16) / 2 % 2 := by omega
    have h2 : s / 4 % 2 = (s % 16) / 4 % 2 := by omega
    have h3 : s / 8 % 2 = (s % 16) / 8 % 2 := by omega
    rw [h0, h1, h2, h3, h] at hz
    norm_num [List.count_cons] at hz
  all_goals try omega
  obtain he := allOnes (s / 16) (by omega)
  refine ⟨((2 : ℕ).digits (s / 16)).length + 4, ?_⟩
  rw [pow_add, ← he]
  omega

theorem classification (n : ℕ) :
    ((2 : ℕ).digits (n^2)).count 0 = 2 ↔
      n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 11 ∨ n = 181 := by
  constructor
  · intro hz
    by_cases hn : n < 4
    · interval_cases n <;> first | decide | contradiction
    obtain ⟨k, hk⟩ := equation (n^2) (by nlinarith [Nat.le_of_not_gt hn]) (squareResidue n) hz
    have hj : (n : ℤ)^2 + 7 = 2^k := by exact_mod_cast hk
    have hh := RamanujanNagell n k hj
    simp only [Prod.mk.injEq] at hh
    omega
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem maximumWeight :
    IsGreatest {w : ℕ | ∃ n : ℕ, ((2 : ℕ).digits (n^2)).count 0 = 2 ∧
      ((2 : ℕ).digits (n^2)).count 1 = w} 13 := by
  constructor
  · exact ⟨181, by decide, by decide⟩
  · rintro w ⟨n, hn, rfl⟩
    rcases (classification n).mp hn with rfl | rfl | rfl | rfl | rfl <;> decide

theorem maximizer (n : ℕ) :
    (((2 : ℕ).digits (n^2)).count 0 = 2 ∧ ((2 : ℕ).digits (n^2)).count 1 = 13) ↔
      n = 181 := by
  constructor
  · rintro ⟨hz, hw⟩
    rcases (classification n).mp hz with rfl | rfl | rfl | rfl | rfl <;>
      revert hw <;> decide
  · rintro rfl
    decide

end TwoZeroSquares

#print axioms TwoZeroSquares.classification
#print axioms TwoZeroSquares.maximumWeight
#print axioms TwoZeroSquares.maximizer
