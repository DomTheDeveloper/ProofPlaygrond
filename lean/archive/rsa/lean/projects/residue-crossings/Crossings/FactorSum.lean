module

public import Crossings.SumSquares

/-!
# The sum-of-two-squares bit and the factor sum modulo eight

For odd factors, their sum modulo four is determined by their product.
Modulo eight, the correction is four exactly when both factors are three
modulo four. For distinct odd primes whose product is one modulo four,
the sum-of-two-squares predicate decides which of the two sum residues occurs.

The general modulo-eight formula below adds four instead of subtracting four;
these are equal modulo eight. This avoids truncated natural subtraction.
-/

@[expose] public section

namespace Crossings

/-- The last two binary bits of the factor sum follow from the odd product. -/
theorem odd_factor_sum_mod_four {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    (p + q) % 4 = (p * q + 1) % 4 := by
  have hp4 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp)
  have hq4 := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq)
  rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;>
    norm_num [Nat.add_mod, Nat.mul_mod, hp4, hq4]

/-- Equivalently S = N+1-4δ modulo eight, where δ is one exactly when
both odd factors are three modulo four. Adding four avoids Nat subtraction. -/
theorem odd_factor_sum_mod_eight {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    (p + q) % 8 =
      (p * q + 1 + if p % 4 = 3 ∧ q % 4 = 3 then 4 else 0) % 8 := by
  have hp2 := Nat.odd_iff.mp hp
  have hq2 := Nat.odd_iff.mp hq
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have hp4 : p % 4 = (p % 8) % 4 :=
    (Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)).symm
  have hq4 : q % 4 = (q % 8) % 4 :=
    (Nat.mod_mod_of_dvd q (by decide : 4 ∣ 8)).symm
  rcases hp8 with hp8 | hp8 | hp8 | hp8 <;>
    rcases hq8 with hq8 | hq8 | hq8 | hq8 <;>
    norm_num [Nat.add_mod, Nat.mul_mod, hp4, hq4, hp8, hq8]

/-- Under the semiprime promise the exceptional correction is exactly
the conjunction N = 1 modulo four and failure to be a sum of two squares. -/
theorem semiprime_three_three_iff_obstruction {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    (p % 4 = 3 ∧ q % 4 = 3) ↔
      (p * q) % 4 = 1 ∧ ¬ SumTwoSquares (p * q) := by
  rw [semiprime_sum_two_squares_iff hp hq hne hp2 hq2]
  have hp4 := Nat.odd_mod_four_iff.mp (hp.eq_two_or_odd.resolve_left hp2)
  have hq4 := Nat.odd_mod_four_iff.mp (hq.eq_two_or_odd.resolve_left hq2)
  rcases hp4 with hp4 | hp4 <;> rcases hq4 with hq4 | hq4 <;>
    norm_num [Nat.mul_mod, hp4, hq4]

/-- For N = 1 modulo four, the sum-of-two-squares bit is exactly the
choice S = N+1 modulo eight. This is an arithmetic equivalence, not a
polynomial-time procedure for obtaining either unknown side. -/
theorem semiprime_sum_two_squares_iff_factor_sum_mod_eight {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hN : (p * q) % 4 = 1) :
    SumTwoSquares (p * q) ↔ (p + q) % 8 = (p * q + 1) % 8 := by
  have hop : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have hoq : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
  have h8 := odd_factor_sum_mod_eight hop hoq
  have hc := semiprime_three_three_iff_obstruction hp hq hne hp2 hq2
  by_cases hs : SumTwoSquares (p * q)
  · have hn : ¬ (p % 4 = 3 ∧ q % 4 = 3) := fun h => (hc.mp h).2 hs
    simp only [hn, ite_false, Nat.add_zero] at h8
    exact ⟨fun _ => h8, fun _ => hs⟩
  · have hy := hc.mpr ⟨hN, hs⟩
    simp only [hy, and_self, ite_true] at h8
    constructor
    · intro h
      exact (hs h).elim
    · intro h
      exfalso
      omega

/-- The complementary bit gives S = N-3 modulo eight. Natural subtraction
is safe here: the prime hypotheses imply N is at least four. -/
theorem semiprime_not_sum_two_squares_iff_factor_sum_mod_eight {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hN : (p * q) % 4 = 1) :
    ¬ SumTwoSquares (p * q) ↔ (p + q) % 8 = (p * q - 3) % 8 := by
  have hop : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  have hoq : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
  have h8 := odd_factor_sum_mod_eight hop hoq
  have hc := semiprime_three_three_iff_obstruction hp hq hne hp2 hq2
  have hge : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  by_cases hs : SumTwoSquares (p * q)
  · have hn : ¬ (p % 4 = 3 ∧ q % 4 = 3) := fun h => (hc.mp h).2 hs
    simp only [hn, ite_false, Nat.add_zero] at h8
    constructor
    · intro h
      exact (h hs).elim
    · intro h
      exfalso
      omega
  · have hy := hc.mpr ⟨hN, hs⟩
    simp only [hy, and_self, ite_true] at h8
    exact ⟨fun _ => by omega, fun _ => hs⟩

end Crossings
