import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The midpoint of two distinct positive integer cubes is never the square
of a prime. Written argument and formalization by @DomTheDeveloper. -/

namespace CubeMidpoints

private theorem factors_of_prime_square {p a b : ℕ} (hp : p.Prime)
    (ha : 1 < a) (hb : 1 < b) (h : a * b = p ^ 2) : a = b := by
  have divisor {c : ℕ} (hc : 1 < c) (hd : c ∣ p ^ 2) :
      c = p ∨ c = p ^ 2 := by
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    interval_cases k <;> simp_all
  have da : a ∣ p ^ 2 := ⟨b, h.symm⟩
  have db : b ∣ p ^ 2 := ⟨a, by simpa [mul_comm] using h.symm⟩
  have la : a < p ^ 2 := h ▸ (by nlinarith : a < a * b)
  have lb : b < p ^ 2 := h ▸ (by nlinarith : b < a * b)
  rcases divisor ha da with ha' | ha' <;> rcases divisor hb db with hb' | hb' <;> omega

theorem distinct_positive_cubes {u v p : ℕ} (hu : 0 < u) (huv : u < v)
    (hp : p.Prime) : u ^ 3 + v ^ 3 ≠ 2 * p ^ 2 := by
  intro h
  have cube_mod (x : ℕ) : x ^ 3 % 2 = x % 2 := by
    rw [Nat.pow_mod]
    have hx := Nat.mod_lt x (by decide : 0 < 2)
    interval_cases k : x % 2 <;> decide
  have parity := congrArg (fun x : ℕ => x % 2) h
  change (u ^ 3 + v ^ 3) % 2 = (2 * p ^ 2) % 2 at parity
  rw [Nat.add_mod, cube_mod, cube_mod, Nat.mul_mod_right] at parity
  let d := (v - u) / 2
  have hv : v = u + 2 * d := by dsimp [d]; omega
  let a := u + d
  have hd : 0 < d := by omega
  have ha : 1 < a := by dsimp [a]; omega
  have hp2 : a * (a ^ 2 + 3 * d ^ 2) = p ^ 2 := by
    dsimp [a]
    rw [hv] at h
    nlinarith only [h]
  have hlt : a < a ^ 2 + 3 * d ^ 2 := by nlinarith
  have heq := factors_of_prime_square hp ha (by omega) hp2
  omega

end CubeMidpoints
