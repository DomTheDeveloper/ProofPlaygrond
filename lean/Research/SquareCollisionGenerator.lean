import Research.SquareCollisionDecoder

/-!
# Square-collision counts for the original RSA Challenge generator

By Dom the Developer.

The original decimal challenge generator chose each prime to be 2 modulo 3.
These statements use that extra hypothesis explicitly.
-/
namespace Research.SquareCollisionCount

theorem nine_dvd_count_of_generator {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hne : p ≠ q)
    (pm : p % 3 = 2) (qm : q % 3 = 2) : 9 ∣ count (p*q) := by
  rw [count_distinct_odd_primes hp hq op oq hne]
  have pd : 3 ∣ (2*p-1) := by omega
  have qd : 3 ∣ (2*q-1) := by omega
  exact Nat.mul_dvd_mul pd qd

theorem count_mod_seventy_two_of_generator {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q) (hne : p ≠ q)
    (pm : p % 3 = 2) (qm : q % 3 = 2) :
    count (p*q) % 72 = 9*((2*(p*q)-1)%8) := by
  have h := nine_dvd_count_of_generator hp hq op oq hne pm qm
  have h₈ := count_mod_eight hp hq op oq hne
  omega

end Research.SquareCollisionCount
