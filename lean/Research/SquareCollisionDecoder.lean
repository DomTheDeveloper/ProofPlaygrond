import Research.SquareCollisionCount
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Exact square-collision evaluation and ordered recovery

By Dom the Developer.

The domain consists of products of distinct odd primes. Both the reference
evaluator and the decoding operations are ordinary functions on naturals.
The evaluator uses the least factor, whose cost must be charged.
-/

namespace Research.SquareCollisionCount

/-- Executable reference evaluator on the promised semiprime domain. -/
def evaluateSemiprime (n : Nat) : Nat :=
  let q := n.minFac
  (2*q-1) * (2*(n/q)-1)

/-- Sum recovered from the exact ordered square-collision count. -/
def factorSum (n c : Nat) : Nat := (4*n+1-c)/2

/-- Ordered roots of X²-sX+n. The first output is the smaller root. -/
def decodeSum (n s : Nat) : Nat × Nat :=
  let gap := Nat.sqrt (s*s-4*n)
  ((s-gap)/2, (s+gap)/2)

def decodeCount (n c : Nat) : Nat × Nat := decodeSum n (factorSum n c)

theorem evaluateSemiprime_correct {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hqp : q < p) :
    evaluateSemiprime (p*q) = count (p*q) := by
  have qle : (p*q).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (Nat.dvd_mul_left q p)
  have hmin : (p*q).minFac.Prime := Nat.minFac_prime (by
    have h₂ := Nat.mul_le_mul hp.two_le hq.two_le
    omega)
  have hd := hmin.dvd_mul.mp (Nat.minFac_dvd (p*q))
  have h : (p*q).minFac = q := by
    rcases hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hmin hp).mp h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hmin hq).mp h
  rw [evaluateSemiprime, h, Nat.mul_div_cancel _ hq.pos,
    count_distinct_odd_primes hp hq hop hoq (by omega), Nat.mul_comm (2*q-1)]

theorem factorSum_correct {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    factorSum (p*q) (count (p*q)) = p+q := by
  have h := count_plus_twice_sum hp hq hop hoq hne
  unfold factorSum
  omega

theorem decodeSum_correct {p q : Nat} (hqp : q ≤ p) :
    decodeSum (p*q) (p+q) = (q,p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  have h : (q+d+q)*(q+d+q) = 4*((q+d)*q)+d*d := by ring
  unfold decodeSum
  rw [h, Nat.add_sub_cancel_left, Nat.sqrt_eq]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem decodeCount_correct {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hqp : q < p) :
    decodeCount (p*q) (count (p*q)) = (q,p) := by
  rw [decodeCount, factorSum_correct hp hq hop hoq (by omega)]
  exact decodeSum_correct hqp.le

/-- All three low bits of the count are directly available from the modulus. -/
theorem count_mod_eight {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    count (p*q) % 8 = (2*(p*q)-1) % 8 := by
  have h := count_plus_twice_sum hp hq hop hoq hne
  obtain ⟨a,ha⟩ := hop
  obtain ⟨b,hb⟩ := hoq
  have e : 4*(p*q)+2 = 2*(p*q) + 2*(p+q) + 8*(a*b) := by rw [ha,hb]; ring
  have pos := Nat.mul_pos hp.pos hq.pos
  omega

/-- Discarding these three bits preserves the whole count on this domain. -/
theorem count_from_upper_bits {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    8*(count (p*q)/8) + (2*(p*q)-1)%8 = count (p*q) := by
  rw [← count_mod_eight hp hq hop hoq hne]
  omega

/-- When the modulus is 3 modulo 4, the same formula supplies a fourth bit. -/
theorem count_mod_sixteen_of_three_mod_four {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hn : (p*q)%4 = 3) : count (p*q)%16 = (2*(p*q)-1)%16 := by
  have h := count_plus_twice_sum hp hq hop hoq hne
  obtain ⟨a,ha⟩ := hop
  obtain ⟨b,hb⟩ := hoq
  have e : 4*(p*q)+2 = 2*(p*q) + 2*(p+q) + 8*(a*b) := by rw [ha,hb]; ring
  have prod : p*q = 4*(a*b)+2*(a+b)+1 := by rw [ha,hb]; ring
  have even : a%2 = 0 ∨ b%2 = 0 := by omega
  have hab : (a*b)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases even with h | h <;> simp [h]
  have pos := Nat.mul_pos hp.pos hq.pos
  omega

/-- No function of n modulo 32 supplies all four lowest bits in general. -/
theorem mod32_pair_obstruction (f : Nat → Nat) :
    f (65%32) ≠ count 65%16 ∨ f (33%32) ≠ count 33%16 := by
  have a : count 65 = 225 := count_distinct_odd_primes (p := 13) (q := 5)
    (by decide) (by decide) ⟨6,rfl⟩ ⟨2,rfl⟩ (by decide)
  have b : count 33 = 105 := count_distinct_odd_primes (p := 11) (q := 3)
    (by decide) (by decide) ⟨5,rfl⟩ ⟨1,rfl⟩ (by decide)
  rw [a,b]
  change f 1 ≠ 1 ∨ f 1 ≠ 9
  omega

/-- If the modulus is 2 modulo 3, the count is divisible by 3. -/
theorem count_mod_three_of_two {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hn : (p*q)%3 = 2) : count (p*q)%3 = 0 := by
  have h := Nat.mul_mod p q 3
  rw [hn] at h
  have h₁ : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  have h₂ : q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 := by omega
  have one : p%3 = 2 ∨ q%3 = 2 := by
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
      rw [h₁, h₂] at h ⊢ <;> revert h <;> decide
  rw [count_distinct_odd_primes hp hq hop hoq hne, Nat.mul_mod]
  rcases one with hh | hh
  · have z : (2*p-1)%3 = 0 := by omega
    simp [z]
  · have z : (2*q-1)%3 = 0 := by omega
    simp [z]

/-- For a modulus 2 modulo 3, the public residue gives the count modulo 24. -/
theorem count_mod_twenty_four {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hn : (p*q)%3 = 2) : count (p*q)%24 = (2*(p*q)-1)%24 := by
  have h₃ := count_mod_three_of_two hp hq hop hoq hne hn
  have h₈ := count_mod_eight hp hq hop hoq hne
  omega

/-- For a modulus 11 modulo 12, the public residue gives the count modulo 48. -/
theorem count_mod_forty_eight {p q : Nat} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hn : (p*q)%12 = 11) : count (p*q)%48 = (2*(p*q)-1)%48 := by
  have h₃ := count_mod_three_of_two hp hq hop hoq hne (by omega)
  have h₁₆ := count_mod_sixteen_of_three_mod_four hp hq hop hoq hne (by omega)
  omega

end Research.SquareCollisionCount
