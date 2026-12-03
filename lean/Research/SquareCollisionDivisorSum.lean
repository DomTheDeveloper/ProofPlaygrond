import Research.SquareCollisionGcdPrimePower

/-! # Divisor grouping and odd prime powers for the square-collision count -/

namespace Research.SquareCollisionCount

/-- Group the gcd rows by their common divisor of the modulus. -/
theorem count_eq_divisor_sum (n : ℕ) [NeZero n] (hn : Odd n) :
    count n = ∑ d ∈ n.divisors, d * (n / d).totient := by
  rw [count_eq_gcdSum n hn, gcdSum_divisor_sum]

/-- Closed form at any positive power of an odd prime. -/
theorem count_odd_prime_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ)
    [NeZero (p^(k+1))] :
    count (p^(k+1)) = p^(k+1) + (k+1) * (p^k * (p-1)) := by
  rw [count_eq_gcdSum _ ho.pow, gcdSum_prime_power hp]

end Research.SquareCollisionCount
