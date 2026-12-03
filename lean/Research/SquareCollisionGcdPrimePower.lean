import Research.SquareCollisionGcd
import Mathlib.Data.Nat.Totient

/-! # Divisor grouping and arbitrary prime powers for the gcd sum -/

namespace Research.SquareCollisionCount

/-- Group the gcd rows by their common divisor of the modulus. -/
theorem gcdSum_divisor_sum (n : ℕ) :
    gcdSum n = ∑ d ∈ n.divisors, d * (n / d).totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gcdSum]
  unfold gcdSum
  simp_rw [Nat.gcd_comm _ n]
  have h : ∀ i ∈ Finset.range n, n.gcd i ∈ n.divisors :=
    fun i _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn⟩
  have grouped := Finset.sum_fiberwise_of_maps_to' h id
  simp only [id_eq] at grouped
  rw [← grouped]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd), Nat.mul_comm]

/-- Closed form of the gcd sum at a positive power of any prime. -/
theorem gcdSum_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gcdSum (p^(k+1)) = p^(k+1) + (k+1) * (p^k * (p-1)) := by
  rw [gcdSum_divisor_sum, Nat.divisors_prime_pow hp,
    Finset.sum_map, Finset.sum_range_succ]
  simp only [Function.Embedding.coeFn_mk]
  have summands (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      p^i * (p^(k+1) / p^i).totient = p^k * (p-1) := by
    have h := Finset.mem_range.mp hi
    rw [Nat.pow_div (by omega) hp.pos, Nat.totient_prime_pow hp (by omega),
      ← Nat.mul_assoc, ← pow_add, show i + (k + 1 - i - 1) = k by omega]
  rw [Finset.sum_congr rfl summands, Nat.div_self (pow_pos hp.pos _)]
  simp [Nat.add_comm]

end Research.SquareCollisionCount
