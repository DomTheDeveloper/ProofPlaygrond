import Research.SquareCollisionDivisorSum
import Research.SquareCollisionEven

/-! # Collision counts from the prime factorization of any positive modulus -/

namespace Research.SquareCollisionCount

/-- Compute the modulus factorization and multiply the local counts. -/
def factorProduct (n : ℕ) : ℕ :=
  n.factorization.prod fun p e =>
    if p = 2 then e * p^e else p^e + e * (p^(e-1) * (p-1))

private def extendedCount (n : ℕ) : ℕ := if h : n = 0 then 0 else
  letI := NeZero.mk h
  count n

private theorem extendedCount_pos (n : ℕ) [NeZero n] : extendedCount n = count n := by
  simp [extendedCount, NeZero.ne n]

private theorem extendedCount_mul (m n : ℕ) (h : m.Coprime n) :
    extendedCount (m*n) = extendedCount m * extendedCount n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [extendedCount]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [extendedCount]
  let := NeZero.mk hm
  let := NeZero.mk hn
  simpa only [extendedCount_pos] using count_mul h

/-- The factor-product evaluator is exact for every positive modulus. -/
theorem count_eq_factorProduct_all (n : ℕ) [NeZero n] : count n = factorProduct n := by
  have one : extendedCount 1 = 1 := by decide
  rw [← extendedCount_pos, Nat.multiplicative_factorization extendedCount extendedCount_mul one (NeZero.ne n)]
  apply Finsupp.prod_congr
  intro p hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  have he := Finsupp.mem_support_iff.mp hmem
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [hk]
  let := NeZero.mk (pow_ne_zero (k+1) hp.ne_zero)
  by_cases h2 : p = 2
  · subst p
    simpa [extendedCount_pos] using count_two_pow k
  · simpa [extendedCount_pos, h2] using count_odd_prime_power hp (hp.odd_of_ne_two h2) k

/-- Specialization of the factor-product formula to the odd-modulus collision identity. -/
theorem count_eq_factorProduct (n : ℕ) [NeZero n] (_hn : Odd n) : count n = factorProduct n :=
  count_eq_factorProduct_all n

end Research.SquareCollisionCount
