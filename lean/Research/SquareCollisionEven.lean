import Research.SquareCollisionAllRows
import Research.SquareCollisionGcdPrimePower

/-! # Square collisions at even moduli -/

namespace Research.SquareCollisionCount

private theorem squareRow_even_even (m j : ℕ) :
    squareRow (2*m) (2*j) = 2*Nat.gcd (2*j) m := by
  unfold squareRow
  rw [Nat.gcd_mul_left]
  have hd : Nat.gcd (2*j) m ∣ 2*j := Nat.gcd_dvd_left _ _
  have hd' : 2*Nat.gcd (2*j) m ∣ (2*j)^2 := by
    obtain ⟨k,hk⟩ := hd
    use k*j
    calc
      (2*j)^2 = 2*(2*j)*j := by ring
      _ = 2*(Nat.gcd (2*j) m)*(k*j) := by
        conv_lhs => rw [hk]
        ac_rfl
  exact ite_eq_left hd'

private theorem squareRow_even_odd (m j : ℕ) : squareRow (2*m) (2*j+1) = 0 := by
  unfold squareRow
  apply ite_eq_right
  intro h
  have two : 2 ∣ Nat.gcd (2*(2*j+1)) (2*m) := Nat.dvd_gcd (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  have hd := two.trans h
  have he : (2*j+1)^2 = 4*(j*j)+4*j+1 := by ring
  omega

private theorem sum_range_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ Finset.range (2*m), f i) =
      ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    omega

/-- All odd differences contribute zero at an even modulus. -/
theorem count_twice (m : ℕ) [NeZero m] :
    count (2*m) = 2 * ∑ j ∈ Finset.range m, Nat.gcd (2*j) m := by
  rw [count_eq_squareRowSum, squareRowSum, sum_range_pairs, Finset.mul_sum]
  simp [squareRow_even_even, squareRow_even_odd]

/-- For an odd cofactor the count at 2m is twice the gcd sum at m. -/
theorem count_twice_odd (m : ℕ) [NeZero m] (hm : Odd m) :
    count (2*m) = 2*gcdSum m := by
  rw [count_twice, gcdSum]
  simp_rw [Nat.Coprime.gcd_mul_left_cancel _ hm.coprime_two_left]

/-- A multiple of four reduces to a gcd sum at one quarter of the modulus. -/
theorem count_four_mul (m : ℕ) [NeZero m] : count (4*m) = 8*gcdSum m := by
  have h := count_twice (2*m)
  simp only [show 2*(2*m) = 4*m by omega] at h
  rw [h]
  simp_rw [Nat.gcd_mul_left]
  rw [← Finset.mul_sum, show 2*m = m+m by omega, Finset.sum_range_add]
  have hper : (∑ j ∈ Finset.range m, Nat.gcd (m+j) m) = gcdSum m := by
    unfold gcdSum
    simp_rw [Nat.add_comm m, Nat.gcd_add_self_left]
  rw [hper]
  change 2*(2*(gcdSum m + gcdSum m)) = 8*gcdSum m
  omega

/-- For each k ≥ 1 the collision count modulo 2^k is exactly k·2^k. -/
theorem count_two_pow (k : ℕ) : count (2^(k+1)) = (k+1)*2^(k+1) := by
  cases k with
  | zero =>
    have h := count_twice_odd 1 (by exact ⟨0,rfl⟩)
    simpa [gcdSum] using h
  | succ k =>
    cases k with
    | zero =>
      have h := count_four_mul 1
      simpa [gcdSum] using h
    | succ k =>
      have h := count_four_mul (2^(k+1))
      have he : 4*2^(k+1) = 2^(k+1+1+1) := by rw [pow_succ _ (k+1+1), pow_succ _ (k+1)]; ring
      simp only [he] at h
      rw [h, gcdSum_prime_power Nat.prime_two]
      simp only [pow_succ, Nat.reduceSub, mul_one]
      ring

end Research.SquareCollisionCount
