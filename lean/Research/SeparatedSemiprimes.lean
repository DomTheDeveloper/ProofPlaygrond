import RSAMap.MachineModel

/-!
# Fermat midpoint counts for separated factors

Author: Dom the Developer

The consecutive Fermat scan starts at `floor(√N) + 1` on nonsquare inputs.
The quantity `((p + q) / 2 - Nat.sqrt N)` is the number of candidate
midpoints from that start through the midpoint of the factor pair. The
algebraic bounds below apply to that count. Bertrand's postulate supplies odd
prime pairs meeting the last theorem's two scale conditions by finding `q`
above `2^(k+1)` and then finding `p` above `2*q`.
-/

namespace Research.SeparatedSemiprimes

open RSAMap.MachineModel

/-- The distance from the floor square root to the midpoint is at least `q/12`
for odd `p`, `q` with `2*q ≤ p`. -/
theorem fermat_midpoint_count_lower {p q : Nat}
    (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (separated : 2 * q ≤ p) :
    q ≤ 12 * ((p + q) / 2 - Nat.sqrt (p * q)) := by
  let x := (p + q) / 2
  let r := Nat.sqrt (p * q)
  have hx : x + x = p + q := by omega
  let d := p - 2 * q
  have hp : p = 2 * q + d := by omega
  have hidentity : (6 * p + 5 * q) * (6 * p + 5 * q) =
      144 * (p * q) + (q * q + 60 * (d * q) + 36 * (d * d)) := by
    rw [hp]
    grind
  have hfloor : 12 * r ≤ 6 * p + 5 * q := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      (12 * r) * (12 * r) = 144 * (r * r) := by grind
      _ ≤ 144 * (p * q) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ ≤ (6 * p + 5 * q) * (6 * p + 5 * q) := by rw [hidentity]; omega
  omega

/-- For comparable factors, the midpoint count grows at least as fast as
`floor(√N)/24`. -/
theorem sqrt_le_twenty_four_mul_fermat_midpoint_count {p q : Nat}
    (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (separated : 2 * q ≤ p) (comparable : p ≤ 4 * q) :
    Nat.sqrt (p * q) ≤ 24 * ((p + q) / 2 - Nat.sqrt (p * q)) := by
  have productBound := Nat.mul_le_mul_right q comparable
  have sqrtProductBound := Nat.sqrt_le (p * q)
  have sqrtBound : Nat.sqrt (p * q) ≤ 2 * q := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      Nat.sqrt (p * q) * Nat.sqrt (p * q) ≤ p * q := sqrtProductBound
      _ ≤ (4 * q) * q := productBound
      _ = (2 * q) * (2 * q) := by grind
  have countBound := fermat_midpoint_count_lower pOdd qOdd separated
  omega

/-- On every dyadic scale with such a factor pair, the canonical input length
is at most `2*k+6` while the midpoint count exceeds `2^k/12`. -/
theorem dyadic_fermat_midpoint_count (k : Nat) {p q : Nat} {input : List Bool}
    (canonical : Canonical input) (decoded : decode input = p * q)
    (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (separated : 2 * q < p) (comparable : p < 4 * q)
    (scaleLower : 2 ^ (k + 1) < q) (scaleUpper : q ≤ 2 * 2 ^ (k + 1)) :
    k < input.length ∧ input.length ≤ 2 * k + 6 ∧
      2 ^ k < 12 * ((p + q) / 2 - Nat.sqrt (decode input)) := by
  let X := 2 ^ (k + 1)
  have hqpos : 0 < q := Nat.zero_lt_of_lt scaleLower
  have hp1 : 1 ≤ p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have productLarge : 2 ^ k < p * q := by
      have powLe : 2 ^ k ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
      have prodLe := Nat.mul_le_mul_right q hp1
      omega
    have productFits := decode_lt_pow_length input
    rw [decoded] at productFits
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_trans productLarge productFits)
  · have productUpper : p * q < 2 ^ (2 * k + 6) := by
      have fourQLe : 4 * q ≤ 8 * X := by
        simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 4 scaleUpper
      have pUpper := Nat.lt_of_lt_of_le comparable fourQLe
      calc
        p * q < (8 * X) * q := Nat.mul_lt_mul_of_pos_right pUpper hqpos
        _ ≤ (8 * X) * (2 * X) := Nat.mul_le_mul_left _ scaleUpper
        _ = 2 ^ (2 * k + 6) := by
          dsimp [X]
          rw [show 2 * k + 6 = (k + 1) + (k + 1) + 4 by omega,
            Nat.pow_add 2 ((k + 1) + (k + 1)) 4, Nat.pow_add 2 (k + 1) (k + 1)]
          grind
    rw [← decoded] at productUpper
    have lower := canonical_lower_bound canonical
    have lengthPred := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt lower productUpper)
    omega
  · have powLe : 2 ^ k ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
    have scan := fermat_midpoint_count_lower pOdd qOdd (Nat.le_of_lt separated)
    rw [decoded]
    omega

end Research.SeparatedSemiprimes

#print axioms Research.SeparatedSemiprimes.fermat_midpoint_count_lower
#print axioms Research.SeparatedSemiprimes.sqrt_le_twenty_four_mul_fermat_midpoint_count
#print axioms Research.SeparatedSemiprimes.dyadic_fermat_midpoint_count
