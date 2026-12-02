module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Neighboring floor sums and exact divisor counts

For positive `N`, the difference between the quotients at `N` and `N - 1`
is the divisibility indicator. Summing over an explicitly supplied finite
set therefore gives its exact number of divisors of `N`. The sum difference
is taken in the integers, rather than using truncated natural subtraction.

For distinct primes `p < q`, the only possible divisor in `[2,t]` when
`t*t ≤ p*q` is `p`. Thus the neighboring-sum difference on this interval is
exactly the zero-or-one indicator of `p ≤ t`.

These are finite-sum identities and conditional arithmetic characterizations.
No efficient floor-sum evaluator, interval oracle, witness search, or factoring
procedure is supplied. In particular, expressing the divisor count as a
neighboring-sum difference does not establish that the difference is cheap
to compute. The prime factors are hypotheses of the characterization.
-/

@[expose] public section

namespace QuadraticResidueStructure

open scoped BigOperators

/-- Sum the natural quotients, with each summand cast into the integers. -/
def finiteFloorSum (N : Nat) (indices : Finset Nat) : Int :=
  ∑ d ∈ indices, ((N / d : Nat) : Int)

/-- Count the divisors belonging to the supplied finite set. Properness of a
divisor is a condition on that set; it is not implicit in this definition. -/
def finiteDivisorCount (N : Nat) (indices : Finset Nat) : Nat :=
  (indices.filter (fun d => d ∣ N)).card

/-- The neighboring quotient difference is the divisibility indicator.
The positive-numerator premise is essential. Denominator zero is permitted:
both natural quotients are zero and zero does not divide positive `N`. -/
theorem floor_quotient_neighbor_difference (N d : Nat) (positive : 0 < N) :
    ((N / d : Nat) : Int) - (((N - 1) / d : Nat) : Int) =
      if d ∣ N then 1 else 0 := by
  have quotient := Nat.succ_div (a := N - 1) (b := d)
  rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at quotient
  by_cases divides : d ∣ N <;> simp only [divides, ↓reduceIte] at quotient ⊢ <;> omega

/-- The neighboring finite-sum difference equals the actual divisor count. -/
theorem finiteFloorSum_neighbor_difference (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) :
    finiteFloorSum N indices - finiteFloorSum (N - 1) indices =
      (finiteDivisorCount N indices : Int) := by
  unfold finiteFloorSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [floor_quotient_neighbor_difference N _ positive]
  exact Finset.sum_boole (fun d => d ∣ N) indices

/-- Positivity certifies a divisor in the stated finite set. -/
theorem finiteFloorSum_difference_pos_iff (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) :
    0 < finiteFloorSum N indices - finiteFloorSum (N - 1) indices ↔
      ∃ d ∈ indices, d ∣ N := by
  rw [finiteFloorSum_neighbor_difference N indices positive, Int.natCast_pos]
  simp [finiteDivisorCount, Finset.card_pos, Finset.Nonempty]

/-- An exact zero difference certifies the absence of every divisor in the
stated finite set. An approximation without a decisive error bound does not. -/
theorem finiteFloorSum_difference_eq_zero_iff (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) :
    finiteFloorSum N indices - finiteFloorSum (N - 1) indices = 0 ↔
      ∀ d ∈ indices, ¬ d ∣ N := by
  rw [finiteFloorSum_neighbor_difference N indices positive]
  simp [finiteDivisorCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A divisor of a product of two primes, strictly between one and the
right prime, must be the left prime. No primality of `d` is assumed. -/
theorem proper_divisor_below_larger_prime (p q d : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q)
    (proper : 1 < d) (below : d < q) (divides : d ∣ p * q) : d = p := by
  by_cases leftDivides : p ∣ d
  · rcases leftDivides with ⟨k, productD⟩
    rcases divides with ⟨u, productN⟩
    have cancelled : q = k * u := Nat.mul_left_cancel primeP.pos (by
      simpa only [productD, Nat.mul_assoc] using productN)
    have dividesQ : k ∣ q := ⟨u, cancelled⟩
    rcases (Nat.dvd_prime primeQ).mp dividesQ with one | whole
    · simp [productD, one]
    · have lower : q ≤ p * q := Nat.le_mul_of_pos_left q primeP.pos
      have : q ≤ d := by simpa only [productD, whole] using lower
      omega
  · have coprime : Nat.Coprime p d := primeP.coprime_iff_not_dvd.mpr leftDivides
    have dividesQ : d ∣ q := coprime.symm.dvd_mul_left.mp divides
    rcases (Nat.dvd_prime primeQ).mp dividesQ with one | whole <;> omega

/-- A square cutoff below a strictly ordered product is below the larger
factor. Primality is not needed for this inequality. -/
theorem product_cutoff_lt_right (p q t : Nat) (ordered : p < q)
    (cutoff : t * t ≤ p * q) : t < q := by
  by_contra notBelow
  have lower : q * q ≤ t * t := Nat.mul_self_le_mul_self (show q ≤ t by omega)
  have strict : p * q < q * q :=
    Nat.mul_lt_mul_of_pos_right ordered (show 0 < q by omega)
  omega

/-- The exact divisor set at or below the square-root cutoff of a product of
distinct primes. The closed upper endpoint includes `p` when `t = p`. -/
theorem semiprime_divisors_Icc (p q t : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q) (ordered : p < q)
    (cutoff : t * t ≤ p * q) :
    (Finset.Icc 2 t).filter (fun d => d ∣ p * q) =
      if p ≤ t then {p} else ∅ := by
  have upper : t < q := product_cutoff_lt_right p q t ordered cutoff
  by_cases within : p ≤ t
  · simp only [within, ↓reduceIte]
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨lower, atMost⟩, divides⟩
      exact proper_divisor_below_larger_prime p q d primeP primeQ
        (by omega) (lt_of_le_of_lt atMost upper) divides
    · intro equal
      subst d
      exact ⟨⟨primeP.two_le, within⟩, Nat.dvd_mul_right p q⟩
  · simp only [within, ↓reduceIte]
    apply Finset.filter_eq_empty_iff.mpr
    intro d member divides
    rcases Finset.mem_Icc.mp member with ⟨lower, atMost⟩
    have equal := proper_divisor_below_larger_prime p q d primeP primeQ
      (by omega) (lt_of_le_of_lt atMost upper) divides
    exact within (equal ▸ atMost)

/-- The count is an exact threshold indicator, under the same explicit
prime and cutoff hypotheses as the divisor-set characterization. -/
theorem semiprime_divisorCount_boundary (p q t : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q) (ordered : p < q)
    (cutoff : t * t ≤ p * q) :
    finiteDivisorCount (p * q) (Finset.Icc 2 t) = if p ≤ t then 1 else 0 := by
  unfold finiteDivisorCount
  rw [semiprime_divisors_Icc p q t primeP primeQ ordered cutoff]
  by_cases within : p ≤ t <;> simp [within]

/-- The neighboring floor-sum difference has the same exact zero-or-one
threshold. This proves its information content, not an efficient evaluator. -/
theorem semiprime_floorSum_boundary (p q t : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q) (ordered : p < q)
    (cutoff : t * t ≤ p * q) :
    finiteFloorSum (p * q) (Finset.Icc 2 t) -
        finiteFloorSum (p * q - 1) (Finset.Icc 2 t) =
      if p ≤ t then 1 else 0 := by
  rw [finiteFloorSum_neighbor_difference (p * q) (Finset.Icc 2 t)
      (Nat.mul_pos primeP.pos primeQ.pos),
    semiprime_divisorCount_boundary p q t primeP primeQ ordered cutoff]
  by_cases within : p ≤ t <;> simp [within]

end QuadraticResidueStructure
