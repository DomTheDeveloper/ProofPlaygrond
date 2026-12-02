import Std

/-!
# Discrete rate arithmetic

Author: Dom the Developer

Numeric cost envelopes are connected to actual machines in `RateGoals.lean`.
`bitLength` is binary length, with zero represented by an empty sequence.
The fixed GNFS reference cube 64/9 is conventional, not a claim about the
evolving state of the art. Equivalence with continuous L notation is a separate
real-analysis bridge, not a theorem asserted in this file.
-/

namespace RSAMap.Rates

def bitLength (n : Nat) : Nat :=
  if n = 0 then 0 else n.log2 + 1

@[simp] theorem bitLength_zero : bitLength 0 = 0 := by
  simp [bitLength]

theorem bitLength_pos {n : Nat} (hn : 0 < n) : 0 < bitLength n := by
  simp [bitLength, Nat.ne_of_gt hn]

theorem bitLength_upper (n : Nat) : n < 2 ^ bitLength n := by
  by_cases hn : n = 0
  · simp [hn, bitLength]
  · simpa [bitLength, hn] using (Nat.lt_log2_self (n := n))

theorem bitLength_le_of_lt_pow (n k : Nat) (h : n < 2 ^ k) :
    bitLength n ≤ k := by
  by_cases hn : n = 0
  · simp [hn, bitLength]
  · have hl := (Nat.log2_lt hn).mpr h
    simp only [bitLength, ite_eq_right hn]
    omega

theorem bitLength_le_iff (n k : Nat) : bitLength n ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    exact Nat.lt_of_lt_of_le (bitLength_upper n)
      (Nat.pow_le_pow_right (by decide) h)
  · exact bitLength_le_of_lt_pow n k

theorem bitLength_mono {n m : Nat} (h : n ≤ m) : bitLength n ≤ bitLength m :=
  bitLength_le_of_lt_pow n (bitLength m)
    (Nat.lt_of_le_of_lt h (bitLength_upper m))

theorem bitLength_le_self (n : Nat) : bitLength n ≤ n :=
  bitLength_le_of_lt_pow n n Nat.lt_two_pow_self

theorem bitLength_mul_le (n m : Nat) :
    bitLength (n * m) ≤ bitLength n + bitLength m := by
  apply bitLength_le_of_lt_pow
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (bitLength_upper n) (bitLength_upper m)

@[simp] theorem bitLength_two_pow (n : Nat) : bitLength (2 ^ n) = n + 1 := by
  simp [bitLength]

theorem bitLength_succ_le (n : Nat) : bitLength (n + 1) ≤ bitLength n + 1 := by
  have h : n + 1 ≤ 2 ^ bitLength n := by have := bitLength_upper n; omega
  simpa using (bitLength_mono h)

theorem bitLength_pow_le (n k : Nat) :
    bitLength (n ^ k) ≤ k * bitLength n + 1 := by
  induction k with
  | zero => simpa only [Nat.pow_zero, Nat.zero_mul, Nat.zero_add] using
      (bitLength_le_self 1)
  | succ k ih =>
    calc
      bitLength (n ^ (k + 1)) = bitLength (n ^ k * n) := by rw [Nat.pow_succ]
      _ ≤ bitLength (n ^ k) + bitLength n := bitLength_mul_le _ _
      _ ≤ k * bitLength n + 1 + bitLength n := Nat.add_le_add_right ih _
      _ = (k + 1) * bitLength n + 1 := by simp [Nat.add_mul,
          Nat.add_comm, Nat.add_left_comm]

/-- A common threshold precedes the universal quantifier over input sizes. -/
def EventuallyLE (f g : Nat → Nat) : Prop :=
  ∃ d₀, ∀ d, d₀ ≤ d → f d ≤ g d

def PolynomialTime (T : Nat → Nat) : Prop :=
  ∃ C k, 0 < C ∧ EventuallyLE T (fun d => C * (d + 1) ^ k)

def LinearTime (T : Nat → Nat) : Prop :=
  ∃ C, 0 < C ∧ EventuallyLE T (fun d => C * (d + 1))

/-- O(log N), for numeric input N, is O(d) for its binary length d. -/
def LogNumericTime (T : Nat → Nat) : Prop := LinearTime T

/-- O(log d) is a different, stronger target than O(log N). -/
def LogDigitsTime (T : Nat → Nat) : Prop :=
  ∃ C, 0 < C ∧ EventuallyLE T (fun d => C * (bitLength d + 1))

/-- Strictly smaller rational leading cube than a specified rational reference. -/
def LeadingRateBelow (referenceNumerator referenceDenominator : Nat)
    (T : Nat → Nat) : Prop :=
  0 < referenceDenominator ∧ ∃ a b, 0 < b ∧
    referenceDenominator * a < referenceNumerator * b ∧
    ∃ d₀, ∀ d, d₀ ≤ d →
      b * bitLength (T d) ^ 3 ≤ a * d * bitLength d ^ 2

/-- Fixed comparison target; does not certify what the current best algorithm is. -/
def FasterThanConventionalGNFS (T : Nat → Nat) : Prop :=
  LeadingRateBelow 64 9 T

theorem linear_implies_polynomial {T : Nat → Nat} (h : LinearTime T) :
    PolynomialTime T := by
  obtain ⟨C, hC, d₀, hT⟩ := h
  refine ⟨C, 1, hC, d₀, ?_⟩
  intro d hd
  simpa using hT d hd

theorem logNumeric_iff_linear (T : Nat → Nat) :
    LogNumericTime T ↔ LinearTime T := Iff.rfl

theorem logDigits_implies_linear {T : Nat → Nat} (h : LogDigitsTime T) :
    LinearTime T := by
  obtain ⟨C, hC, d₀, hT⟩ := h
  refine ⟨C, hC, d₀, ?_⟩
  intro d hd
  exact Nat.le_trans (hT d hd)
    (Nat.mul_le_mul_left C (Nat.add_le_add_right (bitLength_le_self d) 1))

/-- A completely elementary exponential-versus-square estimate. -/
theorem square_le_two_pow (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ m ih =>
    have hm : 3 * (4 + m) ≤ (4 + m) * (4 + m) :=
      Nat.mul_le_mul_right (4 + m) (by omega)
    have hs : (4 + m + 1) * (4 + m + 1) ≤
        2 * ((4 + m) * (4 + m)) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    calc
      (4 + (m + 1)) * (4 + (m + 1)) =
          (4 + m + 1) * (4 + m + 1) := by simp [Nat.add_assoc]
      _ ≤ 2 * ((4 + m) * (4 + m)) := hs
      _ ≤ 2 * 2 ^ (4 + m) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (4 + (m + 1)) := by
        rw [show 4 + (m + 1) = (4 + m) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_comm _ _

/-- An explicit threshold: every fixed multiple of binary length is eventually ≤ d. -/
theorem scaled_bitLength_le (A d : Nat) (hd : 2 ^ (2 * A + 4) ≤ d) :
    A * bitLength d ≤ d := by
  have hdpos : d ≠ 0 := by have := Nat.two_pow_pos (2 * A + 4); omega
  have hl : 2 * A + 4 ≤ d.log2 := (Nat.le_log2 hdpos).mpr hd
  calc
    A * bitLength d = A * (d.log2 + 1) := by simp [bitLength, hdpos]
    _ ≤ A * (2 * d.log2) := Nat.mul_le_mul_left A (by omega)
    _ = (2 * A) * d.log2 := by simp [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ d.log2 * d.log2 := Nat.mul_le_mul_right d.log2 (by omega)
    _ ≤ 2 ^ d.log2 := square_le_two_pow _ (by omega)
    _ ≤ d := Nat.log2_self_le hdpos

theorem polynomial_envelope_bitLength (C k d : Nat) (hd : 1 ≤ d) :
    bitLength (C * (d + 1) ^ k) ≤
      (bitLength C + 2 * k + 1) * bitLength d := by
  have hs : 0 < bitLength d := bitLength_pos (by omega)
  have hsucc : bitLength (d + 1) ≤ 2 * bitLength d := by
    have := bitLength_succ_le d
    omega
  have hC := Nat.le_mul_of_pos_right (bitLength C) hs
  calc
    bitLength (C * (d + 1) ^ k) ≤
        bitLength C + bitLength ((d + 1) ^ k) := bitLength_mul_le _ _
    _ ≤ bitLength C + (k * bitLength (d + 1) + 1) :=
      Nat.add_le_add_left (bitLength_pow_le _ _) _
    _ ≤ bitLength C + (k * (2 * bitLength d) + 1) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left k hsucc) 1) _
    _ ≤ bitLength C * bitLength d + (k * (2 * bitLength d) + bitLength d) := by
      omega
    _ = (bitLength C + 2 * k + 1) * bitLength d := by
      simp [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm]

/-- Polynomial costs satisfy the stronger discrete leading-cube bound 1. -/
theorem polynomial_discrete_cube_bound {T : Nat → Nat} (h : PolynomialTime T) :
    ∃ d₀, ∀ d, d₀ ≤ d → bitLength (T d) ^ 3 ≤ d * bitLength d ^ 2 := by
  obtain ⟨C, k, _, d₀, hT⟩ := h
  let K := bitLength C + 2 * k + 1
  refine ⟨max d₀ (2 ^ (2 * K ^ 3 + 4)), ?_⟩
  intro d hd
  have hd₀ : d₀ ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
  have hlarge : 2 ^ (2 * K ^ 3 + 4) ≤ d :=
    Nat.le_trans (Nat.le_max_right _ _) hd
  have hdpos : 1 ≤ d := Nat.le_trans Nat.one_le_two_pow hlarge
  have hbits : bitLength (T d) ≤ K * bitLength d :=
    Nat.le_trans (bitLength_mono (hT d hd₀)) (polynomial_envelope_bitLength C k d hdpos)
  calc
    bitLength (T d) ^ 3 ≤ (K * bitLength d) ^ 3 := Nat.pow_le_pow_left hbits 3
    _ = (K ^ 3 * bitLength d) * bitLength d ^ 2 := by
      rw [Nat.mul_pow]
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ d * bitLength d ^ 2 :=
      Nat.mul_le_mul_right _ (scaled_bitLength_le (K ^ 3) d hlarge)

theorem polynomial_implies_fasterThanConventionalGNFS {T : Nat → Nat}
    (h : PolynomialTime T) : FasterThanConventionalGNFS T := by
  obtain ⟨d₀, hbound⟩ := polynomial_discrete_cube_bound h
  refine ⟨by decide, 1, 1, by decide, by decide, d₀, ?_⟩
  intro d hd
  simpa using hbound d hd

/-- An O(log d) envelope eventually violates the explicit-output linear floor. -/
theorem logDigits_incompatible_with_linear_floor {T : Nat → Nat}
    (h : LogDigitsTime T) :
    ∃ d₀, ∀ d, d₀ ≤ d → ¬ d ≤ 2 * T d := by
  obtain ⟨C, _, d₀, hT⟩ := h
  refine ⟨max d₀ (2 ^ (2 * (4 * C + 1) + 4)), ?_⟩
  intro d hd hfloor
  have hd₀ : d₀ ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
  have hlarge : 2 ^ (2 * (4 * C + 1) + 4) ≤ d :=
    Nat.le_trans (Nat.le_max_right _ _) hd
  have hdpos : 0 < d := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlarge
  have hs : 0 < bitLength d := bitLength_pos hdpos
  have hsmall := scaled_bitLength_le (4 * C + 1) d hlarge
  have hupper : 2 * T d ≤ (4 * C) * bitLength d := by
    calc
      2 * T d ≤ 2 * (C * (bitLength d + 1)) := Nat.mul_le_mul_left 2 (hT d hd₀)
      _ ≤ 2 * (C * (2 * bitLength d)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C (by omega))
      _ = (4 * C) * bitLength d := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        congr 1
        omega
  simp only [Nat.add_mul, Nat.one_mul] at hsmall
  omega

end RSAMap.Rates

#print axioms RSAMap.Rates.bitLength_zero
#print axioms RSAMap.Rates.bitLength_pos
#print axioms RSAMap.Rates.bitLength_upper
#print axioms RSAMap.Rates.bitLength_le_of_lt_pow
#print axioms RSAMap.Rates.bitLength_le_iff
#print axioms RSAMap.Rates.bitLength_mono
#print axioms RSAMap.Rates.bitLength_le_self
#print axioms RSAMap.Rates.bitLength_mul_le
#print axioms RSAMap.Rates.bitLength_two_pow
#print axioms RSAMap.Rates.bitLength_succ_le
#print axioms RSAMap.Rates.bitLength_pow_le
#print axioms RSAMap.Rates.linear_implies_polynomial
#print axioms RSAMap.Rates.logNumeric_iff_linear
#print axioms RSAMap.Rates.logDigits_implies_linear
#print axioms RSAMap.Rates.square_le_two_pow
#print axioms RSAMap.Rates.scaled_bitLength_le
#print axioms RSAMap.Rates.polynomial_envelope_bitLength
#print axioms RSAMap.Rates.polynomial_discrete_cube_bound
#print axioms RSAMap.Rates.polynomial_implies_fasterThanConventionalGNFS
#print axioms RSAMap.Rates.logDigits_incompatible_with_linear_floor
