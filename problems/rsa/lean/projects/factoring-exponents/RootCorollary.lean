import Solution

namespace Factoring.RootCorollary

/-- One step of the counting construction, written in powers of the group parameter G. -/
theorem countingWidthStep (K G bits : ℕ) (hK : 48 ≤ K) (hG : K ≤ G) :
    24 * (K ^ 2 * Factoring.Aux.Lnext K G bits) ≤ 23 * (G ^ 4 * bits) + 48 * G ^ 4 := by
  have hpow : G ^ 4 = G * G * (G * G) := by ring
  simpa only [hpow] using Factoring.Aux.N_step K G bits hK hG

/-- Sum the geometric series in integer form when D bounds G^4 throughout the rounds. -/
theorem widthAfterRounds (w : ℕ → ℕ) (D : ℕ)
    (step : ∀ i, 24 * w (i + 1) ≤ 23 * w i + 48 * D) (r : ℕ) :
    24 ^ r * w r + 48 * D * 23 ^ r ≤ 23 ^ r * w 0 + 48 * D * 24 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := Nat.mul_le_mul_left (24 ^ r) (step r)
    have hprev := Nat.mul_le_mul_left 23 ih
    simp only [pow_succ]
    nlinarith only [hstep, hprev]

/-- Any requested root index gives a width target plus the accumulated group overhead. -/
theorem widthTarget (w : ℕ → ℕ) (D : ℕ)
    (step : ∀ i, 24 * w (i + 1) ≤ 23 * w i + 48 * D) (k r : ℕ)
    (ratio : k * 23 ^ r ≤ 24 ^ r) : k * w r ≤ w 0 + 48 * k * D := by
  have hu := widthAfterRounds w D step r
  have hu' : 24 ^ r * w r ≤ 23 ^ r * w 0 + 48 * D * 24 ^ r :=
    le_trans (Nat.le_add_right _ _) hu
  have hleft := Nat.mul_le_mul_left k hu'
  have hright := Nat.mul_le_mul_right (w 0) ratio
  have scaled : 24 ^ r * (k * w r) ≤ 24 ^ r * (w 0 + 48 * k * D) := by
    nlinarith only [hleft, hright]
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

theorem firstSixthRound :
    6 * (23 : ℕ) ^ 43 ≤ 24 ^ 43 ∧ 24 ^ 42 < 6 * (23 : ℕ) ^ 42 := by decide

theorem sixthWidth (w : ℕ → ℕ) (D : ℕ)
    (step : ∀ i, 24 * w (i + 1) ≤ 23 * w i + 48 * D) :
    6 * w 43 ≤ w 0 + 288 * D := widthTarget w D step 6 43 firstSixthRound.1

/-- A fixed multiplicative constant can be absorbed by leaving half the binary exponent free. -/
private theorem absorbConstant {t : ℕ → ℕ} {C k : ℕ}
    (bound : ∀ n, t n ≤ C * 2 ^ (n / (2 * k))) (A : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, A * (t n) ^ k ≤ 2 ^ n := by
  refine ⟨2 * (A * C ^ k), ?_⟩
  intro n hn
  have hconstant : A * C ^ k ≤ 2 ^ (n / 2) := by
    apply le_trans _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := n / 2)))
    omega
  have hhalf : n / (2 * k) * k ≤ n / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc n / (2 * k) * k * 2 = n / (2 * k) * (2 * k) := by ring
      _ ≤ n := Nat.div_mul_le_self _ _
  calc
    A * (t n) ^ k ≤ A * (C * 2 ^ (n / (2 * k))) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound n) k)
    _ = (A * C ^ k) * 2 ^ ((n / (2 * k)) * k) := by rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) :=
      Nat.mul_le_mul hconstant (Nat.pow_le_pow_right (by decide) hhalf)
    _ = 2 ^ (n / 2 + n / 2) := (pow_add _ _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)

/-- One finite-alphabet machine meets the sixth-root bound and beats every fixed positive
root, including arbitrarily large constant factors. Here n is the encoded input length. -/
theorem sixthRootAndLimit :
    ∃ M : FactoringMachine,
      (∃ C : ℕ, FactorsWithin M (fun n => C * 2 ^ (n / 6))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, ∃ n₀, ∀ n ≥ n₀, A * (M.time n) ^ k ≤ 2 ^ n := by
  obtain ⟨M, hM⟩ := Factoring.subexponentialRate
  refine ⟨M, hM 6 (by decide), ?_⟩
  intro k hk A
  obtain ⟨C, hC⟩ := hM (2 * k) (by omega)
  exact absorbConstant hC.2 A

/-- The vanishing rate stated directly in the integer input N, with a uniform threshold in N. -/
theorem sixthRootAndLimitInN :
    ∃ M : FactoringMachine,
      (∃ C : ℕ, FactorsWithin M (fun n => C * 2 ^ (n / 6))) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, ∃ N₀, ∀ N ≥ N₀,
        A * (M.time (Computability.encodeNat N).length) ^ k ≤ N := by
  obtain ⟨M, hSix, hlim⟩ := sixthRootAndLimit
  refine ⟨M, hSix, ?_⟩
  intro k hk A
  obtain ⟨n₀, hTime⟩ := hlim k hk (2 * A)
  refine ⟨2 ^ n₀, ?_⟩
  intro N hN
  let b := (Computability.encodeNat N).length
  have hNb : N < 2 ^ b := Factoring.Aux.Trial.lt_two_pow_length N
  have hpos : 0 < N := lt_of_lt_of_le (by positivity : 0 < (2 : ℕ) ^ n₀) hN
  have hb : n₀ ≤ b := by
    by_contra! h
    have hsmall : 2 ^ b ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by decide) h.le
    omega
  have hbpos : 0 < b := by
    by_contra h
    have hz : b = 0 := by omega
    rw [hz, pow_zero] at hNb
    omega
  have hlow : 2 ^ (b - 1) ≤ N := Factoring.Aux.two_pow_length_le N hpos
  have hdouble : 2 ^ b = 2 * (2 ^ (b - 1)) := by
    calc (2 : ℕ) ^ b = 2 ^ ((b - 1) + 1) := by congr 1; omega
      _ = 2 * (2 ^ (b - 1)) := pow_succ' _ _
  have htime := hTime b hb
  rw [hdouble] at htime
  have scaled : 2 * (A * (M.time b) ^ k) ≤ 2 * 2 ^ (b - 1) := by
    simpa only [Nat.mul_assoc] using htime
  exact le_trans (Nat.le_of_mul_le_mul_left scaled (by decide)) hlow

#print axioms sixthRootAndLimit
#print axioms sixthRootAndLimitInN
#print axioms countingWidthStep
#print axioms sixthWidth

end Factoring.RootCorollary
