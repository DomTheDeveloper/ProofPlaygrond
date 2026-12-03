/-
Growth of the explicitly supplied sufficient cutoff from ExternalRateAudit.

The lower bounds in this file concern only `lengthThreshold` and its named
arithmetic components. They are not lower bounds on an algorithm's running
time, on a necessary input threshold, or on the difficulty of factoring.
Below the sufficient cutoff, a finite-prefix estimate remains available;
no claim is made that a sharper estimate is impossible there.

This standalone audit imports the pinned external proof through
ExternalRateAudit. It does not alter or evaluate a factoring implementation.
No large power or finite-prefix sum is numerically enumerated.
-/
module

public import ExternalRateAudit

@[expose] public section

namespace RSA.ExternalThresholdGrowth

open Factoring.Aux RSA.ExternalRateAudit

/-- A lower bound on the explicit arithmetic recurrence, valid at every depth. -/
theorem Kb48_ge_nested_power (ℓ : ℕ) : 48 ^ (16 ^ ℓ) ≤ Kb K0u ℓ := by
  induction ℓ with
  | zero => simp [Kb, K0u]
  | succ ℓ ih =>
      calc 48 ^ (16 ^ (ℓ + 1)) = (48 ^ (16 ^ ℓ)) ^ 16 := by
            rw [pow_succ, pow_mul]
        _ ≤ (Kb K0u ℓ) ^ 16 := Nat.pow_le_pow_left ih 16
        _ ≤ 9 * (Kb K0u ℓ) ^ 16 := by omega
        _ = Kb K0u (ℓ + 1) := (Kb_succ K0u ℓ).symm

/-- A nested-power lower bound on this particular sufficient length cutoff. -/
theorem lengthThreshold_ge_level_power (k : ℕ) :
    48 ^ (40 * 16 ^ (max (exponentThreshold k) 1)) ≤ lengthThreshold k := by
  calc 48 ^ (40 * 16 ^ (max (exponentThreshold k) 1)) =
        (48 ^ (16 ^ (max (exponentThreshold k) 1))) ^ 40 := by
          rw [← pow_mul, Nat.mul_comm (16 ^ (max (exponentThreshold k) 1)) 40]
    _ ≤ (Kb K0u (max (exponentThreshold k) 1)) ^ 40 :=
      Nat.pow_le_pow_left (Kb48_ge_nested_power _) 40
    _ = lengthThreshold k := rfl

/-- The supplied bottom threshold is at least its own multiplier argument. -/
theorem argument_le_bottomThreshold (a : ℕ) : a ≤ bottomThreshold a := by
  have ha : a ≤ 6 * a := Nat.le_mul_of_pos_left _ (by decide)
  unfold bottomThreshold
  omega

/-- The supplied chain threshold contains this exponential term for every positive rate index. -/
theorem chainThreshold_ge_power (k : ℕ) (hk : 1 ≤ k) :
    24 ^ (80696 * k) ≤ chainThreshold k := by
  have hmul : 24 ^ (80696 * k) ≤ 2 * k * 24 ^ (80696 * k) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hbot := argument_le_bottomThreshold (2 * k * 24 ^ (80696 * k))
  have hsum : bottomThreshold (2 * k * 24 ^ (80696 * k)) ≤ chainThreshold k := by
    unfold chainThreshold
    omega
  exact le_trans hmul (le_trans hbot hsum)

/-- The factor four in the audited addition split enlarges the exponent to `322784 * k`. -/
theorem exponentThreshold_ge_power (k : ℕ) (hk : 1 ≤ k) :
    24 ^ (322784 * k) ≤ exponentThreshold k := by
  have hchain := chainThreshold_ge_power (4 * k) (by omega)
  have he : 80696 * (4 * k) = 322784 * k := by omega
  rw [he] at hchain
  exact le_trans hchain (le_trans (le_max_right _ _) (le_max_left _ _))

/-- A concrete three-level nested-power lower bound on this sufficient cutoff only. -/
theorem lengthThreshold_ge_nested_power (k : ℕ) (hk : 1 ≤ k) :
    48 ^ (40 * 16 ^ (24 ^ (322784 * k))) ≤ lengthThreshold k := by
  have hlev : 24 ^ (322784 * k) ≤ max (exponentThreshold k) 1 :=
    le_trans (exponentThreshold_ge_power k hk) (le_max_left _ _)
  have h16 : 16 ^ (24 ^ (322784 * k)) ≤ 16 ^ (max (exponentThreshold k) 1) :=
    Nat.pow_le_pow_right (by decide) hlev
  have h48 : 48 ^ (40 * 16 ^ (24 ^ (322784 * k))) ≤
      48 ^ (40 * 16 ^ (max (exponentThreshold k) 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 40 h16)
  exact le_trans h48 (lengthThreshold_ge_level_power k)

/-- The finite-prefix sum bounds every exponent below the sufficient cutoff. -/
theorem Zu_le_prefix_of_lt (k n : ℕ) (hn : n < lengthThreshold k) :
    Zu n ≤ prefixConstant k := by
  exact Finset.single_le_sum (f := fun m => Zu m) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hn)

/-- The finite-prefix fallback also bounds the explicit source-cost majorant. -/
theorem sourceMajorant_le_prefix_of_lt (k n : ℕ) (hn : n < lengthThreshold k) :
    sourceMajorant n ≤
      sourceCoefficient * (2 ^ (16 * prefixConstant k + 127) + 1) ^ 2408 := by
  unfold sourceMajorant
  have hz := Zu_le_prefix_of_lt k n hn
  have he : inflatedExponent n ≤ 16 * prefixConstant k + 127 := by
    unfold inflatedExponent
    omega
  have hp : 2 ^ inflatedExponent n ≤ 2 ^ (16 * prefixConstant k + 127) :=
    Nat.pow_le_pow_right (by decide) he
  have hpAdd : 2 ^ inflatedExponent n + 1 ≤ 2 ^ (16 * prefixConstant k + 127) + 1 :=
    Nat.add_le_add_right hp 1
  have hpPow (e : ℕ) : (2 ^ inflatedExponent n + 1) ^ e ≤
      (2 ^ (16 * prefixConstant k + 127) + 1) ^ e :=
    Nat.pow_le_pow_left hpAdd e
  exact Nat.mul_le_mul_left sourceCoefficient (hpPow 2408)

/-- These are the two certified estimates; the cutoff is sufficient, not asserted necessary. -/
theorem explicit_threshold_cases (k n : ℕ) (hk : 1 ≤ k) :
    (n < lengthThreshold k ∧ Zu n ≤ prefixConstant k) ∨
      (lengthThreshold k ≤ n ∧ Zu n ≤ n / k) := by
  rcases Nat.lt_or_ge n (lengthThreshold k) with hn | hn
  · exact Or.inl ⟨hn, Zu_le_prefix_of_lt k n hn⟩
  · exact Or.inr ⟨hn, Zu_le_of_explicit_threshold k n hk hn⟩

end RSA.ExternalThresholdGrowth

#print axioms RSA.ExternalThresholdGrowth.Kb48_ge_nested_power
#print axioms RSA.ExternalThresholdGrowth.lengthThreshold_ge_level_power
#print axioms RSA.ExternalThresholdGrowth.argument_le_bottomThreshold
#print axioms RSA.ExternalThresholdGrowth.chainThreshold_ge_power
#print axioms RSA.ExternalThresholdGrowth.exponentThreshold_ge_power
#print axioms RSA.ExternalThresholdGrowth.lengthThreshold_ge_nested_power
#print axioms RSA.ExternalThresholdGrowth.Zu_le_prefix_of_lt
#print axioms RSA.ExternalThresholdGrowth.sourceMajorant_le_prefix_of_lt
#print axioms RSA.ExternalThresholdGrowth.explicit_threshold_cases
