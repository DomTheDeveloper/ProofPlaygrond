module

public import Crossings.SumSquares
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Tactic.NormNum

/-!
# A fixed residue cannot decide sum-of-two-squares representability

Dirichlet's theorem supplies arbitrarily large pairs of distinct primes of
residue +1 and -1 modulo 4m. Their products agree modulo m, but exactly one
product is a sum of two squares. The modulus is fixed in advance; this result
places no restriction on algorithms that inspect more of the input N.
-/

@[expose] public section

namespace Crossings

/-- Reducing a known residue `+1` modulo `4*m` gives residue `1` modulo `4`. -/
theorem mod_four_one_of_cast_one {m p : ℕ}
    (hp : (p : ZMod (4 * m)) = 1) : p % 4 = 1 := by
  have h4 : (p : ZMod 4) = 1 := by
    simpa using congrArg (ZMod.castHom (Nat.dvd_mul_right 4 m) (ZMod 4)) hp
  have hv := congrArg ZMod.val h4
  norm_num at hv
  exact hv

/-- Reducing a known residue `-1` modulo `4*m` gives residue `3` modulo `4`. -/
theorem mod_four_three_of_cast_neg_one {m p : ℕ}
    (hp : (p : ZMod (4 * m)) = -1) : p % 4 = 3 := by
  have h4 : (p : ZMod 4) = -1 := by
    simpa using congrArg (ZMod.castHom (Nat.dvd_mul_right 4 m) (ZMod 4)) hp
  simpa using congrArg ZMod.val h4

/-- Every fixed positive modulus has arbitrarily large collisions between
representable and nonrepresentable distinct-prime semiprimes. -/
theorem fixed_modulus_semiprime_collision (m bound : ℕ) (hm : 0 < m) :
    ∃ p q r s : ℕ,
      bound < p ∧ p < q ∧ bound < r ∧ r < s ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p % 4 = 1 ∧ q % 4 = 1 ∧ r % 4 = 3 ∧ s % 4 = 3 ∧
      (p * q) % m = (r * s) % m ∧
      SumTwoSquares (p * q) ∧ ¬ SumTwoSquares (r * s) := by
  let : NeZero (4 * m) := ⟨Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hm)⟩
  obtain ⟨p, hpb, hp, hpM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := 1) isUnit_one (max bound 2)
  obtain ⟨q, hpq, hq, hqM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := 1) isUnit_one p
  obtain ⟨r, hrb, hr, hrM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := -1) isUnit_neg_one (max bound 2)
  obtain ⟨s, hrs, hs, hsM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := -1) isUnit_neg_one r
  have hp4 := mod_four_one_of_cast_one hpM
  have hq4 := mod_four_one_of_cast_one hqM
  have hr4 := mod_four_three_of_cast_neg_one hrM
  have hs4 := mod_four_three_of_cast_neg_one hsM
  have hM : ((p * q : ℕ) : ZMod (4 * m)) = ((r * s : ℕ) : ZMod (4 * m)) := by
    simp [Nat.cast_mul, hpM, hqM, hrM, hsM]
  have hmcast : ((p * q : ℕ) : ZMod m) = ((r * s : ℕ) : ZMod m) := by
    simpa using congrArg (ZMod.castHom (Nat.dvd_mul_left m 4) (ZMod m)) hM
  have hmod : (p * q) % m = (r * s) % m := by
    exact (ZMod.natCast_eq_natCast_iff' (p * q) (r * s) m).mp hmcast
  refine ⟨p, q, r, s, ?_, hpq, ?_, hrs, hp, hq, hr, hs,
    hp4, hq4, hr4, hs4, hmod, ?_, ?_⟩
  · omega
  · omega
  · exact (semiprime_sum_two_squares_iff hp hq (by omega) (by omega) (by omega)).mpr ⟨hp4, hq4⟩
  · exact semiprime_not_sum_two_squares_of_three hr hs (by omega) hr4

/-- No classifier of one fixed residue decides sum-of-two-squares for all
products of distinct odd primes. The classifier itself may be arbitrary. -/
theorem no_fixed_modulus_classifier (m : ℕ) (hm : 0 < m) :
    ¬ ∃ classifier : ℕ → Prop,
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ≠ 2 → q ≠ 2 →
        (classifier ((p * q) % m) ↔ SumTwoSquares (p * q)) := by
  rintro ⟨classifier, h⟩
  obtain ⟨p, q, r, s, hbp, hpq, hbr, hrs, hp, hq, hr, hs,
    hp4, hq4, hr4, hs4, heq, hyes, hno⟩ := fixed_modulus_semiprime_collision m 2 hm
  have hy := (h p q hp hq (by omega) (by omega) (by omega)).mpr hyes
  rw [heq] at hy
  exact hno ((h r s hr hs (by omega) (by omega) (by omega)).mp hy)

end Crossings
