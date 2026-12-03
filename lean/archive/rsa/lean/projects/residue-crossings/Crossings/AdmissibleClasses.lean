module

public import Crossings.ResidueCollision

/-!
# Collisions in every admissible invertible residue class

For a fixed positive modulus `m`, any unit class `a` compatible with residue
`1` modulo `gcd m 4` contains arbitrarily large distinct-prime semiprimes of
both mod-four types. Generalized CRT first supplies `t ≡ a (mod m)` and
`t ≡ 1 (mod 4)`. It is a unit modulo `4*m`; Dirichlet can therefore be applied
to the four classes `1`, `t`, `-1`, and `-t` modulo `4*m`.

This sharpens the residue-one collision. It remains a theorem about fixed
observations, not a complexity lower bound for algorithms given the integer.
-/

@[expose] public section

namespace Crossings

/-- A compatible unit residue has a lift that is a unit modulo `4*m` and is
congruent to one modulo four. -/
theorem admissible_class_lift {m a : ℕ} (ha : a.Coprime m)
    (hcompat : a ≡ 1 [MOD Nat.gcd m 4]) :
    ∃ t : ℕ, t ≡ a [MOD m] ∧ t ≡ 1 [MOD 4] ∧ t.Coprime (4 * m) := by
  obtain ⟨t, htm, ht4⟩ := Nat.chineseRemainder' (n := m) (m := 4) hcompat
  have htmcop : t.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, htm.gcd_eq]
    exact ha
  have ht4cop : t.Coprime 4 := by
    rw [Nat.coprime_iff_gcd_eq_one, ht4.gcd_eq]
    decide
  exact ⟨t, htm, ht4, ht4cop.mul_right htmcop⟩

/-- Every admissible invertible class has arbitrarily large semiprimes
with two factors `1 mod 4` and semiprimes with two factors `3 mod 4`.
Both products equal the specified class `a mod m`. -/
theorem admissible_class_semiprime_collision (m a bound : ℕ)
    (hm : 0 < m) (ha : a.Coprime m) (hcompat : a ≡ 1 [MOD Nat.gcd m 4]) :
    ∃ p q r s : ℕ,
      bound < p ∧ p < q ∧ bound < r ∧ r < s ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p % 4 = 1 ∧ q % 4 = 1 ∧ r % 4 = 3 ∧ s % 4 = 3 ∧
      (p * q) % m = a % m ∧ (r * s) % m = a % m ∧
      SumTwoSquares (p * q) ∧ ¬ SumTwoSquares (r * s) := by
  obtain ⟨t, htm, ht4, htunit⟩ := admissible_class_lift ha hcompat
  let : NeZero (4 * m) := ⟨Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hm)⟩
  have htu : IsUnit (t : ZMod (4 * m)) := (ZMod.isUnit_iff_coprime t (4 * m)).mpr htunit
  obtain ⟨p, hpb, hp, hpM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := 1) isUnit_one (max bound 2)
  obtain ⟨q, hpq, hq, hqM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := (t : ZMod (4 * m))) htu p
  obtain ⟨r, hrb, hr, hrM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := -1) isUnit_neg_one (max bound 2)
  obtain ⟨s, hrs, hs, hsM⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := -(t : ZMod (4 * m))) htu.neg r
  have hp4 := mod_four_one_of_cast_one hpM
  have hr4 := mod_four_three_of_cast_neg_one hrM
  have ht4Z : (t : ZMod 4) = 1 := (ZMod.natCast_eq_natCast_iff t 1 4).mpr ht4
  have hq4Z : (q : ZMod 4) = 1 := by
    have hqt : (q : ZMod 4) = (t : ZMod 4) := by
      simpa using congrArg (ZMod.castHom (Nat.dvd_mul_right 4 m) (ZMod 4)) hqM
    exact hqt.trans ht4Z
  have hq4 : q % 4 = 1 := by
    have hv := congrArg ZMod.val hq4Z
    norm_num at hv
    exact hv
  have hs4Z : (s : ZMod 4) = -1 := by
    have hst : (s : ZMod 4) = -(t : ZMod 4) := by
      simpa using congrArg (ZMod.castHom (Nat.dvd_mul_right 4 m) (ZMod 4)) hsM
    simpa [ht4Z] using hst
  have hs4 : s % 4 = 3 := by
    simpa using congrArg ZMod.val hs4Z
  have hpqt : ((p * q : ℕ) : ZMod (4 * m)) = (t : ZMod (4 * m)) := by
    simp [Nat.cast_mul, hpM, hqM]
  have hrst : ((r * s : ℕ) : ZMod (4 * m)) = (t : ZMod (4 * m)) := by
    simp [Nat.cast_mul, hrM, hsM]
  have hpqa : (p * q) % m = a % m := by
    have hprod : p * q ≡ t [MOD 4 * m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hpqt
    exact (hprod.of_mul_left 4).trans htm
  have hrsa : (r * s) % m = a % m := by
    have hprod : r * s ≡ t [MOD 4 * m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hrst
    exact (hprod.of_mul_left 4).trans htm
  refine ⟨p, q, r, s, ?_, hpq, ?_, hrs, hp, hq, hr, hs,
    hp4, hq4, hr4, hs4, hpqa, hrsa, ?_, ?_⟩
  · omega
  · omega
  · exact (semiprime_sum_two_squares_iff hp hq (by omega) (by omega) (by omega)).mpr ⟨hp4, hq4⟩
  · exact semiprime_not_sum_two_squares_of_three hr hs (by omega) hr4

end Crossings
