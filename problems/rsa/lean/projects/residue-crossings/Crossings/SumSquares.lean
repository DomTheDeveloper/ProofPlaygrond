module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

/-!
# Sum-of-two-squares information for semiprimes

This file specializes classical sum-of-two-squares results to distinct odd primes.
It establishes arithmetic equivalences only. It makes no claim that the decision
problem is polynomial-time equivalent to factoring.
-/

@[expose] public section

namespace Crossings

/-- Representation as a sum of two squares of natural numbers. -/
def SumTwoSquares (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

/-- Natural and integer representations are equivalent: replace integer
coordinates by their absolute values. -/
theorem sum_two_squares_iff_integer (n : ℕ) :
    SumTwoSquares n ↔ ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, ?_⟩
    exact_mod_cast h
  · rintro ⟨a, b, h⟩
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using h

/-- A distinct prime factor occurs with valuation exactly one in a semiprime. -/
theorem semiprime_prime_valuation {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : padicValNat p (p * q) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [padicValNat.mul hp.ne_zero hq.ne_zero, padicValNat_self,
    padicValNat_primes hne, Nat.add_zero]

/-- A prime congruent to 3 modulo 4 cannot occur once in a sum of two squares. -/
theorem semiprime_not_sum_two_squares_of_three {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp3 : p % 4 = 3) :
    ¬ SumTwoSquares (p * q) := by
  intro h
  have hmem : p ∈ (p * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hv := Nat.eq_sq_add_sq_iff.mp h p hmem hp3
  rw [semiprime_prime_valuation hp hq hne] at hv
  simp at hv

/-- Classical Fermat--Euler characterization for distinct odd prime factors. -/
theorem semiprime_sum_two_squares_iff {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    SumTwoSquares (p * q) ↔ p % 4 = 1 ∧ q % 4 = 1 := by
  constructor
  · intro h
    have hpnot3 : p % 4 ≠ 3 := fun hp3 =>
      semiprime_not_sum_two_squares_of_three hp hq hne hp3 h
    have hqnot3 : q % 4 ≠ 3 := fun hq3 =>
      semiprime_not_sum_two_squares_of_three hq hp hne.symm hq3 (by simpa [mul_comm] using h)
    have hpodd := hp.eq_two_or_odd.resolve_left hp2
    have hqodd := hq.eq_two_or_odd.resolve_left hq2
    exact ⟨(Nat.odd_mod_four_iff.mp hpodd).resolve_right hpnot3,
      (Nat.odd_mod_four_iff.mp hqodd).resolve_right hqnot3⟩
  · rintro ⟨hp1, hq1⟩
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
    obtain ⟨c, d, hcd⟩ := Nat.Prime.sq_add_sq (by omega : q % 4 ≠ 3)
    exact Nat.sq_add_sq_mul hab.symm hcd.symm

/-- Factoring supplies the two residue tests needed to decide representability.
This is an arithmetic specification, not a converse complexity reduction. -/
theorem sum_two_squares_from_factors {n p q : ℕ} (hn : n = p * q)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    SumTwoSquares n ↔ p % 4 = 1 ∧ q % 4 = 1 := by
  subst n
  exact semiprime_sum_two_squares_iff hp hq hne hp2 hq2

end Crossings

namespace Crossings

/-- For an odd squarefree semiprime, representability is exactly the special
quadratic-residuosity question for `-1`. This does not identify decision with
finding a square root. -/
theorem semiprime_sum_two_squares_iff_neg_one_square {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    SumTwoSquares (p * q) ↔ IsSquare (-1 : ZMod (p * q)) := by
  constructor
  · intro h
    have hm := (semiprime_sum_two_squares_iff hp hq hne hp2 hq2).mp h
    let : Fact p.Prime := ⟨hp⟩
    let : Fact q.Prime := ⟨hq⟩
    exact ZMod.isSquare_neg_one_mul ((Nat.coprime_primes hp hq).mpr hne)
      (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
      (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  · exact Nat.eq_sq_add_sq_of_isSquare_mod_neg_one

end Crossings

namespace Crossings

/-- The two classes collide even modulo 128: 65 = 5·13 and 321 = 3·107. -/
theorem concrete_collision_mod_128 :
    SumTwoSquares 65 ∧ ¬ SumTwoSquares 321 ∧ 65 % 128 = 321 % 128 := by
  refine ⟨⟨1, 8, by norm_num⟩, ?_, by norm_num⟩
  simpa using semiprime_not_sum_two_squares_of_three
    (p := 3) (q := 107) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The distinctness hypothesis is essential: the prime square 9 is representable. -/
theorem prime_square_exception : SumTwoSquares (3 * 3) ∧ 3 % 4 = 3 := by
  exact ⟨⟨3, 0, by norm_num⟩, by norm_num⟩

end Crossings
