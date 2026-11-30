import Std

/-! Arithmetic specializations of the two level-one trace identities.
The hypotheses describe the divisor side after listing the four divisors.
The analytic trace formulas themselves are cited in the paper. -/
namespace RSA.SawtoothIII

def upperDivisors (p q : Nat) : Nat :=
  max 1 (p*q) + max q p + max p q + max (p*q) 1

def lowerCubes (p q : Nat) : Nat :=
  (min 1 (p*q))^3 + (min q p)^3 + (min p q)^3 + (min (p*q) 1)^3

theorem upperMoment (p q : Nat) (hq : 0 < q) (hp : q < p) :
    upperDivisors p q = 2 * (p*q + p) := by
  have hn : 1 ≤ p*q := Nat.mul_pos (by omega) hq
  simp [upperDivisors, Nat.max_eq_right hn, Nat.max_eq_left hn,
    Nat.max_eq_right (Nat.le_of_lt hp), Nat.max_eq_left (Nat.le_of_lt hp)]
  omega

theorem lowerMoment (p q : Nat) (hq : 0 < q) (hp : q < p) :
    lowerCubes p q = 2 * (1 + q^3) := by
  have hn : 1 ≤ p*q := Nat.mul_pos (by omega) hq
  simp [lowerCubes, Nat.min_eq_left hn, Nat.min_eq_right hn,
    Nat.min_eq_left (Nat.le_of_lt hp), Nat.min_eq_right (Nat.le_of_lt hp)]
  omega

theorem upperTurn (u n p r : Nat) (h : u = 2*(n+p)) :
    (2*(n+r) < u ↔ r < p) ∧ (u = 2*(n+r) ↔ p = r) ∧
      (u < 2*(n+r) ↔ p < r) := by omega

theorem lowerTurn (v q m : Nat) (h : v = 2*(1+q^3)) :
    (2*(1+m^3) < v ↔ m < q) ∧ (v = 2*(1+m^3) ↔ q = m) ∧
      (v < 2*(1+m^3) ↔ q < m) := by
  rcases Nat.lt_trichotomy q m with hlt | heq | hgt
  · have hc : q^3 < m^3 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · subst q
    omega
  · have hc : m^3 < q^3 := Nat.pow_lt_pow_left hgt (by decide)
    omega

end RSA.SawtoothIII
