import Std

set_option autoImplicit false

/-!
# Prime arithmetic for the exact two-path theorem

Byline: Dom the Developer

This standard-library-only file proves existence and uniqueness of a factor
certificate, not a polynomial-time method for finding that certificate.
`IsPrime` is the usual divisor definition. Its Euclid property is proved below,
not included as an extra assumption. Prime squares are included.
-/

namespace BitRouteCore

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Semiprimes include squares of primes. -/
def IsSemiprime (N : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p * q = N

/-- Sorting removes the irrelevant symmetry `(p,q)` versus `(q,p)`. -/
def CanonicalFactors (N : Nat) (pq : Nat × Nat) : Prop :=
  IsPrime pq.1 ∧ IsPrime pq.2 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = N

theorem prime_irreducible {p : Nat} (hp : IsPrime p)
    (a b : Nat) (h : p = a * b) : a = 1 ∨ b = 1 := by
  rcases hp.2 a ⟨b, h⟩ with ha | ha
  · exact Or.inl ha
  · have he : p * 1 = p * b := by simpa [ha] using h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he).symm

/-- Euclid's lemma, derived from the divisor definition using gcd. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · have hb : p ∣ Nat.gcd (p * b) (a * b) :=
      Nat.dvd_gcd ⟨b, rfl⟩ hab
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hb
    exact Or.inr hb
  · have ha := Nat.gcd_dvd_right p a
    rw [hg] at ha
    exact Or.inl ha

theorem factor_options {p q a b : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (he : p * q = a * b) : a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  have hd : p ∣ a * b := ⟨q, he.symm⟩
  have hpos : 0 < p := by have := hp.1; omega
  rcases prime_dvd_mul hp hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hq' : q = k * b :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq k b hq' with h | h
    · subst k; simp at hk; omega
    · subst b; simp at he; omega
  · have hq' : q = a * k :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq a k hq' with h | h
    · exact Or.inl h
    · subst k; simp at hq'; omega

/-- Every ordered proper factor pair of a semiprime is the same pair.
Unlike a squarefree-only statement, this allows `p = q`. -/
theorem ordered_factor_unique {p q u v : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≤ q)
    (hu : 1 < u) (huv : u ≤ v) (he : p * q = u * v) :
    u = p ∧ v = q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  rcases factor_options hp hq he with h | h | h | h
  · omega
  · subst u
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hpp he).symm⟩
  · subst u
    have h' : q * p = q * v := by rw [Nat.mul_comm q p]; exact he
    have hh := Nat.eq_of_mul_eq_mul_left hqq h'
    omega
  · have h' : (p * q) * 1 = (p * q) * v := by simpa [h] using he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) h'
    omega

theorem canonical_factors_unique {N : Nat} {a b : Nat × Nat}
    (ha : CanonicalFactors N a) (hb : CanonicalFactors N b) : a = b := by
  have h := ordered_factor_unique ha.1 ha.2.1 ha.2.2.1
    hb.1.1 hb.2.2.1 (ha.2.2.2.trans hb.2.2.2.symm)
  exact Prod.ext h.1.symm h.2.symm

theorem canonical_factors_exist {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq := by
  obtain ⟨p, q, hp, hq, he⟩ := hN
  by_cases hord : p ≤ q
  · exact ⟨(p, q), hp, hq, hord, he⟩
  · exact ⟨(q, p), hq, hp, by omega, by simpa [Nat.mul_comm] using he⟩

/-- A unique certificate is an existence theorem, not an efficient selector. -/
theorem canonical_factors_exist_unique {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq ∧
      ∀ rs : Nat × Nat, CanonicalFactors N rs → rs = pq := by
  obtain ⟨pq, hpq⟩ := canonical_factors_exist hN
  exact ⟨pq, hpq, fun rs hrs => canonical_factors_unique hrs hpq⟩


#print axioms prime_dvd_mul
#print axioms factor_options
#print axioms canonical_factors_exist_unique

end BitRouteCore
