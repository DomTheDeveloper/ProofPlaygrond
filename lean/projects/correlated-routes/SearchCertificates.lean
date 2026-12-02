import BitRouteCore

set_option autoImplicit false

/-!
# Arithmetic facts used by the bounded N-only bit search

Byline: Dom the Developer

These are general number-theoretic proofs of the two terminal certificates and
of sound pruning conditions. They are not a verification of Python execution
or a bound on the number of recursive search calls.
-/

namespace SearchCertificates

open BitRouteCore

def ProperPair (N : Nat) (ab : Nat × Nat) : Prop :=
  1 < ab.1 ∧ 1 < ab.2 ∧ ab.1 * ab.2 = N

/-- A semiprime has precisely its two ordered nontrivial factor certificates,
which coincide for a prime square. -/
theorem proper_pair_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (a b : Nat) :
    ProperPair (p * q) (a, b) ↔
      (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  change (1 < a ∧ 1 < b ∧ a * b = p * q) ↔ _
  constructor
  · rintro ⟨ha, hb, he⟩
    have hpp : 0 < p := by have := hp.1; omega
    have hqq : 0 < q := by have := hq.1; omega
    rcases factor_options hp hq he.symm with h | h | h | h
    · omega
    · subst a
      exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hpp he⟩
    · subst a
      have he' : q * b = q * p := by simpa [Nat.mul_comm p q] using he
      exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hqq he'⟩
    · have he' : (p * q) * b = (p * q) * 1 := by simpa [h] using he
      have hbone := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) he'
      omega
  · intro h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a; subst b
      exact ⟨hp.1, hq.1, rfl⟩
    · subst a; subst b
      exact ⟨hq.1, hp.1, Nat.mul_comm q p⟩

theorem distinct_prime_pairs_give_two_certificates {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    (p, q) ≠ (q, p) ∧ ProperPair (p * q) (p, q) ∧
    ProperPair (p * q) (q, p) ∧
    ∀ ab : Nat × Nat, ProperPair (p * q) ab ↔ ab = (p, q) ∨ ab = (q, p) := by
  refine ⟨?_, ⟨hp.1, hq.1, rfl⟩, ⟨hq.1, hp.1, Nat.mul_comm q p⟩, ?_⟩
  · intro h
    exact hpq (congrArg Prod.fst h)
  · rintro ⟨a, b⟩
    simpa only [Prod.mk.injEq] using proper_pair_iff hp hq a b

theorem prime_square_has_one_certificate {p : Nat} (hp : IsPrime p)
    (ab : Nat × Nat) : ProperPair (p * p) ab ↔ ab = (p, p) := by
  rcases ab with ⟨a, b⟩
  simpa only [or_self, Prod.mk.injEq] using proper_pair_iff hp hp a b

/-- Any feasible completion lies between the partial assignment's product
bounds. A branch violating either bound cannot contain a solution. -/
theorem product_interval_filter_is_sound {a b A B p q N : Nat}
    (ha : a ≤ p) (hpA : p ≤ A) (hb : b ≤ q) (hqB : q ≤ B)
    (hprod : p * q = N) : a * b ≤ N ∧ N ≤ A * B := by
  constructor
  · simpa [hprod] using Nat.mul_le_mul ha hb
  · simpa [hprod] using Nat.mul_le_mul hpA hqB

/-- A fully known low-bit prefix fixes the corresponding product residue.
This fact alone makes no promise about higher product bits. -/
theorem low_product_residue_filter_is_sound {p q a b modulus : Nat}
    (ha : p % modulus = a % modulus) (hb : q % modulus = b % modulus) :
    (p * q) % modulus = (a * b) % modulus := by
  calc
    (p * q) % modulus = ((p % modulus) * (q % modulus)) % modulus :=
      Nat.mul_mod p q modulus
    _ = ((a % modulus) * (b % modulus)) % modulus := by rw [ha, hb]
    _ = (a * b) % modulus := (Nat.mul_mod a b modulus).symm

#print axioms proper_pair_iff
#print axioms product_interval_filter_is_sound
#print axioms low_product_residue_filter_is_sound

end SearchCertificates
