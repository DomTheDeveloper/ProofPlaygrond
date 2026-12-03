import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! # What the low bits of an odd product reveal about its factors

By Dom the Developer. The negative result fixes the number of observed bits
before choosing the primes. Both primes in each pair may exceed any threshold.
-/
namespace Research.OddProductResidues

theorem odd_square_mod_eight (q : ℤ) (hq : q % 2 = 1) : q * q ≡ 1 [ZMOD 8] := by
  have red : q % 8 ≡ q [ZMOD 2] := (Int.mod_modEq q 8).of_dvd (by decide)
  have parity : (q % 8) % 2 = 1 := (show (q % 8) % 2 = q % 2 from red).trans hq
  have low := Int.emod_nonneg q (by decide : (8 : ℤ) ≠ 0)
  have high := Int.emod_lt_of_pos q (by decide : (0 : ℤ) < 8)
  have residues : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  change (q * q) % 8 = (1 : ℤ) % 8
  rw [Int.mul_emod]
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem cancel_twice (d a q : ℤ) (hq : q * q ≡ 1 [ZMOD d]) :
    a * q * q ≡ a [ZMOD d] := by
  simpa [mul_assoc] using hq.mul_left a

theorem product_class_iff (d p q a : ℤ) (hq : q * q ≡ 1 [ZMOD d]) :
    p * q ≡ a [ZMOD d] ↔ p ≡ a * q [ZMOD d] := by
  constructor
  · intro h
    exact (cancel_twice d p q hq).symm.trans (h.mul_right q)
  · intro h
    exact (h.mul_right q).trans (cancel_twice d a q hq)

theorem all_odd_product_classes_iff (d : ℤ) :
    (∀ p q a : ℤ, q % 2 = 1 →
      (p * q ≡ a [ZMOD d] ↔ p ≡ a * q [ZMOD d])) ↔ d ∣ 8 := by
  constructor
  · intro h
    have hs : (3 : ℤ) * 3 ≡ 1 [ZMOD d] :=
      (h 3 3 1 (by decide)).2 (by simp [Int.ModEq])
    exact hs.symm.dvd
  · intro hd p q a hq
    exact product_class_iff d p q a ((odd_square_mod_eight q hq).of_dvd hd)

theorem signed_classes (d p q : ℤ) (hd : d ∣ 8) (hq : q % 2 = 1) :
    (p * q ≡ 1 [ZMOD d] ↔ p ≡ q [ZMOD d]) ∧
    (p * q ≡ -1 [ZMOD d] ↔ p ≡ -q [ZMOD d]) := by
  have h := (all_odd_product_classes_iff d).2 hd
  exact ⟨by simpa using h p q 1 hq, by simpa using h p q (-1) hq⟩

private theorem choose_prime_pair (m a b B : ℕ) (hm : m ≠ 0)
    (ha : a.Coprime m) (hb : b.Coprime m) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p ≡ a [MOD m] ∧ q ≡ b [MOD m] := by
  obtain ⟨p, hpB, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq B hm ha
  obtain ⟨q, hpq, hq, hqb⟩ := Nat.forall_exists_prime_gt_and_modEq p hm hb
  exact ⟨p, q, hpB, hpq, hp, hq, hpa, hqb⟩

theorem prime_pair_collisions (k B : ℕ) :
    ∃ p q r s : ℕ, (B < p ∧ p < q ∧ B < r ∧ r < s) ∧
      (p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime) ∧
      (p * q) % (2 ^ k) = (r * s) % (2 ^ k) ∧ p % 16 = q % 16 ∧ r % 16 ≠ s % 16 := by
  let m : ℕ := 2 ^ (4 + k)
  have hm : m ≠ 0 := pow_ne_zero _ (by decide)
  have cop (a : ℕ) (ha : a.Coprime 2) : a.Coprime m := ha.pow_right _
  have hd : 16 ∣ m := ⟨2 ^ k, pow_add (2 : ℕ) 4 k⟩
  have hk : 2 ^ k ∣ m := ⟨16, (pow_add (2 : ℕ) 4 k).trans (Nat.mul_comm _ _)⟩
  obtain ⟨p, q, hpB, hpq, hp, hq, hpa, hqa⟩ :=
    choose_prime_pair m 3 35 B hm (cop 3 (by decide)) (cop 35 (by decide))
  obtain ⟨r, s, hrB, hrs, hr, hs, hra, hsa⟩ :=
    choose_prime_pair m 7 15 B hm (cop 7 (by decide)) (cop 15 (by decide))
  have prod : (p * q) % (2 ^ k) = 105 % (2 ^ k) := (hpa.mul hqa).of_dvd hk
  have prod' : (r * s) % (2 ^ k) = 105 % (2 ^ k) := (hra.mul hsa).of_dvd hk
  have hp16 : p % 16 = 3 := hpa.of_dvd hd
  have hq16 : q % 16 = 3 := hqa.of_dvd hd
  have hr16 : r % 16 = 7 := hra.of_dvd hd
  have hs16 : s % 16 = 15 := hsa.of_dvd hd
  exact ⟨p, q, r, s, ⟨hpB, hpq, hrB, hrs⟩, ⟨hp, hq, hr, hs⟩,
    prod.trans prod'.symm, hp16.trans hq16.symm, by omega⟩

theorem no_fixed_low_bit_classifier (k B : ℕ) :
    ¬ ∃ f : ℕ → Bool, ∀ p q : ℕ, B < p → p < q → p.Prime → q.Prime →
      (f ((p * q) % (2 ^ k)) = true ↔ p % 16 = q % 16) := by
  rintro ⟨f, h⟩
  obtain ⟨p, q, r, s, ⟨hpB, hpq, hrB, hrs⟩, ⟨hp, hq, hr, hs⟩, he, hsame, hdiff⟩ :=
    prime_pair_collisions k B
  have yes := (h p q hpB hpq hp hq).2 hsame
  rw [he] at yes
  exact hdiff ((h r s hrB hrs hr hs).1 yes)

end Research.OddProductResidues

#print axioms Research.OddProductResidues.all_odd_product_classes_iff
#print axioms Research.OddProductResidues.no_fixed_low_bit_classifier
