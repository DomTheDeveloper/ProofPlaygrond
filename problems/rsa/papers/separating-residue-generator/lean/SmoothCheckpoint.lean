import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-power checkpoints on a signed projection

Dom the Developer

The two local points may live in different monoids. Coprimality of their orders
is the hypothesis supplied by the signed projection. A sequence of public
prime-power exponents that sends a nonidentity pair to the identity pair must
visit a checkpoint at which exactly one component is the identity.
-/

namespace SmoothCheckpoint

theorem one_of_coprime_prime_power_divisors {r s ℓ k : ℕ}
    (hcop : r.Coprime s) (hprime : ℓ.Prime)
    (hr : r ∣ ℓ ^ k) (hs : s ∣ ℓ ^ k) : r = 1 ∨ s = 1 := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hprime).mp hr
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hprime).mp hs
  by_cases hi : i = 0
  · exact Or.inl (by simp [hi])
  by_cases hj : j = 0
  · exact Or.inr (by simp [hj])
  exact (hprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop
    (dvd_pow_self ℓ hi) (dvd_pow_self ℓ hj))).elim

variable {G H : Type*} [Monoid G] [Monoid H]

/-- Exactly one local component is the identity. -/
def Separates (x : G) (y : H) : Prop :=
  (x = 1 ∧ y ≠ 1) ∨ (x ≠ 1 ∧ y = 1)

theorem separates_pow_iff (x : G) (y : H) (L : ℕ) :
    Separates (x ^ L) (y ^ L) ↔
      (orderOf x ∣ L ∧ ¬ orderOf y ∣ L) ∨ (¬ orderOf x ∣ L ∧ orderOf y ∣ L) := by
  simp only [Separates, orderOf_dvd_iff_pow_eq_one]

theorem one_identity_before_prime_power {x : G} {y : H} {ℓ k : ℕ}
    (hcop : (orderOf x).Coprime (orderOf y)) (hprime : ℓ.Prime)
    (hx : x ^ (ℓ ^ k) = 1) (hy : y ^ (ℓ ^ k) = 1) : x = 1 ∨ y = 1 := by
  exact (one_of_coprime_prime_power_divisors hcop hprime
    (orderOf_dvd_iff_pow_eq_one.mpr hx)
    (orderOf_dvd_iff_pow_eq_one.mpr hy)).imp orderOf_eq_one_iff.mp orderOf_eq_one_iff.mp

/-- Check the initial point and the point after each successive exponent. -/
def HasCheckpoint (x : G) (y : H) : List ℕ → Prop
  | [] => Separates x y
  | a :: rest => Separates x y ∨ HasCheckpoint (x ^ a) (y ^ a) rest

theorem checkpoint_before_global_identity (blocks : List ℕ) (x : G) (y : H)
    (hcop : (orderOf x).Coprime (orderOf y)) (hstart : ¬ (x = 1 ∧ y = 1))
    (hblocks : ∀ a ∈ blocks, ∃ (ℓ k : ℕ), ℓ.Prime ∧ a = ℓ ^ k)
    (hfinish : x ^ blocks.prod = 1 ∧ y ^ blocks.prod = 1) :
    HasCheckpoint x y blocks := by
  induction blocks generalizing x y with
  | nil =>
    simp only [List.prod_nil, pow_one] at hfinish
    exact (hstart hfinish).elim
  | cons a rest ih =>
    obtain ⟨ℓ, k, hℓ, ha⟩ := hblocks a (List.mem_cons_self ..)
    by_cases hx : x = 1
    · exact Or.inl (Or.inl ⟨hx, fun hy => hstart ⟨hx, hy⟩⟩)
    by_cases hy : y = 1
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    refine Or.inr (ih (x ^ a) (y ^ a)
      (Nat.Coprime.of_dvd (orderOf_pow_dvd a) (orderOf_pow_dvd a) hcop) ?_ ?_ ?_)
    · rintro ⟨hxa, hya⟩
      rw [ha] at hxa hya
      exact (one_identity_before_prime_power hcop hℓ hxa hya).elim hx hy
    · exact fun b hb => hblocks b (List.mem_cons_of_mem _ hb)
    · simpa only [List.prod_cons, pow_mul] using hfinish

end SmoothCheckpoint
