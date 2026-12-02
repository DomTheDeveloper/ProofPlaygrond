import Bridge.Roots
import Mathlib.Data.Nat.Prime.Defs

namespace Bridge.Switch

structure Side where
  u : ℤ
  v : ℤ
  e : ℤ
  s : ℤ -- the other root, as a canonical integer

structure Choice where
  base : ℕ
  exponent : ℕ
  low : Side  -- the true residue is the lower root
  high : Side -- the true residue is the higher root

def modulus (c : Choice) : ℤ := (c.base : ℤ)^c.exponent

def agrees (p q H : ℤ) (c : Choice) (d : Side) : Prop :=
  0<d.u ∧ d.u≤H ∧ d.u%2=1 ∧ 0<d.v ∧ d.v≤H ∧ d.v%2=1 ∧
  -H≤d.e ∧ d.e≤H ∧ d.e%4=0 ∧
  ¬(c.base:ℤ) ∣ d.u ∧ ¬(c.base:ℤ) ∣ d.v ∧ ¬(c.base:ℤ) ∣ p ∧
  ¬(c.base:ℤ) ∣ d.s ∧ ¬(c.base:ℤ) ∣ 2*d.u*p-d.e ∧
  modulus c ∣ d.u*p-d.v*q-d.e ∧ modulus c ∣ d.u*d.s+d.u*p-d.e ∧
  0≤d.s ∧ d.s<modulus c

instance (p q H : ℤ) (c : Choice) (d : Side) : Decidable (agrees p q H c d) := by
  unfold agrees; infer_instance

def switchable (p q H : ℤ) (c : Choice) : Prop :=
  c.base.Prime ∧ 0<c.exponent ∧ agrees p q H c c.low ∧ agrees p q H c c.high ∧
  c.high.s < p % modulus c ∧ p % modulus c < c.low.s

instance (p q H : ℤ) (c : Choice) : Decidable (switchable p q H c) := by
  unfold switchable; infer_instance

theorem two_roots {p q H : ℤ} {c : Choice} {d : Side} (prime : c.base.Prime)
    (hd : agrees p q H c d) (x : ℤ) :
    modulus c ∣ d.u*x^2-d.e*x-d.v*(p*q) ↔
    modulus c ∣ x-p ∨ modulus c ∣ x-d.s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_,_,_,hder,htrue,hother,_,_⟩ := hd
  have hp := Nat.prime_iff_prime_int.mp prime
  have hcop : IsCoprime (modulus c) d.u :=
    (hp.irreducible.coprime_iff_not_dvd.mpr hu).pow_left
  apply (Bridge.simple_branches hp c.exponent htrue hder x).trans
  apply or_congr_right
  change modulus c ∣ d.u*x+d.u*p-d.e ↔ modulus c ∣ x-d.s
  constructor
  · intro h
    apply hcop.dvd_of_dvd_mul_left
    convert dvd_sub h hother using 1
    ring
  · intro h
    convert dvd_add (dvd_mul_of_dvd_right h d.u) hother using 1
    ring

/-- A bit independently selects which side of the two sorted roots contains p. -/
theorem every_word {p q H : ℤ} (cs : List Choice)
    (valid : ∀ c∈cs, switchable p q H c) (word : ℕ → Bool) (c : Choice) (hc : c∈cs) :
    ∃ d : Side, agrees p q H c d ∧ (d.s < p % modulus c ↔ word c.base = true) ∧
      (∀ x : ℤ, modulus c ∣ d.u*x^2-d.e*x-d.v*(p*q) ↔
        modulus c ∣ x-p ∨ modulus c ∣ x-d.s) := by
  obtain ⟨hprime,_,hl,hh,hle,hhi⟩ := valid c hc
  cases h : word c.base with
  | false => exact ⟨c.low,hl,by simp [not_lt_of_ge hhi.le],two_roots hprime hl⟩
  | true => exact ⟨c.high,hh,by simp [hle],two_roots hprime hh⟩

/-- The two unsigned quadratic root sets intersect exactly at p modulo the prime power. -/
theorem unique_intersection {p q H : ℤ} {c : Choice} (h : switchable p q H c) (x : ℤ) :
    (modulus c ∣ c.low.u*x^2-c.low.e*x-c.low.v*(p*q) ∧
     modulus c ∣ c.high.u*x^2-c.high.e*x-c.high.v*(p*q)) ↔ modulus c ∣ x-p := by
  obtain ⟨prime,_,hl,hh,le₁,le₂⟩ := h
  rw [two_roots prime hl, two_roots prime hh]
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases h₁ with h₁|h₁
    · exact h₁
    rcases h₂ with h₂|h₂
    · exact h₂
    have hlmod : x % modulus c = c.low.s % modulus c :=
      (Int.modEq_iff_dvd.mpr (by simpa using (dvd_neg.mpr h₁) : modulus c ∣ c.low.s-x))
    have hhmod : x % modulus c = c.high.s % modulus c :=
      (Int.modEq_iff_dvd.mpr (by simpa using (dvd_neg.mpr h₂) : modulus c ∣ c.high.s-x))
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ll,lu⟩ := hl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl₀,hu⟩ := hh
    rw [Int.emod_eq_of_lt ll lu] at hlmod
    rw [Int.emod_eq_of_lt hl₀ hu] at hhmod
    omega
  · intro h; exact ⟨.inl h,.inl h⟩

end Bridge.Switch
