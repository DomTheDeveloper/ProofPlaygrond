import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Reverse multiplication: exact graph identities

Public byline: Dom the Developer.

These are arithmetic and finite-graph theorems. No complexity bound for finding
an accepting route is assumed or asserted by this module.
-/

namespace PrimeGraph.BitGraph

def Congruent (m x y : ℤ) : Prop := m ∣ x - y

theorem multiplication_expansion (P Q m X Y : ℤ) :
    (P + m * X) * (Q + m * Y) =
      P * Q + m * (Q * X + P * Y) + m ^ 2 * (X * Y) := by
  ring

/-- A block of product bits is exactly a linear carry congruence. -/
theorem block_carry_iff (P Q m X Y h : ℤ) (hm : m ≠ 0) :
    Congruent (m * m) ((P + m * X) * (Q + m * Y)) (P * Q + m * h) ↔
      Congruent m (Q * X + P * Y) h := by
  unfold Congruent
  have he : (P + m * X) * (Q + m * Y) - (P * Q + m * h) =
      m * (Q * X + P * Y - h + m * (X * Y)) := by ring
  rw [he]
  constructor
  · rintro ⟨k, hk⟩
    have hc : Q * X + P * Y - h + m * (X * Y) = m * k := by
      apply mul_left_cancel₀ hm
      calc
        m * (Q * X + P * Y - h + m * (X * Y)) = m * m * k := hk
        _ = m * (m * k) := by ring
    refine ⟨k - X * Y, ?_⟩
    nlinarith [hc]
  · rintro ⟨k, hk⟩
    refine ⟨k + X * Y, ?_⟩
    rw [hk]
    ring

/-- The product of residue lifts determines the parity of their two new bits. -/
theorem bit_lift_iff (u v m h e f : ℤ) (hm : m ≠ 0)
    (hu : Odd u) (hv : Odd v) (hmEven : Even m) :
    Congruent (2 * m) ((u + e * m) * (v + f * m)) (u * v + m * h) ↔
      Congruent 2 (e + f) h := by
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  rcases hmEven with ⟨c, hc⟩
  unfold Congruent
  have he : (u + e * m) * (v + f * m) - (u * v + m * h) =
      m * (e + f - h + 2 * (e * b + f * a + c * e * f)) := by
    rw [ha, hb, hc]
    ring
  rw [he]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : e + f - h + 2 * (e * b + f * a + c * e * f) = 2 * k := by
      apply mul_left_cancel₀ hm
      calc
        m * (e + f - h + 2 * (e * b + f * a + c * e * f)) = 2 * m * k := hk
        _ = m * (2 * k) := by ring
    refine ⟨k - (e * b + f * a + c * e * f), ?_⟩
    linarith [hk']
  · rintro ⟨k, hk⟩
    refine ⟨k + (e * b + f * a + c * e * f), ?_⟩
    rw [hk]
    ring

def bitVal (b : Bool) : ℤ := if b then 1 else 0

def CompatibleBit (h : ℤ) (e f : Bool) : Prop :=
  (bitVal e + bitVal f) % 2 = h % 2

def nextPairs (h : ℤ) : Finset (Bool × Bool) :=
  ({(false, false), (false, true), (true, false), (true, true)} : Finset (Bool × Bool)).filter
    (fun ef => (bitVal ef.1 + bitVal ef.2) % 2 = h % 2)

theorem nextPairs_even (h : ℤ) (hh : h % 2 = 0) :
    nextPairs h = {(false, false), (true, true)} := by
  ext ⟨e, f⟩
  cases e <;> cases f <;> simp [nextPairs, bitVal, hh]

theorem nextPairs_odd (h : ℤ) (hh : h % 2 = 1) :
    nextPairs h = {(false, true), (true, false)} := by
  ext ⟨e, f⟩
  cases e <;> cases f <;> simp [nextPairs, bitVal, hh]

theorem exactly_two_next_pairs (h : ℤ) : (nextPairs h).card = 2 := by
  rcases Int.emod_two_eq_zero_or_one h with hh | hh
  · rw [nextPairs_even h hh]
    decide
  · rw [nextPairs_odd h hh]
    decide

theorem compatibleBit_iff_congruent (h : ℤ) (e f : Bool) :
    CompatibleBit h e f ↔ Congruent 2 (bitVal e + bitVal f) h := by
  unfold CompatibleBit Congruent
  omega

/-- Exactly the displayed two bit pairs are valid product lifts. -/
theorem bit_lift_mem_nextPairs (u v m h : ℤ) (e f : Bool)
    (hm : m ≠ 0) (hu : Odd u) (hv : Odd v) (hmEven : Even m) :
    Congruent (2 * m)
      ((u + bitVal e * m) * (v + bitVal f * m)) (u * v + m * h) ↔
      (e, f) ∈ nextPairs h := by
  rw [bit_lift_iff u v m h (bitVal e) (bitVal f) hm hu hv hmEven]
  have hmem : (e, f) ∈ ({(false, false), (false, true), (true, false), (true, true)} : Finset (Bool × Bool)) := by
    cases e <;> cases f <;> simp
  simp only [nextPairs, Finset.mem_filter, hmem, true_and]
  exact (compatibleBit_iff_congruent h e f).symm

/-- Every common direction divisor preserves the projected carry phase. -/
theorem projected_carry (m R H X Y alpha beta g : ℤ)
    (hcarry : Congruent m (X + R * Y) H)
    (hgm : g ∣ m) (hgdir : g ∣ alpha * R - beta) :
    Congruent g (alpha * X + beta * Y) (alpha * H) := by
  rcases hcarry with ⟨k, hk⟩
  rcases hgm with ⟨t, ht⟩
  rcases hgdir with ⟨s, hs⟩
  refine ⟨alpha * t * k - s * Y, ?_⟩
  calc
    alpha * X + beta * Y - alpha * H =
      alpha * (X + R * Y - H) - (alpha * R - beta) * Y := by ring
    _ = alpha * (m * k) - (g * s) * Y := by rw [hk, hs]
    _ = g * (alpha * t * k - s * Y) := by rw [ht]; ring

/-- An inverse certificate normalizes the carry equation without losing solutions.
    The displayed coefficients may be reduced modulo m afterwards. -/
theorem normalize_carry_iff (m P Q h X Y s : ℤ)
    (hunit : Congruent m (Q * s) 1) :
    Congruent m (Q * X + P * Y) h ↔
      Congruent m (X + (P * s) * Y) (h * s) := by
  rcases hunit with ⟨t, ht⟩
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨s * k - t * X, ?_⟩
    calc
      X + (P * s) * Y - h * s =
        s * (Q * X + P * Y - h) - (Q * s - 1) * X := by ring
      _ = s * (m * k) - (m * t) * X := by rw [hk, ht]
      _ = m * (s * k - t * X) := by ring
  · rintro ⟨k, hk⟩
    refine ⟨Q * k - t * (P * Y - h), ?_⟩
    calc
      Q * X + P * Y - h =
        Q * (X + (P * s) * Y - h * s) - (Q * s - 1) * (P * Y - h) := by ring
      _ = Q * (m * k) - (m * t) * (P * Y - h) := by rw [hk, ht]
      _ = m * (Q * k - t * (P * Y - h)) := by ring

theorem normalized_block_carry_iff (P Q m X Y h s : ℤ) (hm : m ≠ 0)
    (hunit : Congruent m (Q * s) 1) :
    Congruent (m * m) ((P + m * X) * (Q + m * Y)) (P * Q + m * h) ↔
      Congruent m (X + (P * s) * Y) (h * s) :=
  (block_carry_iff P Q m X Y h hm).trans (normalize_carry_iff m P Q h X Y s hunit)

/-- A product fibre in any group is parametrized by either coordinate. -/
def productFibreEquiv (G : Type*) [Group G] (n : G) :
    {xy : G × G // xy.1 * xy.2 = n} ≃ G where
  toFun xy := xy.val.1
  invFun x := ⟨(x, x⁻¹ * n), by simp⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change xy.val.1⁻¹ * n = xy.val.2
      calc
        xy.val.1⁻¹ * n = xy.val.1⁻¹ * (xy.val.1 * xy.val.2) :=
          congrArg (fun z => xy.val.1⁻¹ * z) xy.property.symm
        _ = xy.val.2 := by simp
  right_inv x := rfl

theorem product_fibre_card (G : Type*) [Group G] [Fintype G]
    (n : G) [Fintype {xy : G × G // xy.1 * xy.2 = n}] :
    Fintype.card {xy : G × G // xy.1 * xy.2 = n} = Fintype.card G :=
  Fintype.card_congr (productFibreEquiv G n)

/-- The complete dyadic residue layer has exponential width in its bit depth.
    Units modulo a power of two are precisely its odd residue classes. -/
theorem binary_unit_fibre_card (r : ℕ) (n : (ZMod (2 ^ (r + 1)))ˣ) :
    Fintype.card
      {xy : (ZMod (2 ^ (r + 1)))ˣ × (ZMod (2 ^ (r + 1)))ˣ // xy.1 * xy.2 = n}
      = 2 ^ r := by
  rw [product_fibre_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two]
  simp

def PrimeEndpoint (N x y : ℕ) : Prop := Nat.Prime x ∧ Nat.Prime y ∧ x * y = N

theorem prime_endpoint_iff (p q x y : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    PrimeEndpoint (p * q) x y ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  constructor
  · rintro ⟨hx, hy, hxy⟩
    have hxd : x ∣ p * q := by rw [← hxy]; exact dvd_mul_right x y
    rcases hx.dvd_mul.mp hxd with hxp | hxq
    · have hxp' : x = p := (Nat.prime_dvd_prime_iff_eq hx hp).mp hxp
      subst x
      exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos hxy⟩
    · have hxq' : x = q := (Nat.prime_dvd_prime_iff_eq hx hq).mp hxq
      subst x
      have hy' : y = p := Nat.eq_of_mul_eq_mul_left hq.pos (by simpa [Nat.mul_comm] using hxy)
      exact Or.inr ⟨rfl, hy'⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · rw [hx, hy]
      exact ⟨hp, hq, rfl⟩
    · rw [hx, hy]
      exact ⟨hq, hp, Nat.mul_comm q p⟩

theorem oriented_endpoint_unique (p q x y : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : q < p)
    (hxy : PrimeEndpoint (p * q) x y) (horder : y < x) : x = p ∧ y = q := by
  rcases (prime_endpoint_iff p q x y hp hq).mp hxy with h | ⟨rfl, rfl⟩
  · exact h
  · omega

/-- Primality need not be assumed for the recovered factors: every nontrivial
    factor pair of a semiprime is one of the two oriented prime pairs. -/
theorem semiprime_factor_pair_iff (p q a b : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (ha : 1 < a) (hb : 1 < b) :
    a * b = p * q ↔ (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  constructor
  · intro hab
    have hpd : p ∣ a * b := by rw [hab]; exact dvd_mul_right p q
    rcases hp.dvd_mul.mp hpd with hpa | hpb
    · rcases hpa with ⟨k, hak⟩
      have hkb : k * b = q := Nat.eq_of_mul_eq_mul_left hp.pos (by
        calc
          p * (k * b) = (p * k) * b := by ring
          _ = p * q := by rw [← hak]; exact hab)
      have hbd : b ∣ q := by rw [← hkb]; exact dvd_mul_left b k
      have hbq : b = q := (Nat.dvd_prime_two_le hq (by omega)).mp hbd
      have hap : a = p := Nat.eq_of_mul_eq_mul_left hq.pos (by
        calc
          q * a = a * q := Nat.mul_comm q a
          _ = p * q := by simpa [hbq] using hab
          _ = q * p := Nat.mul_comm p q)
      exact Or.inl ⟨hap, hbq⟩
    · rcases hpb with ⟨k, hbk⟩
      have hak : a * k = q := Nat.eq_of_mul_eq_mul_left hp.pos (by
        calc
          p * (a * k) = a * (p * k) := by ring
          _ = p * q := by rw [← hbk]; exact hab)
      have had : a ∣ q := by rw [← hak]; exact dvd_mul_right a k
      have haq : a = q := (Nat.dvd_prime_two_le hq (by omega)).mp had
      have hbp : b = p := Nat.eq_of_mul_eq_mul_left hq.pos (by
        calc
          q * b = p * q := by simpa [haq] using hab
          _ = q * p := Nat.mul_comm p q)
      exact Or.inr ⟨haq, hbp⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Nat.mul_comm _ _

theorem nontrivial_oriented_pair_unique (p q a b : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : q < p)
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = p * q) (horder : b < a) :
    a = p ∧ b = q := by
  rcases (semiprime_factor_pair_iff p q a b hp hq ha hb).mp hab with h | ⟨rfl, rfl⟩
  · exact h
  · omega

end PrimeGraph.BitGraph
