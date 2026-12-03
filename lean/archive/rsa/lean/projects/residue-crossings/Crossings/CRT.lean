module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Lean.Elab.Tactic.Omega

/-!
# Reduction of Lucas recurrences and root sets by the Chinese remainder theorem

Computing a recurrence value commutes with any ring homomorphism. For coprime
moduli this gives the familiar CRT identity. Computing a value, finding a root,
and counting roots are different computational tasks; no cost equivalence is
claimed here.
-/

@[expose] public section

namespace Crossings

/-- Consecutive terms of the Lucas V recurrence, starting with V₀=2, V₁=P. -/
def lucasPair {R : Type*} [Ring R] (P Q : R) : ℕ → R × R
  | 0 => (2, P)
  | n + 1 =>
    let t := lucasPair P Q n
    (t.2, P * t.2 - Q * t.1)

def lucasV {R : Type*} [Ring R] (P Q : R) (n : ℕ) : R :=
  (lucasPair P Q n).1

theorem lucasV_zero {R : Type*} [Ring R] (P Q : R) : lucasV P Q 0 = 2 := rfl

theorem lucasV_one {R : Type*} [Ring R] (P Q : R) : lucasV P Q 1 = P := rfl

theorem lucasV_recurrence {R : Type*} [Ring R] (P Q : R) (n : ℕ) :
    lucasV P Q (n + 2) = P * lucasV P Q (n + 1) - Q * lucasV P Q n := rfl

/-- Every ring homomorphism preserves the complete Lucas recurrence state. -/
theorem map_lucasPair {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (P Q : R) (n : ℕ) :
    Prod.map f f (lucasPair P Q n) = lucasPair (f P) (f Q) n := by
  induction n with
  | zero => exact Prod.ext (map_ofNat f 2) rfl
  | succ n ih =>
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    apply Prod.ext <;>
      simp only [lucasPair, Prod.map_fst, Prod.map_snd, map_sub, map_mul]
    · exact h₂
    · simpa only [Prod.map_fst, Prod.map_snd] using
        congrArg₂ (fun x y => f P * y - f Q * x) h₁ h₂

theorem map_lucasV {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (P Q : R) (n : ℕ) :
    f (lucasV P Q n) = lucasV (f P) (f Q) n := by
  exact congrArg Prod.fst (map_lucasPair f P Q n)

theorem lucasV_product {R S : Type*} [Ring R] [Ring S]
    (P Q : R × S) (k : ℕ) :
    lucasV P Q k = (lucasV P.1 Q.1 k, lucasV P.2 Q.2 k) := by
  apply Prod.ext
  · exact map_lucasV (RingHom.fst R S) P Q k
  · exact map_lucasV (RingHom.snd R S) P Q k

/-- The recurrence evaluated modulo a product maps to its CRT recurrence. -/
theorem lucasV_crt {m n : ℕ} (h : m.Coprime n)
    (P Q : ZMod (m * n)) (k : ℕ) :
    ZMod.chineseRemainder h (lucasV P Q k) =
      lucasV (ZMod.chineseRemainder h P) (ZMod.chineseRemainder h Q) k :=
  map_lucasV (ZMod.chineseRemainder h).toRingHom P Q k

/-- Explicit component form of the Lucas/CRT crossing. -/
theorem lucasV_crt_components {m n : ℕ} (h : m.Coprime n)
    (P Q : ZMod (m * n)) (k : ℕ) :
    ZMod.chineseRemainder h (lucasV P Q k) =
      (lucasV (ZMod.chineseRemainder h P).1 (ZMod.chineseRemainder h Q).1 k,
       lucasV (ZMod.chineseRemainder h P).2 (ZMod.chineseRemainder h Q).2 k) := by
  rw [lucasV_crt, lucasV_product]

/-- A split divisibility witness immediately extracts the corresponding factor.
Primality of q and q ∤ w are enough; the theorem does not construct w. -/
theorem gcd_of_split_witness {p q w : ℕ} (hq : q.Prime)
    (hpw : p ∣ w) (hqw : ¬q ∣ w) :
    Nat.gcd (p * q) w = p := by
  rw [Nat.mul_comm p q]
  exact Nat.gcd_mul_of_coprime_of_dvd (hq.coprime_iff_not_dvd.mpr hqw) hpw

/-- Ring equivalences transport k-th-power solution sets. -/
def powerRootsEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (a : R) (k : ℕ) :
    {x : R // x ^ k = a} ≃ {y : S // y ^ k = e a} where
  toFun x := ⟨e x, by rw [← map_pow, x.property]⟩
  invFun y := ⟨e.symm y, by
    apply e.injective
    rw [map_pow, e.apply_symm_apply, y.property]⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact e.apply_symm_apply y

/-- A root in a product ring is exactly a pair of roots. -/
def productPowerRootsEquiv {R S : Type*} [Ring R] [Ring S]
    (a : R) (b : S) (k : ℕ) :
    {z : R × S // z ^ k = (a, b)} ≃
      ({x : R // x ^ k = a} × {y : S // y ^ k = b}) where
  toFun z :=
    (⟨z.val.1, congrArg Prod.fst z.property⟩,
      ⟨z.val.2, congrArg Prod.snd z.property⟩)
  invFun z := ⟨(z.1.val, z.2.val), by
    apply Prod.ext
    · exact z.1.property
    · exact z.2.property⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by cases z; rfl

/-- The CRT is a bijection on k-th-power roots, including zero divisors. -/
def crtPowerRootsEquiv {m n : ℕ} (h : m.Coprime n)
    (a : ZMod (m * n)) (k : ℕ) :
    {x : ZMod (m * n) // x ^ k = a} ≃
      ({x : ZMod m // x ^ k = (ZMod.chineseRemainder h a).1} ×
       {y : ZMod n // y ^ k = (ZMod.chineseRemainder h a).2}) :=
  (powerRootsEquiv (ZMod.chineseRemainder h) a k).trans
    (productPowerRootsEquiv _ _ k)

/-- Root counts multiply under CRT. This is a cardinality identity, not a
polynomial-time algorithm to obtain either side. -/
theorem crt_power_root_count {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (a : ZMod (m * n)) (k : ℕ) :
    Fintype.card {x : ZMod (m * n) // x ^ k = a} =
      Fintype.card {x : ZMod m // x ^ k = (ZMod.chineseRemainder h a).1} *
      Fintype.card {y : ZMod n // y ^ k = (ZMod.chineseRemainder h a).2} := by
  rw [Fintype.card_congr (crtPowerRootsEquiv h a k), Fintype.card_prod]

/-- When a prime is two modulo three, this exponent extracts every cube root.
There is no nontrivial cubic-residuosity decision problem in this field. -/
theorem cube_root_prime_two_mod_three {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 2) (a : ZMod p) :
    (a ^ ((2 * p - 1) / 3)) ^ 3 = a := by
  have hge : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hexp : (2 * p - 1) / 3 * 3 = (p - 1) + p := by omega
  rw [← pow_mul, hexp, pow_add, ZMod.pow_card, ← pow_succ,
    Nat.sub_add_cancel hge, ZMod.pow_card]

/-- With both prime factors two modulo three, every residue modulo their
product is a cube. This decision predicate is therefore constant on that promise. -/
theorem every_residue_cube {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hcop : p.Coprime q) (hp : p % 3 = 2) (hq : q % 3 = 2)
    (a : ZMod (p * q)) : ∃ x : ZMod (p * q), x ^ 3 = a := by
  let e := ZMod.chineseRemainder hcop
  let x := (e a).1 ^ ((2 * p - 1) / 3)
  let y := (e a).2 ^ ((2 * q - 1) / 3)
  refine ⟨e.symm (x, y), ?_⟩
  apply e.injective
  rw [map_pow, e.apply_symm_apply]
  apply Prod.ext
  · exact cube_root_prime_two_mod_three hp (e a).1
  · exact cube_root_prime_two_mod_three hq (e a).2

end Crossings
