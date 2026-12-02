import Std
import Reverse.PrimeFoundation
/-!
# Reverse-route arithmetic
Author: Dom the Developer

Self-contained Lean 4.35.0 formalization. All finite certificates use
kernel reduction (`decide`), not `native_decide`. The arithmetic theorems
below do not assert an efficient factor-selection algorithm.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace ReverseRoutes.Algebra

/-- The first four multiplication-bit identities for odd factors. -/
def LowFour (p q N : Nat) : Prop :=
  N.testBit 0 = true ∧
  N.testBit 1 = (p.testBit 1 ^^ q.testBit 1) ∧
  N.testBit 2 = (p.testBit 2 ^^ q.testBit 2) ∧
  N.testBit 3 = (p.testBit 3 ^^ q.testBit 3 ^^
    ((p.testBit 1 ^^ p.testBit 2) && (q.testBit 1 ^^ q.testBit 2)))

/-- Exhaustive certificate for every pair of residues modulo 16. -/
theorem lowFour_residues : ∀ p q : Fin 16,
    p.val % 2 = 1 → q.val % 2 = 1 →
    LowFour p.val q.val ((p.val * q.val) % 16) := by
  unfold LowFour
  decide

@[simp] private theorem mod16_testBit (x i : Nat) (hi : i < 4) :
    (x % 16).testBit i = x.testBit i := by
  change (x % 2^4).testBit i = x.testBit i
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

/-- Uniform theorem: operand sizes are unrestricted. -/
theorem odd_mul_lowFour (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    LowFour p q (p * q) := by
  have hp16 : (p % 16) % 2 = 1 := by omega
  have hq16 : (q % 16) % 2 = 1 := by omega
  have h := lowFour_residues ⟨p % 16, Nat.mod_lt _ (by decide)⟩
    ⟨q % 16, Nat.mod_lt _ (by decide)⟩ hp16 hq16
  change LowFour (p % 16) (q % 16) (((p % 16) * (q % 16)) % 16) at h
  rw [← Nat.mul_mod] at h
  simpa [LowFour] using h

/-- The first two nontrivial product bits are XORs. -/
theorem odd_mul_bits_one_two (p q : Nat) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (p*q).testBit 1 = (p.testBit 1 ^^ q.testBit 1) ∧
    (p*q).testBit 2 = (p.testBit 2 ^^ q.testBit 2) := by
  have h := odd_mul_lowFour p q hp hq
  exact ⟨h.2.1, h.2.2.1⟩

/-- A finite geometric sum in the integers. -/
def geometric (r : Int) : Nat → Int
  | 0 => 0
  | k+1 => geometric r k + r^k

/-- Exact identity, prior to taking any modulus. -/
theorem geometric_identity (r : Int) (k : Nat) :
    (1-r) * geometric r k = 1-r^k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
      simp only [geometric, Int.pow_succ]
      grind

/-- The explicit residue of the error is divisible by 2^k. -/
theorem odd_geometric_certificate (u : Int) (k : Nat) :
    (1+2*u) * geometric (-2*u) k = 1 + 2^k * (-((-u)^k)) := by
  have h := geometric_identity (-2*u) k
  have hp : (-2*u)^k = 2^k * (-u)^k := by
    calc
      (-2*u)^k = (2*(-u))^k := by congr 1 <;> grind
      _ = 2^k * (-u)^k := Int.mul_pow
  rw [hp] at h
  grind

/-- All-width modular inverse identity for an arbitrary odd integer. -/
theorem odd_geometric_inverse (u : Int) (k : Nat) :
    ((1+2*u) * geometric (-2*u) k) % (2^k) = 1 % (2^k) := by
  rw [odd_geometric_certificate]
  exact Int.add_mul_emod_self_left 1 (2^k) (-((-u)^k))

/-- Multiplying the inverse by N gives an exact modular partner. -/
theorem geometric_partner (N u : Int) (k : Nat) :
    ((1+2*u) * (N * geometric (-2*u) k)) % (2^k) = N % (2^k) := by
  have h := odd_geometric_certificate u k
  have h' : (1+2*u) * (N * geometric (-2*u) k) =
      N + 2^k * (N * (-((-u)^k))) := by grind
  rw [h']
  exact Int.add_mul_emod_self_left N (2^k) (N * (-((-u)^k)))

/-- XORing twice by the same word recovers the original endpoint. -/
theorem xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc]
  simp

/-- The bit mask used for the raw concatenation endpoint. -/
def rawMask (n p q : Nat) : Nat := (p*q) ^^^ (2^n*p+q)

/-- Exact low-field mask identity, valid at any word width. -/
theorem rawMask_low (n p q i : Nat) (hq : q < 2^n) (hi : i < n) :
    (rawMask n p q).testBit i = ((p*q).testBit i ^^ q.testBit i) := by
  simp [rawMask, Nat.testBit_two_pow_mul_add p hq, hi]

/-- Low mask bits one and two equal bits of the larger factor. -/
theorem rawMask_bits_one_two (n p q : Nat) (hn : 3 ≤ n)
    (hqb : q < 2^n) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (rawMask n p q).testBit 1 = p.testBit 1 ∧
    (rawMask n p q).testBit 2 = p.testBit 2 := by
  have h := odd_mul_bits_one_two p q hp hq
  constructor
  · rw [rawMask_low n p q 1 hqb (by omega), h.1]
    simp
  · rw [rawMask_low n p q 2 hqb (by omega), h.2]
    simp

/-- Little-endian Boolean words, interpreted as integers. -/
def wordValue : List Bool → Int
  | [] => 0
  | b :: bs => (b.toNat : Int) + 2 * wordValue bs

/-- Signed coordinate changes, with coefficients determined by the old word. -/
def signedAdjustment : List Bool → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | b :: bs, x :: xs => (1 - 2*(b.toNat : Int))*(x.toNat : Int) +
      2 * signedAdjustment bs xs

/-- All-width signed-mask expansion, without adding a runtime state. -/
theorem signed_mask_identity (bs xs : List Bool) (hlen : bs.length = xs.length) :
    wordValue (List.zipWith Bool.xor bs xs) = wordValue bs + signedAdjustment bs xs := by
  induction bs generalizing xs with
  | nil =>
      cases xs with
      | nil => rfl
      | cons x xs => simp at hlen
  | cons b bs ih =>
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          have htail : bs.length = xs.length := by simpa using hlen
          have h := ih xs htail
          cases b <;> cases x <;> simp_all [wordValue, signedAdjustment, List.zipWith]
          all_goals grind

/-- The product equation in signed-mask coordinates is exactly multiplication. -/
theorem signed_mask_product_equivalence (H L X Y : List Bool)
    (hHX : H.length = X.length) (hLY : L.length = Y.length) (N : Int) :
    (wordValue H + signedAdjustment H X) * (wordValue L + signedAdjustment L Y) = N ↔
      wordValue (List.zipWith Bool.xor H X) * wordValue (List.zipWith Bool.xor L Y) = N := by
  rw [signed_mask_identity H X hHX, signed_mask_identity L Y hLY]

/-- Exactly the Boolean-mask constraints for a sorted proper factor pair.
The halves X,Y are mathematical unknowns, not extra retained data registers. -/
def ValidMask (n N : Nat) (xy : Nat × Nat) : Prop :=
  xy.1 < 2^n ∧ xy.2 < 2^n ∧
  1 < (N % 2^n ^^^ xy.2) ∧
  (N % 2^n ^^^ xy.2) < (N / 2^n ^^^ xy.1) ∧
  (N / 2^n ^^^ xy.1) < 2^n ∧
  (N / 2^n ^^^ xy.1) * (N % 2^n ^^^ xy.2) = N

/-- The raw mask constraints have exactly the advertised solution for primes.
Primality is required only of the promised factors p,q; it is not assumed
separately of a decoded candidate. -/
theorem validMask_iff_canonical (n p q : Nat)
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q)
    (hqp : q < p) (hpb : p < 2^n) (xy : Nat × Nat) :
    ValidMask n (p*q) xy ↔
      xy = ((p*q) / 2^n ^^^ p, (p*q) % 2^n ^^^ q) := by
  have hqb : q < 2^n := Nat.lt_trans hqp hpb
  have hb : 0 < 2^n := Nat.two_pow_pos n
  have hN : p*q < 2^n * 2^n :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right q (Nat.le_of_lt hpb))
      (Nat.mul_lt_mul_of_pos_left hqb hb)
  have hH : (p*q) / 2^n < 2^n := (Nat.div_lt_iff_lt_mul hb).mpr hN
  have hL : (p*q) % 2^n < 2^n := Nat.mod_lt _ hb
  constructor
  · intro h
    rcases h with ⟨_, _, hQ, hQP, _, hprod⟩
    have he : q*p = ((p*q) % 2^n ^^^ xy.2) * ((p*q) / 2^n ^^^ xy.1) := by
      simpa [Nat.mul_comm] using hprod.symm
    have hpair := BitRouteCore.ordered_factor_unique hq hp (Nat.le_of_lt hqp)
      hQ (Nat.le_of_lt hQP) he
    apply Prod.ext
    · have h := congrArg (fun z => (p*q) / 2^n ^^^ z) hpair.2
      simpa only [xor_cancel] using h
    · have h := congrArg (fun z => (p*q) % 2^n ^^^ z) hpair.1
      simpa only [xor_cancel] using h
  · rintro rfl
    simp only [ValidMask, xor_cancel]
    exact ⟨Nat.xor_lt_two_pow hH hpb, Nat.xor_lt_two_pow hL hqb,
      hq.1, hqp, hpb, True.intro⟩

/-- Existence and uniqueness of the valid mask is an all-width theorem. -/
theorem validMask_exists_unique (n p q : Nat)
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q)
    (hqp : q < p) (hpb : p < 2^n) :
    ∃ xy, ValidMask n (p*q) xy ∧ ∀ zw, ValidMask n (p*q) zw → zw = xy := by
  refine ⟨((p*q) / 2^n ^^^ p, (p*q) % 2^n ^^^ q),
    (validMask_iff_canonical n p q hp hq hqp hpb _).mpr rfl, ?_⟩
  intro zw hzw
  exact (validMask_iff_canonical n p q hp hq hqp hpb zw).mp hzw

/-- Decoding the recovered raw endpoint yields both factors. -/
theorem recover_packed_factors (n p q : Nat) (hqb : q < 2^n) :
    ((p*q) ^^^ rawMask n p q) / 2^n = p ∧
    ((p*q) ^^^ rawMask n p q) % 2^n = q := by
  simp only [rawMask, xor_cancel]
  constructor
  · rw [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt hqb]
    simp
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqb]

/-- The Boolean two-variable equation used in the complete N=143 example. -/
theorem example143_equation (a c : Bool) :
    (9 + 2*(a.toNat : Int) + 4*(c.toNat : Int)) *
      (15 - 2*(a.toNat : Int) - 4*(c.toNat : Int)) =
      135 + 8*((a ^^ c).toNat : Int) := by
  cases a <;> cases c <;> decide

/-- Exhaustive exact certificate under the public four-bit bound. -/
theorem example143_factors : ∀ p q : Fin 16,
    1 < q.val → q.val < p.val → p.val*q.val = 143 → p.val = 13 ∧ q.val = 11 := by
  decide

def directSmallQ (N : Nat) : Nat :=
  (N.testBit 0).toNat + 2*(N.testBit 1 ^^ N.testBit 4 ^^ N.testBit 5).toNat +
    4*(N.testBit 5).toNat

def primeBelowEight (p : Nat) : Prop := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

/-- A correct finite equation on all six three-bit prime products. -/
theorem directSmallQ_correct : ∀ p q : Fin 8,
    primeBelowEight p.val → primeBelowEight q.val → q.val < p.val →
    directSmallQ (p.val*q.val) = q.val := by
  unfold primeBelowEight directSmallQ
  decide

/-- Its failure on the next width is also checked by the kernel. -/
theorem directSmallQ_counterexample : directSmallQ 55 = 7 ∧ 11*5 = 55 ∧ 5 < 11 := by
  decide

/-- Every modular partner is the geometric partner, and conversely. -/
theorem geometric_partner_iff (N u q : Int) (k : Nat) :
    ((1+2*u)*q) % (2^k) = N % (2^k) ↔
      q % (2^k) = (N*geometric (-2*u) k) % (2^k) := by
  let S := geometric (-2*u) k
  have hc := odd_geometric_certificate u k
  have hpoly : ((1+2*u)*q)*S = q + 2^k*(q*(-((-u)^k))) := by
    dsimp [S]
    grind
  constructor
  · intro h
    calc
      q % (2^k) = (((1+2*u)*q)*S) % (2^k) := by
        rw [hpoly, Int.add_mul_emod_self_left]
      _ = (N*S) % (2^k) := by
        rw [Int.mul_emod, Int.mul_emod N S, h]
  · intro h
    have h' : ((1+2*u)*q) % (2^k) =
        ((1+2*u)*(N*S)) % (2^k) := by
      rw [Int.mul_emod, Int.mul_emod (1+2*u) (N*S), h]
    exact h'.trans (geometric_partner N u k)

/-- Exact one-bit lifting criterion for every positive even modulus M.
Taking M=2^k, k>=1, gives the reverse-multiplication bit recurrence. -/
theorem binary_lift_iff (M N u v t : Int)
    (hM : 0 < M) (hEven : M % 2 = 0)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hN : N = u*v + M*t) (a b : Bool) :
    (((u + (a.toNat : Int)*M) * (v + (b.toNat : Int)*M) - N) % (M*2) = 0) ↔
      ((a ^^ b).toNat : Int) = t % 2 := by
  have hf : (u + (a.toNat : Int)*M) * (v + (b.toNat : Int)*M) - N =
      M*((a.toNat : Int)*v + (b.toNat : Int)*u +
        (a.toNat : Int)*(b.toNat : Int)*M - t) := by grind
  rw [hf, Int.mul_emod_mul_of_pos _ _ hM, Int.mul_eq_zero]
  have hn : M ≠ 0 := by omega
  simp only [hn, false_or]
  cases a <;> cases b <;> simp_all <;> omega

/-- At each lift, either value of the next first-factor bit has exactly one
compatible partner bit. Therefore low-bit consistency preserves a free bit. -/
theorem binary_lift_unique_partner (M N u v t : Int)
    (hM : 0 < M) (hEven : M % 2 = 0)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hN : N = u*v + M*t) (a : Bool) :
    ∃ b : Bool,
      (((u + (a.toNat : Int)*M) * (v + (b.toNat : Int)*M) - N) % (M*2) = 0) ∧
      ∀ c : Bool,
        (((u + (a.toNat : Int)*M) * (v + (c.toNat : Int)*M) - N) % (M*2) = 0) → c = b := by
  have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
  simp only [binary_lift_iff M N u v t hM hEven hu hv hN]
  cases a <;> rcases ht with ht | ht
  · refine ⟨false, by simp [ht], ?_⟩
    intro c hc
    cases c <;> simp_all
  · refine ⟨true, by simp [ht], ?_⟩
    intro c hc
    cases c <;> simp_all
  · refine ⟨true, by simp [ht], ?_⟩
    intro c hc
    cases c <;> simp_all
  · refine ⟨false, by simp [ht], ?_⟩
    intro c hc
    cases c <;> simp_all

/-- The exact reverse-multiplication recurrence at any positive bit depth. -/
theorem dyadic_lift_iff (k : Nat) (hk : 0 < k) (N u v : Int)
    (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hcompat : (N-u*v) % (2^k) = 0) (a b : Bool) :
    (((u + (a.toNat : Int)*2^k) * (v + (b.toNat : Int)*2^k) - N) % (2^(k+1)) = 0) ↔
      ((a ^^ b).toNat : Int) = ((N-u*v) / (2^k)) % 2 := by
  have hM : 0 < (2 : Int)^k := Int.pow_pos (by decide)
  have hEven : ((2 : Int)^k) % 2 = 0 := by
    cases k with
    | zero => omega
    | succ j => simp [Int.pow_succ]
  have ht := Int.mul_ediv_cancel_of_emod_eq_zero hcompat
  have hN : N = u*v + (2^k)*((N-u*v)/(2^k)) := by omega
  simpa only [Int.pow_succ] using
    binary_lift_iff (2^k) N u v ((N-u*v)/(2^k)) hM hEven hu hv hN a b

end ReverseRoutes.Algebra
