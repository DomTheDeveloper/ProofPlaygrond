import Reverse.Algebra
import Reverse.RouteGeometry
/-!
# Separated prime-pair encoding adds exactly one known flip
Author: Dom the Developer

The bit count is unchanged. All theorems are uniform in the slot width.
-/

namespace ReverseRoutes.Encoding

open ReverseRoutes.Algebra

def raw (n p q : Nat) := 2^n*p+q

def separated (n p q : Nat) := 2^n*p + if q = 2 then 0 else q-1

private theorem xor_one_of_odd (x : Nat) (hx : x % 2 = 1) :
    x ^^^ 1 = x-1 := by
  have hd : (x ^^^ 1) / 2 = x / 2 := by
    rw [Nat.xor_div_two]
    simp
  have hm : (x ^^^ 1) % 2 = 0 := by
    have h := Nat.xor_mod_two_pow (a := x) (b := 1) (n := 1)
    simpa [hx] using h
  have h := Nat.mod_add_div (x ^^^ 1) 2
  omega

private theorem xor_two_of_mod_four (x : Nat) (hx : x % 4 = 2) :
    x ^^^ 2 = x-2 := by
  have hd : (x ^^^ 2) / 4 = x / 4 := by
    have h := Nat.xor_div_two_pow (a := x) (b := 2) (n := 2)
    simpa using h
  have hm : (x ^^^ 2) % 4 = 0 := by
    have h := Nat.xor_mod_two_pow (a := x) (b := 2) (n := 2)
    simpa [hx] using h
  have h := Nat.mod_add_div (x ^^^ 2) 4
  omega

private theorem power_even (n : Nat) (hn : 1 ≤ n) : (2^n) % 2 = 0 := by
  cases n with
  | zero => omega
  | succ k => simp [Nat.pow_succ]

private theorem power_mod_four (n : Nat) (hn : 2 ≤ n) : (2^n) % 4 = 0 := by
  have hsplit : n = (n-2)+2 := by omega
  rw [hsplit, Nat.pow_add]
  simp

/-- For odd smaller factors, separation toggles precisely bit zero. -/
theorem separated_odd_xor (n p q : Nat) (hn : 1 ≤ n) (hq : q % 2 = 1) :
    separated n p q = raw n p q ^^^ 1 := by
  have hqne : q ≠ 2 := by omega
  have hraw : raw n p q % 2 = 1 := by
    simp [raw, Nat.add_mod, Nat.mul_mod, power_even n hn, hq]
  rw [xor_one_of_odd _ hraw]
  simp only [raw, separated, hqne, ite_false]
  omega

/-- At the newly toggled coordinate, the odd product and raw endpoint agree. -/
theorem raw_mask_zero_odd (n p q : Nat) (hn : 1 ≤ n)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    ((p*q) ^^^ raw n p q).testBit 0 = false := by
  simp [raw, Nat.testBit_zero, Nat.mul_mod, Nat.add_mod, power_even n hn, hp, hq]

/-- When q=2, separation toggles precisely bit one. -/
theorem separated_two_xor (n p : Nat) (hn : 2 ≤ n) :
    separated n p 2 = raw n p 2 ^^^ 2 := by
  have hraw : raw n p 2 % 4 = 2 := by
    simp [raw, Nat.add_mod, Nat.mul_mod, power_mod_four n hn]
  rw [xor_two_of_mod_four _ hraw]
  simp [raw, separated]

private theorem testBit_one_of_mod_four (x : Nat) (hx : x % 4 = 2) :
    x.testBit 1 = true := by
  have h := Nat.testBit_mod_two_pow x 2 1
  simpa [hx, show Nat.testBit 2 1 = true from rfl] using h.symm

/-- At bit one, the even product and raw endpoint also agree. -/
theorem raw_mask_one_even (n p : Nat) (hn : 2 ≤ n) (hp : p % 2 = 1) :
    ((p*2) ^^^ raw n p 2).testBit 1 = false := by
  have hprod : (p*2) % 4 = 2 := by omega
  have hraw : raw n p 2 % 4 = 2 := by
    simp [raw, Nat.add_mod, Nat.mul_mod, power_mod_four n hn]
  rw [Nat.testBit_xor, testBit_one_of_mod_four _ hprod,
    testBit_one_of_mod_four _ hraw]
  decide

/-- All-width mask relation for the odd-factor branch. -/
theorem separated_mask_odd (n p q : Nat) (hn : 1 ≤ n)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    ((p*q) ^^^ separated n p q) = (((p*q) ^^^ raw n p q) ^^^ 1) ∧
      ((p*q) ^^^ raw n p q).testBit 0 = false := by
  constructor
  · rw [separated_odd_xor n p q hn hq, Nat.xor_assoc]
  · exact raw_mask_zero_odd n p q hn hp hq

/-- All-width mask relation for the factor-two branch. -/
theorem separated_mask_two (n p : Nat) (hn : 2 ≤ n) (hp : p % 2 = 1) :
    ((p*2) ^^^ separated n p 2) = (((p*2) ^^^ raw n p 2) ^^^ 2) ∧
      ((p*2) ^^^ raw n p 2).testBit 1 = false := by
  constructor
  · rw [separated_two_xor n p hn, Nat.xor_assoc]
  · exact raw_mask_one_even n p hn hp

/-- Hamming distance between the first w bits of two natural-number words. -/
def hamming : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w+1, x, y => hamming w x y + if x.testBit w = y.testBit w then 0 else 1

theorem hamming_congr : ∀ w x y z : Nat,
    (∀ i, i < w → y.testBit i = z.testBit i) → hamming w x y = hamming w x z := by
  intro w
  induction w with
  | zero => intros; rfl
  | succ w ih =>
      intro x y z h
      have hr := ih x y z (fun i hi => h i (by omega))
      simp only [hamming, hr, h w (Nat.lt_succ_self w)]

/-- Flipping a previously agreeing coordinate increases Hamming distance by one. -/
theorem hamming_toggle_agree : ∀ w r x y : Nat,
    r < w → x.testBit r = y.testBit r →
      hamming w x (y ^^^ 2^r) = hamming w x y + 1 := by
  intro w
  induction w with
  | zero => intros; omega
  | succ w ih =>
      intro r x y hr hbit
      by_cases he : r = w
      · subst r
        have hlo : hamming w x (y ^^^ 2^w) = hamming w x y := by
          apply hamming_congr
          intro i hi
          have hne : w ≠ i := by omega
          simp [Nat.testBit_xor, hne]
        simp only [hamming, hlo, Nat.testBit_xor, Nat.testBit_two_pow]
        rw [hbit]
        cases y.testBit w <;> simp
      · have hr' : r < w := by omega
        have hrec := ih r x y hr' hbit
        simp [hamming, hrec, Nat.testBit_xor, he]
        omega

/-- The separated odd-factor encoding costs exactly one additional bit flip. -/
theorem separated_hamming_odd (n p q : Nat) (hn : 1 ≤ n)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    hamming (2*n) (p*q) (separated n p q) =
      hamming (2*n) (p*q) (raw n p q) + 1 := by
  have hbit : (p*q).testBit 0 = (raw n p q).testBit 0 := by
    have h := raw_mask_zero_odd n p q hn hp hq
    simp only [Nat.testBit_xor] at h
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b from by decide) _ _ h
  rw [separated_odd_xor n p q hn hq]
  exact hamming_toggle_agree (2*n) 0 (p*q) (raw n p q) (by omega) hbit

/-- The separated factor-two encoding has the same exact one-flip overhead. -/
theorem separated_hamming_two (n p : Nat) (hn : 2 ≤ n) (hp : p % 2 = 1) :
    hamming (2*n) (p*2) (separated n p 2) =
      hamming (2*n) (p*2) (raw n p 2) + 1 := by
  have hbit : (p*2).testBit 1 = (raw n p 2).testBit 1 := by
    have h := raw_mask_one_even n p hn hp
    simp only [Nat.testBit_xor] at h
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b from by decide) _ _ h
  rw [separated_two_xor n p hn]
  exact hamming_toggle_agree (2*n) 1 (p*2) (raw n p 2) (by omega) hbit

private theorem prime_two_or_odd (p : Nat) (hp : BitRouteCore.IsPrime p) :
    p = 2 ∨ p % 2 = 1 := by
  by_cases ho : p % 2 = 1
  · exact Or.inr ho
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h := hp.2 2 hd
    omega

/-- The selected added bit is determined by N alone. -/
def addedBit (N : Nat) : Nat := if N % 2 = 1 then 0 else 1

/-- Complete prime-pair statement: one computable bit is toggled, and this
bit was absent from the raw mask. -/
theorem separated_extra_bit (n p q : Nat) (hn : 2 ≤ n)
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q) (hqp : q < p) :
    separated n p q = raw n p q ^^^ 2^(addedBit (p*q)) ∧
      ((p*q) ^^^ raw n p q).testBit (addedBit (p*q)) = false := by
  have hpodd : p % 2 = 1 := by
    have h := prime_two_or_odd p hp
    have hqpos := hq.1
    omega
  rcases prime_two_or_odd q hq with hq2 | hqodd
  · subst q
    simp only [addedBit, Nat.mul_mod_left, show ¬ (0 : Nat) = 1 from by decide,
      ite_false, Nat.pow_one]
    exact ⟨separated_two_xor n p hn, raw_mask_one_even n p hn hpodd⟩
  · have hNodd : (p*q) % 2 = 1 := by simp [Nat.mul_mod, hpodd, hqodd]
    simp only [addedBit, hNodd, ite_true, Nat.pow_zero]
    exact ⟨separated_odd_xor n p q (by omega) hqodd,
      raw_mask_zero_odd n p q (by omega) hpodd hqodd⟩

/-- The all-width one-extra-flip theorem for every distinct prime pair. -/
theorem separated_hamming_primes (n p q : Nat) (hn : 2 ≤ n)
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q) (hqp : q < p) :
    hamming (2*n) (p*q) (separated n p q) =
      hamming (2*n) (p*q) (raw n p q) + 1 := by
  have hpodd : p % 2 = 1 := by
    have h := prime_two_or_odd p hp
    have hqpos := hq.1
    omega
  rcases prime_two_or_odd q hq with hq2 | hqodd
  · subst q
    exact separated_hamming_two n p hn hpodd
  · exact separated_hamming_odd n p q (by omega) hpodd hqodd

/-- The fixed-width word, listed from its most significant retained bit. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, x => x.testBit w :: bits w x

@[simp] theorem bits_length (w x : Nat) : (bits w x).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bits, ih]

/-- This numeric bit count is exactly the distance used in the route geometry. -/
theorem hamming_eq_distance (w x y : Nat) :
    hamming w x y = ReverseRoutes.distance (bits w x) (bits w y) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [hamming, bits, ReverseRoutes.distance, ih, Nat.add_comm]

/-- The one-extra-flip identity transfers to actual minimal one-bit paths. -/
theorem separated_shortest_path (n p q : Nat) (hn : 2 ≤ n)
    (hp : BitRouteCore.IsPrime p) (hq : BitRouteCore.IsPrime q) (hqp : q < p) :
    ReverseRoutes.Path (bits (2*n) (p*q)) (bits (2*n) (separated n p q))
      (hamming (2*n) (p*q) (raw n p q) + 1) ∧
    ∀ k, ReverseRoutes.Path (bits (2*n) (p*q)) (bits (2*n) (separated n p q)) k →
      hamming (2*n) (p*q) (raw n p q) + 1 ≤ k := by
  have hd : ReverseRoutes.distance (bits (2*n) (p*q))
      (bits (2*n) (separated n p q)) = hamming (2*n) (p*q) (raw n p q) + 1 := by
    rw [← hamming_eq_distance]
    exact separated_hamming_primes n p q hn hp hq hqp
  have h := ReverseRoutes.shortest_path_optimal (bits (2*n) (p*q))
    (bits (2*n) (separated n p q)) (by simp)
  simpa only [hd] using h

end ReverseRoutes.Encoding
