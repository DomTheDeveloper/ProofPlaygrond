import Reverse.PrimeFoundation
import Reverse.RouteGeometry
/-! Composite-sentinel factor encodings, by Dom the Developer.
These endpoint representations retain both factors in the same word.
They do not assert an efficient uniform product-to-factor router. -/

set_option autoImplicit false
namespace ReverseSentinel
open BitRouteCore

def code (c q : Nat) : Nat := if q = 2 then c else q-1
def decode (c a : Nat) : Nat := if a = c then 2 else a+1
def packed (b c p q : Nat) : Nat := b*p + code c q

theorem prime_two_or_odd (p : Nat) (hp : IsPrime p) :
    p = 2 ∨ p % 2 = 1 := by
  by_cases ho : p % 2 = 1
  · exact Or.inr ho
  · have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have h := hp.2 2 hd
    omega

theorem decode_code (c q : Nat) (hc : ¬ IsPrime (c+1)) (hq : IsPrime q) :
    decode c (code c q) = q := by
  by_cases hq2 : q = 2
  · simp [code, decode, hq2]
  · have hne : q-1 ≠ c := by
      intro he
      have heq : q = c+1 := by have := hq.1; omega
      exact hc (heq ▸ hq)
    simp only [code, hq2, ite_false, decode, hne]
    have := hq.1
    omega

theorem code_injective_on_primes (c q r : Nat) (hc : ¬ IsPrime (c+1))
    (hq : IsPrime q) (hr : IsPrime r) (he : code c q = code c r) : q = r := by
  have h := congrArg (decode c) he
  simpa only [decode_code c q hc hq, decode_code c r hc hr] using h

theorem code_lt (b c q : Nat) (hc : c < b) (hq : q < b) : code c q < b := by
  unfold code
  split <;> omega

theorem code_even (c q : Nat) (hc : c % 2 = 0) (hq : IsPrime q) :
    code c q % 2 = 0 := by
  rcases prime_two_or_odd q hq with hq2 | ho
  · simp [code, hq2, hc]
  · have hq2 : q ≠ 2 := by omega
    simp only [code, hq2, ite_false]
    omega

theorem packed_mod (b c p q : Nat) (hc : c < b) (hq : q < b) :
    packed b c p q % b = code c q := by
  have hlt := code_lt b c q hc hq
  simp [packed, Nat.add_mod, Nat.mod_eq_of_lt hlt]

theorem packed_div (b c p q : Nat) (hc : c < b) (hq : q < b) :
    packed b c p q / b = p := by
  have hb : 0 < b := by omega
  have hlt := code_lt b c q hc hq
  simp [packed, Nat.mul_add_div hb, Nat.div_eq_of_lt hlt]

theorem unpack (b c p q : Nat) (hc : c < b) (hn : ¬ IsPrime (c+1))
    (hq : q < b) (hqp : IsPrime q) :
    packed b c p q / b = p ∧ decode c (packed b c p q % b) = q := by
  exact ⟨packed_div b c p q hc hq,
    by rw [packed_mod b c p q hc hq]; exact decode_code c q hn hqp⟩

theorem packed_lt_square (b c p q : Nat) (hc : c < b) (hp : p < b)
    (hq : q < b) : packed b c p q < b*b := by
  have hlt := code_lt b c q hc hq
  have hmul := Nat.mul_le_mul_left b (show p+1 ≤ b by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hmul
  unfold packed
  omega

theorem packed_even (b c p q : Nat) (hb : b % 2 = 0) (hc : c % 2 = 0)
    (hq : IsPrime q) : packed b c p q % 2 = 0 := by
  simp [packed, Nat.add_mod, Nat.mul_mod, hb, code_even c q hc hq]

theorem packed_injective_on_prime_pairs (b c p q r s : Nat)
    (hc : c < b) (hn : ¬ IsPrime (c+1))
    (hq : q < b) (hs : s < b) (hqp : IsPrime q) (hsp : IsPrime s)
    (he : packed b c p q = packed b c r s) : p = r ∧ q = s := by
  have hdiv := congrArg (fun x => x / b) he
  have hmod := congrArg (fun x => decode c (x % b)) he
  have hu := unpack b c p q hc hn hq hqp
  have hv := unpack b c r s hc hn hs hsp
  exact ⟨by simpa only [hu.1, hv.1] using hdiv,
    by simpa only [hu.2, hv.2] using hmod⟩

theorem packed_not_product (b c p q r s : Nat)
    (_hbpos : 0 < b) (hb : b % 2 = 0) (hc : c % 2 = 0)
    (hqp : IsPrime q) (hqporder : q < p)
    (hrp : IsPrime r) (hsp : IsPrime s) (hsr : s < r) (hrb : r < b) :
    packed b c p q ≠ r*s := by
  have hp3 : 3 ≤ p := by have := hqp.1; omega
  have hlow : 3*b ≤ packed b c p q := by
    have hm := Nat.mul_le_mul_left b hp3
    unfold packed
    omega
  have hre : r % 2 = 1 := by
    rcases prime_two_or_odd r hrp with h | h
    · have := hsp.1; omega
    · exact h
  intro he
  rcases prime_two_or_odd s hsp with hs2 | hso
  · have hu : r*2 < 2*b := by omega
    rw [hs2] at he
    omega
  · have hodd : (r*s)%2=1 := by simp [Nat.mul_mod, hre, hso]
    have heven := packed_even b c p q hb hc hqp
    omega

theorem twenty_seven_not_prime : ¬ IsPrime 27 := by
  intro h
  have hd := h.2 3 (by decide)
  omega

theorem nine_not_prime : ¬ IsPrime 9 := by
  intro h
  have hd := h.2 3 (by decide)
  omega

theorem sentinel26_decodes (q : Nat) (hq : IsPrime q) :
    decode 26 (code 26 q) = q :=
  decode_code 26 q twenty_seven_not_prime hq

theorem sentinel8_decodes (q : Nat) (hq : IsPrime q) :
    decode 8 (code 8 q) = q :=
  decode_code 8 q nine_not_prime hq

theorem prime_to_trial (p : Nat) (hp : IsPrime p) : ReverseRoutes.TrialPrime p := by
  refine ⟨by have := hp.1; omega, ?_⟩
  intro d hd hzero
  have hv := hp.2 d.val (Nat.dvd_of_mod_eq_zero hzero)
  have hb := d.isLt
  omega

theorem sentinel26_fits_every_width (n p q : Nat) (hn : 5 ≤ n)
    (hp : p < 2^n) (hq : q < 2^n) :
    packed (2^n) 26 p q < 2^(2*n) := by
  have hb : 2^5 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  have hc : 26 < 2^n := by omega
  have h := packed_lt_square (2^n) 26 p q hc hp hq
  simpa only [Nat.two_mul, Nat.pow_add] using h

theorem sentinel26_unpack_every_width (n p q : Nat) (hn : 5 ≤ n)
    (hq : q < 2^n) (hqp : IsPrime q) :
    packed (2^n) 26 p q / 2^n = p ∧
      decode 26 (packed (2^n) 26 p q % 2^n) = q := by
  have hb : 2^5 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  exact unpack (2^n) 26 p q (by omega) twenty_seven_not_prime hq hqp

end ReverseSentinel
