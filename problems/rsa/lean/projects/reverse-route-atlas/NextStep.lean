import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# The fifth partner bit, uniformly in the operand width

Research notes by Dom the Developer.
This module proves exact bit identities. It makes no claim of efficient
factor selection from the product alone.
-/

namespace ReverseRoutes.NextStep

def fifthBit (n1 n2 n3 n4 p1 p2 p3 p4 : Bool) : Bool :=
  let gamma := true ^^ n1 ^^ n2
  let a1 := n2 ^^ (n1 && n2) ^^ (n1 && n3) ^^ (n2 && n3)
  let a2 := (n1 && n2) ^^ n3 ^^ (n1 && n3) ^^ (n2 && n3)
  let a3 := true ^^ n1 ^^ n3
  n4 ^^ p4 ^^ (a1 && p1) ^^ (a2 && p2) ^^ (a3 && p3) ^^
    (gamma && ((p1 && p2) ^^ (p1 && p3) ^^ (p2 && p3)))

theorem fifth_partner_bit_certificate (p q : BitVec 5)
    (hp : p.getLsbD 0 = true) (hq : q.getLsbD 0 = true) :
    q.getLsbD 4 = fifthBit
      ((p * q).getLsbD 1) ((p * q).getLsbD 2)
      ((p * q).getLsbD 3) ((p * q).getLsbD 4)
      (p.getLsbD 1) (p.getLsbD 2) (p.getLsbD 3) (p.getLsbD 4) := by
  revert hp hq
  revert p q
  decide

theorem fifth_partner_bit (p q : Nat)
    (hp : p.testBit 0 = true) (hq : q.testBit 0 = true) :
    q.testBit 4 = fifthBit
      ((p * q).testBit 1) ((p * q).testBit 2)
      ((p * q).testBit 3) ((p * q).testBit 4)
      (p.testBit 1) (p.testBit 2) (p.testBit 3) (p.testBit 4) := by
  have hp' : (BitVec.ofNat 5 p).getLsbD 0 = true := by
    simpa only [BitVec.getLsbD_ofNat, show decide (0 < 5) = true from rfl,
      Bool.true_and] using hp
  have hq' : (BitVec.ofNat 5 q).getLsbD 0 = true := by
    simpa only [BitVec.getLsbD_ofNat, show decide (0 < 5) = true from rfl,
      Bool.true_and] using hq
  have h := fifth_partner_bit_certificate (BitVec.ofNat 5 p) (BitVec.ofNat 5 q) hp' hq'
  simpa only [← BitVec.ofNat_mul, BitVec.getLsbD_ofNat,
    show decide (1 < 5) = true from rfl,
    show decide (2 < 5) = true from rfl,
    show decide (3 < 5) = true from rfl,
    show decide (4 < 5) = true from rfl, Bool.true_and] using h

theorem fifth_partner_bit_of_odd (p q : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    q.testBit 4 = fifthBit
      ((p * q).testBit 1) ((p * q).testBit 2)
      ((p * q).testBit 3) ((p * q).testBit 4)
      (p.testBit 1) (p.testBit 2) (p.testBit 3) (p.testBit 4) :=
  fifth_partner_bit p q (Nat.mod_two_eq_one_iff_testBit_zero.mp hp)
    (Nat.mod_two_eq_one_iff_testBit_zero.mp hq)

#print axioms fifth_partner_bit_certificate
#print axioms fifth_partner_bit
#print axioms fifth_partner_bit_of_odd

/-! Every odd target has a nonlinear seven-bit modular partner map. -/

def lowSeven (n : Nat) : BitVec 7 := BitVec.ofNat 7 n

theorem lowSeven_xor (a b : Nat) :
    lowSeven (a ^^^ b) = lowSeven a ^^^ lowSeven b := BitVec.ofNat_xor

theorem seven_bit_rectangle_certificate (N : BitVec 7)
    (hN : N.getLsbD 0 = true) :
    (N ^^^ (N * 43) ^^^ (N * 77) ^^^ (N * 55) ≠ 0) ∨
    (N ^^^ (N * 43) ^^^ (N * 113) ^^^ (N * 27) ≠ 0) := by
  revert hN
  revert N
  decide

private theorem solve_unit (p q N inv : BitVec 7)
    (hpq : p * q = N) (hi : inv * p = 1) : q = N * inv := by
  calc
    q = 1 * q := (BitVec.one_mul q).symm
    _ = (inv * p) * q := by rw [hi]
    _ = inv * (p * q) := BitVec.mul_assoc _ _ _
    _ = inv * N := by rw [hpq]
    _ = N * inv := BitVec.mul_comm _ _

theorem low_seven_partner_has_rectangle (N : Nat) (F : Nat → Nat)
    (hN : N % 2 = 1)
    (hpartner : ∀ p : Nat, p % 2 = 1 → lowSeven (p * F p) = lowSeven N) :
    lowSeven (F 1 ^^^ F 3 ^^^ F 5 ^^^ F 7) ≠ 0 ∨
    lowSeven (F 1 ^^^ F 3 ^^^ F 17 ^^^ F 19) ≠ 0 := by
  have hodd : (lowSeven N).getLsbD 0 = true := by
    simp only [lowSeven, BitVec.getLsbD_ofNat,
      show decide (0 < 7) = true from rfl, Bool.true_and]
    exact Nat.mod_two_eq_one_iff_testBit_zero.mp hN
  have solve (p inv : Nat) (hp : p % 2 = 1)
      (hinv : lowSeven inv * lowSeven p = 1) :
      lowSeven (F p) = lowSeven N * lowSeven inv := by
    apply solve_unit (lowSeven p) (lowSeven (F p)) (lowSeven N) (lowSeven inv)
    · simpa only [lowSeven, BitVec.ofNat_mul] using hpartner p hp
    · exact hinv
  have h1 : lowSeven (F 1) = lowSeven N := by
    simpa only [Nat.one_mul] using hpartner 1 rfl
  have h3 := solve 3 43 rfl (by decide)
  have h5 := solve 5 77 rfl (by decide)
  have h7 := solve 7 55 rfl (by decide)
  have h17 := solve 17 113 rfl (by decide)
  have h19 := solve 19 27 rfl (by decide)
  have h := seven_bit_rectangle_certificate (lowSeven N) hodd
  simpa only [lowSeven_xor, h1, h3, h5, h7, h17, h19,
    show lowSeven 43 = 43 from rfl, show lowSeven 77 = 77 from rfl,
    show lowSeven 55 = 55 from rfl, show lowSeven 113 = 113 from rfl,
    show lowSeven 27 = 27 from rfl] using h

theorem partner_has_rectangle_at_every_width (k N : Nat) (F : Nat → Nat)
    (hk : 7 ≤ k) (hN : N % 2 = 1)
    (hpartner : ∀ p : Nat, p % 2 = 1 → (p * F p) % 2^k = N % 2^k) :
    lowSeven (F 1 ^^^ F 3 ^^^ F 5 ^^^ F 7) ≠ 0 ∨
    lowSeven (F 1 ^^^ F 3 ^^^ F 17 ^^^ F 19) ≠ 0 := by
  apply low_seven_partner_has_rectangle N F hN
  intro p hp
  have hpow : 2^k = 2^7 * 2^(k-7) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hd : 128 ∣ 2^k := ⟨2^(k-7), hpow⟩
  apply BitVec.eq_of_toNat_eq
  change (p * F p) % 128 = N % 128
  calc
    (p * F p) % 128 = ((p * F p) % 2^k) % 128 :=
      (Nat.mod_mod_of_dvd _ hd).symm
    _ = (N % 2^k) % 128 := by rw [hpartner p hp]
    _ = N % 128 := Nat.mod_mod_of_dvd _ hd

theorem no_rectangle_preserving_partner_at_every_width
    (k N : Nat) (F : Nat → Nat) (hk : 7 ≤ k) (hN : N % 2 = 1)
    (hpartner : ∀ p : Nat, p % 2 = 1 → (p * F p) % 2^k = N % 2^k)
    (hfirst : F 1 ^^^ F 3 ^^^ F 5 ^^^ F 7 = 0)
    (hsecond : F 1 ^^^ F 3 ^^^ F 17 ^^^ F 19 = 0) : False := by
  have h := partner_has_rectangle_at_every_width k N F hk hN hpartner
  rcases h with h | h
  · exact h (by rw [hfirst]; rfl)
  · exact h (by rw [hsecond]; rfl)

#print axioms seven_bit_rectangle_certificate
#print axioms partner_has_rectangle_at_every_width
#print axioms no_rectangle_preserving_partner_at_every_width

/-- The affine ternary law on the odd-bit affine subspace. -/
def OddXorAffine (F : Nat → Nat) : Prop :=
  ∀ a b c : Nat, a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
    F (a ^^^ b ^^^ c) = F a ^^^ F b ^^^ F c

theorem no_odd_xor_affine_partner (k N : Nat) (F : Nat → Nat)
    (hk : 7 ≤ k) (hN : N % 2 = 1)
    (hpartner : ∀ p : Nat, p % 2 = 1 → (p * F p) % 2^k = N % 2^k) :
    ¬ OddXorAffine F := by
  intro hAffine
  have h7 : F 7 = F 1 ^^^ F 3 ^^^ F 5 := hAffine 1 3 5 rfl rfl rfl
  have h19 : F 19 = F 1 ^^^ F 3 ^^^ F 17 := hAffine 1 3 17 rfl rfl rfl
  apply no_rectangle_preserving_partner_at_every_width k N F hk hN hpartner
  · rw [h7, Nat.xor_self]
  · rw [h19, Nat.xor_self]

#print axioms no_odd_xor_affine_partner

/-! A constructive, uniform next-bit rule for every even place value. -/

private theorem lift_expansion (u v a b t : Nat) :
    ((2*u+1)+a*(2*t))*((2*v+1)+b*(2*t)) =
    (2*u+1)*(2*v+1)+(a+b)*(2*t)+(2*t)*(2*(a*v+b*u+a*b*t)) := by
  grind

theorem lifted_product_decomposition (p q a b m : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1) (hm : m % 2 = 0) :
    (p+a*m)*(q+b*m) = p*q+(a+b)*m+m*(2*(a*(q/2)+b*(p/2)+a*b*(m/2))) := by
  have hp' : 2*(p/2)+1=p := by omega
  have hq' : 2*(q/2)+1=q := by omega
  have hm' : 2*(m/2)=m := by omega
  have h := lift_expansion (p/2) (q/2) a b (m/2)
  rw [hp', hq', hm'] at h
  exact h

theorem lifted_product_next_bit (p q a b m : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hm : m % 2 = 0) (hmpos : 0 < m) :
    ((p+a*m)*(q+b*m)/m)%2 = (p*q/m+a+b)%2 := by
  rw [lifted_product_decomposition p q a b m hp hq hm,
    Nat.add_mul_div_left _ _ hmpos, Nat.add_mul_div_right _ _ hmpos]
  omega

theorem lifted_product_same_low_bits (p q a b m : Nat) :
    ((p+a*m)*(q+b*m))%m = (p*q)%m := by
  rw [Nat.mul_mod]
  simp only [Nat.add_mul_mod_self_right]
  exact (Nat.mul_mod _ _ _).symm

theorem lift_condition_iff_next_bit (p q N a b m : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hm : m % 2 = 0) (hmpos : 0 < m) (hbase : p*q%m = N%m) :
    ((p+a*m)*(q+b*m))%(m*2) = N%(m*2) ↔
      (p*q/m+a+b)%2 = (N/m)%2 := by
  rw [Nat.mod_mul, Nat.mod_mul, lifted_product_same_low_bits,
    lifted_product_next_bit p q a b m hp hq hm hmpos, hbase]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hmpos (Nat.add_left_cancel h)
  · intro h
    rw [h]

#print axioms lifted_product_next_bit
#print axioms lift_condition_iff_next_bit

/-- Once one extension bit is chosen, the other has this unique value. -/
theorem forced_partner_bit (p q N a b m : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hm : m % 2 = 0) (hmpos : 0 < m) (hbase : p*q%m = N%m)
    (hb : b < 2) :
    ((p+a*m)*(q+b*m))%(m*2) = N%(m*2) ↔
      b = (N/m+p*q/m+a)%2 := by
  rw [lift_condition_iff_next_bit p q N a b m hp hq hm hmpos hbase]
  omega

theorem unique_partner_extension (p q N a m : Nat)
    (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hm : m % 2 = 0) (hmpos : 0 < m) (hbase : p*q%m = N%m) :
    ∃ b : Nat, b < 2 ∧
      ((p+a*m)*(q+b*m))%(m*2) = N%(m*2) ∧
      ∀ c : Nat, c < 2 → ((p+a*m)*(q+c*m))%(m*2) = N%(m*2) → c=b := by
  let b := (N/m+p*q/m+a)%2
  have hb : b < 2 := Nat.mod_lt _ (by decide)
  refine ⟨b, hb, ?_, ?_⟩
  · exact (forced_partner_bit p q N a b m hp hq hm hmpos hbase hb).mpr rfl
  · intro c hc heq
    exact (forced_partner_bit p q N a c m hp hq hm hmpos hbase hc).mp heq

theorem forced_partner_bit_at_every_width (k p q N a b : Nat)
    (hk : 0 < k) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hbase : p*q%2^k = N%2^k) (hb : b < 2) :
    ((p+a*2^k)*(q+b*2^k))%2^(k+1) = N%2^(k+1) ↔
      b = (N/2^k+p*q/2^k+a)%2 := by
  rw [Nat.pow_succ]
  exact forced_partner_bit p q N a b (2^k) hp hq
    (Nat.two_pow_mod_two_eq_zero.mpr hk) (Nat.two_pow_pos k) hbase hb

#print axioms forced_partner_bit
#print axioms unique_partner_extension
#print axioms forced_partner_bit_at_every_width

end ReverseRoutes.NextStep
