import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A kernel-checked quadratic exclusion

By Dom the Developer.

An algebraic replacement for the historical native-evaluation certificate.
This concerns a residue of a symmetric expression, not recovery of factors.
-/
namespace RSA.KernelResidueCertificate

def exampleN : Nat :=
  2326981664014727582718789409779272096176399345327619480698638841

instance primeModulus : Fact (Nat.Prime 65537) := ⟨by norm_num⟩

theorem discriminant_identity {K : Type*} [CommRing K] (p q : K) :
    (p - q)^2 = (p + q)^2 - 4 * (p * q) := by ring

private theorem square_from_remainder (a b : Nat)
    (h : (a*a)%65537 = b%65537) :
    (a : ZMod 65537)^2 = b := by
  simpa only [Nat.cast_mul, pow_two] using
    (ZMod.natCast_eq_natCast_iff' (a*a) b 65537).mpr h

theorem nonsquare_certificate : (53021 : ZMod 65537)^32768 = -1 := by
  have h1 : (53021 : ZMod 65537)^2 = 16826 := by
    exact square_from_remainder 53021 16826 (by decide)
  have h2 : (53021 : ZMod 65537)^4 = 59973 := by
    calc
      (53021 : ZMod 65537)^4 = ((53021 : ZMod 65537)^2)^2 :=
        pow_mul (53021 : ZMod 65537) 2 2
      _ = (16826 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h1
      _ = 59973 := square_from_remainder 16826 59973 (by decide)
  have h3 : (53021 : ZMod 65537)^8 = 24632 := by
    calc
      (53021 : ZMod 65537)^8 = ((53021 : ZMod 65537)^4)^2 :=
        pow_mul (53021 : ZMod 65537) 4 2
      _ = (59973 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h2
      _ = 24632 := square_from_remainder 59973 24632 (by decide)
  have h4 : (53021 : ZMod 65537)^16 = 59415 := by
    calc
      (53021 : ZMod 65537)^16 = ((53021 : ZMod 65537)^8)^2 :=
        pow_mul (53021 : ZMod 65537) 8 2
      _ = (24632 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h3
      _ = 59415 := square_from_remainder 24632 59415 (by decide)
  have h5 : (53021 : ZMod 65537)^32 = 57257 := by
    calc
      (53021 : ZMod 65537)^32 = ((53021 : ZMod 65537)^16)^2 :=
        pow_mul (53021 : ZMod 65537) 16 2
      _ = (59415 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h4
      _ = 57257 := square_from_remainder 59415 57257 (by decide)
  have h6 : (53021 : ZMod 65537)^64 = 6698 := by
    calc
      (53021 : ZMod 65537)^64 = ((53021 : ZMod 65537)^32)^2 :=
        pow_mul (53021 : ZMod 65537) 32 2
      _ = (57257 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h5
      _ = 6698 := square_from_remainder 57257 6698 (by decide)
  have h7 : (53021 : ZMod 65537)^128 = 35896 := by
    calc
      (53021 : ZMod 65537)^128 = ((53021 : ZMod 65537)^64)^2 :=
        pow_mul (53021 : ZMod 65537) 64 2
      _ = (6698 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h6
      _ = 35896 := square_from_remainder 6698 35896 (by decide)
  have h8 : (53021 : ZMod 65537)^256 = 65396 := by
    calc
      (53021 : ZMod 65537)^256 = ((53021 : ZMod 65537)^128)^2 :=
        pow_mul (53021 : ZMod 65537) 128 2
      _ = (35896 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h7
      _ = 65396 := square_from_remainder 35896 65396 (by decide)
  have h9 : (53021 : ZMod 65537)^512 = 19881 := by
    calc
      (53021 : ZMod 65537)^512 = ((53021 : ZMod 65537)^256)^2 :=
        pow_mul (53021 : ZMod 65537) 256 2
      _ = (65396 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h8
      _ = 19881 := square_from_remainder 65396 19881 (by decide)
  have h10 : (53021 : ZMod 65537)^1024 = 514 := by
    calc
      (53021 : ZMod 65537)^1024 = ((53021 : ZMod 65537)^512)^2 :=
        pow_mul (53021 : ZMod 65537) 512 2
      _ = (19881 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h9
      _ = 514 := square_from_remainder 19881 514 (by decide)
  have h11 : (53021 : ZMod 65537)^2048 = 2048 := by
    calc
      (53021 : ZMod 65537)^2048 = ((53021 : ZMod 65537)^1024)^2 :=
        pow_mul (53021 : ZMod 65537) 1024 2
      _ = (514 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h10
      _ = 2048 := square_from_remainder 514 2048 (by decide)
  have h12 : (53021 : ZMod 65537)^4096 = 65473 := by
    calc
      (53021 : ZMod 65537)^4096 = ((53021 : ZMod 65537)^2048)^2 :=
        pow_mul (53021 : ZMod 65537) 2048 2
      _ = (2048 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h11
      _ = 65473 := square_from_remainder 2048 65473 (by decide)
  have h13 : (53021 : ZMod 65537)^8192 = 4096 := by
    calc
      (53021 : ZMod 65537)^8192 = ((53021 : ZMod 65537)^4096)^2 :=
        pow_mul (53021 : ZMod 65537) 4096 2
      _ = (65473 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h12
      _ = 4096 := square_from_remainder 65473 4096 (by decide)
  have h14 : (53021 : ZMod 65537)^16384 = 65281 := by
    calc
      (53021 : ZMod 65537)^16384 = ((53021 : ZMod 65537)^8192)^2 :=
        pow_mul (53021 : ZMod 65537) 8192 2
      _ = (4096 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h13
      _ = 65281 := square_from_remainder 4096 65281 (by decide)
  have h15 : (53021 : ZMod 65537)^32768 = 65536 := by
    calc
      (53021 : ZMod 65537)^32768 = ((53021 : ZMod 65537)^16384)^2 :=
        pow_mul (53021 : ZMod 65537) 16384 2
      _ = (65281 : ZMod 65537)^2 := congrArg (fun z : ZMod 65537 => z^2) h14
      _ = 65536 := square_from_remainder 65281 65536 (by decide)
  have hlast : (65536 : ZMod 65537) = -1 := by decide
  exact h15.trans hlast

theorem discriminant_not_square (x : ZMod 65537) : x^2 ≠ 53021 := by
  intro hx
  have hnz : x ≠ 0 := by
    intro hz
    rw [hz] at hx
    exact (by decide : (0 : ZMod 65537) ≠ 53021) hx
  have hcard : Fintype.card (ZMod 65537)ˣ = 65536 := by
    rw [Fintype.card_units, ZMod.card]
  have hu : (Units.mk0 x hnz)^65536 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hf : x^65536 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg (fun u : (ZMod 65537)ˣ => (u : ZMod 65537)) hu
  have he : x^65536 = -1 := by
    calc
      x^65536 = (x^2)^32768 := pow_mul x 2 32768
      _ = (53021 : ZMod 65537)^32768 := congrArg (fun z : ZMod 65537 => z^32768) hx
      _ = -1 := nonsquare_certificate
  have bad : (1 : ZMod 65537) = -1 := hf.symm.trans he
  exact (by decide : (1 : ZMod 65537) ≠ -1) bad

theorem sum_excluded (p q : ZMod 65537) (hprod : p*q = 15849) :
    p+q ≠ 49686 := by
  intro hsum
  have hd := discriminant_identity p q
  rw [hprod, hsum] at hd
  norm_num at hd
  exact discriminant_not_square (p-q) hd

/-- Every natural pair with this product residue has the excluded top bit. -/
theorem exactBitOfProductResidue (p q : Nat) (h : (p*q)%65537 = 15849) :
    (((p+1)*(q+1)) % 65537) / 65536 = 0 := by
  have hprod : (p : ZMod 65537) * (q : ZMod 65537) = 15849 := by
    have hc : ((p*q : Nat) : ZMod 65537) = 15849 :=
      (ZMod.natCast_eq_natCast_iff' (p*q) 15849 65537).mpr (by simpa using h)
    simpa only [Nat.cast_mul] using hc
  have hlt : ((p+1)*(q+1)) % 65537 < 65537 := Nat.mod_lt _ (by decide)
  have hn : ((p+1)*(q+1)) % 65537 ≠ 65536 := by
    intro hs
    have hc : (((p+1)*(q+1) : Nat) : ZMod 65537) = 65536 :=
      (ZMod.natCast_eq_natCast_iff' ((p+1)*(q+1)) 65536 65537).mpr
        (by simpa using hs)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
    have hexp : ((p : ZMod 65537)+1)*((q : ZMod 65537)+1) =
        (p : ZMod 65537)*(q : ZMod 65537) + p + q + 1 := by ring
    rw [hexp, hprod] at hc
    have hsum : (p : ZMod 65537) + (q : ZMod 65537) = 49686 := by
      linear_combination hc
    exact sum_excluded (p : ZMod 65537) (q : ZMod 65537) hprod hsum
  omega

/-- The historical statement, without native evaluator dependence. -/
theorem exactBitOfAnyFactorPair (p q : Nat) (h : p*q = exampleN) :
    (((p+1)*(q+1)) % 65537) / 65536 = 0 := by
  apply exactBitOfProductResidue p q
  rw [h]
  decide

end RSA.KernelResidueCertificate
