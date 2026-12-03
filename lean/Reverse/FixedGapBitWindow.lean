import Reverse.TreeStructure

/-!
# A sharp product-prefix threshold for a fixed-gap family

Byline: Dom the Developer

The December 2 reverse-multiplication discussion gave the pairs (73,67)
and (89,83) as a next-bit ambiguity. Their products actually agree through
six low bits. In the common family below, the seventh product bit equals
the next factor bit. The gap and factor prefixes are supplied throughout.
-/

namespace ReverseRoutes.FixedGapBitWindow

private theorem prime_of_table (n : Nat) (hn : 1 < n)
    (checks : ∀ d : Fin (n+1), d.val ∣ n → d.val = 1 ∨ d.val = n) :
    BitRouteCore.IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < n) hd
  exact checks ⟨d, by omega⟩ hd

/-- Ordered seven-bit primes, known gap six, specified four-bit prefixes,
and a thirteen-bit product. Every member supplies the same side information. -/
def Sample (p q : Nat) : Prop :=
  BitRouteCore.IsPrime p ∧ BitRouteCore.IsPrime q ∧
    (p = q+6 ∧ 64 ≤ q ∧ p < 128 ∧ p%16 = 9 ∧ q%16 = 3 ∧
     4096 ≤ p*q ∧ p*q < 8192)

theorem sample_witnesses : Sample 73 67 ∧ Sample 89 83 := by
  constructor <;> exact ⟨prime_of_table _ (by decide) (by decide),
    prime_of_table _ (by decide) (by decide), by decide⟩

/-- The products are distinguishable at bit six (zero-based). -/
theorem product_residues :
    (73*67 : Nat)%128 = 27 ∧ (89*83 : Nat)%128 = 91 ∧
    (73*67 : Nat)%64 = 27 ∧ (89*83 : Nat)%64 = 27 := by decide

/-- Any rule using the six low product bits on this restricted sample
makes an error on some ordered prime pair. -/
theorem no_six_bit_rule (predict : Nat → Nat) :
    ¬ (∀ p q, Sample p q → predict ((p*q)%64) = (p/16)%2) := by
  intro correct
  have h₀ : predict 27 = 0 := correct 73 67 sample_witnesses.1
  have h₁ : predict 27 = 1 := correct 89 83 sample_witnesses.2
  omega

/-- All four-bit-prefix lifts with gap six obey the same sharp law,
including composite factors and unrestricted input widths. -/
theorem family_seventh_bit (t : Nat) :
    let p := 9+16*t
    let q := 3+16*t
    (p*q)%64 = 27 ∧ ((p*q)/64)%2 = (p/16)%2 := by
  dsimp
  have hexp : (9+16*t)*(3+16*t) = 27+192*t+256*(t*t) := by grind
  rw [hexp]
  constructor <;> omega

/-- An explicit predictor works on every pair in the same sample. Its
input fits in seven bits. -/
theorem seven_bit_rule (p q : Nat) (h : Sample p q) :
    ((p*q)%128)/64 = (p/16)%2 := by
  obtain ⟨_, _, hgap, _, _, _, hq, _, _⟩ := h
  have hq' : q = 3+16*(q/16) := by omega
  have hp' : p = 9+16*(q/16) := by omega
  have hw := (family_seventh_bit (q/16)).2
  rw [← hp', ← hq'] at hw
  omega

/-- At arbitrary precision, equal products modulo 2^(k+6) occur exactly
when the lift parameters agree modulo 2^k. This follows from the odd
cofactor in the product difference. -/
theorem all_prefixes (x y : Int) (k : Nat) :
    let F := fun t : Int => (9+16*t)*(3+16*t)
    F x % (2^(k+6)) = F y % (2^(k+6)) ↔ x % (2^k) = y % (2^k) := by
  dsimp
  have hm : (2:Int)^(k+6) = 64*ReverseRoutes.Structure.modulus k := by
    rw [Int.pow_add, Int.mul_comm]
    rfl
  rw [hm, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hf : (9+16*x)*(3+16*x)-(9+16*y)*(3+16*y) =
      64*((3+4*(x+y))*(x-y)) := by grind
  rw [hf, Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<64)]
  have hc : (3+4*(x+y)) % 2 = 1 := by omega
  have hz := ReverseRoutes.Structure.odd_mul_zero_iff (3+4*(x+y)) (x-y) k hc
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  change _ ↔ (x-y) % ReverseRoutes.Structure.modulus k = 0
  omega

end ReverseRoutes.FixedGapBitWindow
