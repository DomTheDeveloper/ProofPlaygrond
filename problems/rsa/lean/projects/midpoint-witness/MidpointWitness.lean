import Init

/- Checked with Lean 4.33.1. All concrete proofs below use kernel reduction.
   Primality and intervening composites have separate integer certificates. -/
namespace Sawtooth
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096
def cut : Nat := 15 * 2^1020

/-- All public bits except k, together with the ordered factor residues. -/
def observations (h k p q : Nat) : Nat × Nat × Nat × Nat :=
  (p*q / 2^(k+1), p*q % 2^k, p % 2^h, q % 2^h)

theorem crossProduct (p q h d : Nat) (rel : 5*p = 3*q+d) :
    p*(q+5*h) = (p+3*h)*q+h*d := by
  calc
    p*(q+5*h) = p*q+h*(5*p) := by rw [Nat.mul_add]; ac_rfl
    _ = p*q+h*(3*q+d) := by rw [rel]
    _ = (p+3*h)*q+h*d := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

theorem agreeOffOneBit {x y k : Nat} (h : x ^^^ y = 2^k) (i : Nat) (hi : i ≠ k) :
    x.testBit i = y.testBit i := by
  have hbit := congrArg (fun v : Nat => v.testBit i) h
  change (x ^^^ y).testBit i = (2^k).testBit i at hbit
  rw [Nat.testBit_xor, Nat.testBit_two_pow] at hbit
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | width+1, x => x%2 + countBits width (x/2)

theorem disagreeOnEqualObservations {X Y Z : Type} (see : X → Y) (truth : X → Z)
    (u v : X) (same : see u = see v) (opposite : truth u ≠ truth v) :
    ¬ ∃ rule : Y → Z, ∀ x, rule (see x) = truth x := by
  rintro ⟨rule, works⟩
  exact opposite ((works u).symm.trans ((congrArg rule same).trans (works v)))

/-- Integer-scaled differences between any finite tent orbit and the greedy one. -/
def bounded : List Int → Prop
  | [] => True
  | x :: xs => 2*x + xs.headD 0 ≤ 0 ∧ bounded xs

theorem tentComparison : (xs : List Int) → bounded xs → xs.sum ≤ 0
  | [], _ => by simp
  | [x], h => by
    have hx : 2*x + 0 ≤ 0 := h.1
    simp only [List.sum_cons, List.sum_nil]
    omega
  | x :: y :: ys, h => by
    have hxy : 2*x+y ≤ 0 := h.1
    by_cases hx : x ≤ 0
    · have tail := tentComparison (y :: ys) h.2
      change x + (y :: ys).sum ≤ 0
      omega
    · have tail := tentComparison ys h.2.2
      change x + (y + ys.sum) ≤ 0
      omega

namespace Wide
def leftP : Nat := 0x98597436e0a60ebf8744819e892cb4f3ac8417dee39caca3f7999ad8e695655c446f11035a26a6e7d840bfca15a94849caed2b854a162e556cbc7d8dfcf38e356607e95a0f508162399d600740d1858b16a8bbaf5dcbd0f1e3593cf9034cb9738aef420bf7dea52294ed76c2facc06c390341ae9e7f6295a7a90f5b64e970b59
def leftQ : Nat := 0xe9ea6c5b766a18948c1cd80839f52d961f86d2737b5a751147555769804e5399c763c70596406b82686bea50cec4cdd05235f3337b7a4d390a8f7beca595ed03aa0d2f9619862cf90ab0f5616c07de927b1938cef1a906e87aea1049b02a8a6b3a396e13f2731339a2e11b44f7540b45f056d785d7ef9a4176f199852da6683f
def leftN : Nat := leftP * leftQ
def rightP : Nat := 0x8c597436e0a60ebf8744819e892cb4f3ac8417dee39caca3f7999ad8e695655c446f11035a26a6e7d840bfca15a94849caed2b854a162e556cbc7d8dfcf38e356607e95a0f508162399d600740d1858b16a8bbaf5dcbd0f1e3593cf9034cb9738aef420bf7dea52294ed76c2facc06c390341ae9e7f6295a7a90f5b64e970b59
def rightQ : Nat := 0xfdea6c5b766a18948c1cd80839f52d961f86d2737b5a751147555769804e5399c763c70596406b82686bea50cec4cdd05235f3337b7a4d390a8f7beca595ed03aa0d2f9619862cf90ab0f5616c07de927b1938cef1a906e87aea1049b02a8a6b3a396e13f2731339a2e11b44f7540b45f056d785d7ef9a4176f199852da6683f
def rightN : Nat := rightP * rightQ

theorem fullWidth : 2^2047 ≤ leftN ∧ leftN < 2^2048 ∧
    2^2047 ≤ rightN ∧ rightN < 2^2048 := by decide
theorem ordered : 2^1023 ≤ leftP ∧ leftP < leftQ ∧ leftQ < 2^1024 ∧
    2^1023 ≤ rightP ∧ rightP < rightQ ∧ rightQ < 2^1024 := by decide
theorem firstThree : leftQ / 2^1021 = 7 ∧ rightQ / 2^1021 = 7 := by decide
theorem opposite : leftQ < cut ∧ cut < rightQ := by decide
theorem oneBit : leftN ^^^ rightN = 2^1269 := by decide
theorem distance : rightN = leftN + 2^1269 := by decide
theorem sameViews : observations 1018 1269 leftP leftQ =
    observations 1018 1269 rightP rightQ := by decide
theorem factorOffsets : leftP = rightP + 3*2^1018 ∧
    rightQ = leftQ + 5*2^1018 := by decide
theorem pathHamming : countBits 1024 (leftQ ^^^ rightQ) = 2 := by decide
end Wide

namespace Narrow
def leftP : Nat := 0x900000000000000000000000000000000000000000000000000000000000000211f083993151b965a3031e042a89e29be5b3d10e63459fd23ee66262ea03170e2c2ca920f75a6c8d1711d4e1097a56f8f3248a8297f291dc72537cb2f8b6c3bdd88a7fa21a211bfff6846fee94b0649411847486e03cd2229c04c2f4a58bb92f
def leftQ : Nat := 0xeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe733b85ff5232dfa965053206f19079ae7ed65c6d501eb509137ff94f8605266cf44a6f36f196b4eb26730d770fcbe649953ce6d9a7e99dc4be8b252a49309b91be3c2a0e2b8c83fff0320e8da27b524c1d32178b75bab38f0407ef97be9389f9
def leftN : Nat := leftP * leftQ
def rightP : Nat := 0x8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff11f083993151b965a3031e042a89e29be5b3d10e63459fd23ee66262ea03170e2c2ca920f75a6c8d1711d4e1097a56f8f3248a8297f291dc72537cb2f8b6c3bdd88a7fa21a211bfff6846fee94b0649411847486e03cd2229c04c2f4a58bb92f
def rightQ : Nat := 0xf000000000000000000000000000000000000000000000000000000000000003733b85ff5232dfa965053206f19079ae7ed65c6d501eb509137ff94f8605266cf44a6f36f196b4eb26730d770fcbe649953ce6d9a7e99dc4be8b252a49309b91be3c2a0e2b8c83fff0320e8da27b524c1d32178b75bab38f0407ef97be9389f9
def rightN : Nat := rightP * rightQ

theorem fullWidth : 2^2047 ≤ leftN ∧ leftN < 2^2048 ∧
    2^2047 ≤ rightN ∧ rightN < 2^2048 := by decide
theorem ordered : 2^1023 ≤ leftP ∧ leftP < leftQ ∧ leftQ < 2^1024 ∧
    2^1023 ≤ rightP ∧ rightP < rightQ ∧ rightQ < 2^1024 := by decide
theorem firstThree : leftQ / 2^1021 = 7 ∧ rightQ / 2^1021 = 7 := by decide
theorem opposite : leftQ < cut ∧ cut < rightQ := by decide
theorem oneBit : leftN ^^^ rightN = 2^938 := by decide
theorem distance : rightN = leftN + 2^938 := by decide
theorem sameViews : observations 768 938 leftP leftQ =
    observations 768 938 rightP rightQ := by decide
theorem factorOffsets : leftP = rightP + 3*2^768 ∧
    rightQ = leftQ + 5*2^768 := by decide
theorem pathHamming : countBits 1024 (leftQ ^^^ rightQ) = 252 := by decide
end Narrow

def tipPrime1 : Nat := 0xb9e73827dbd91a28e1702d62f4b735f7709d1c937b5c254ac3d7e5b79170666fe0980b73f3ac8ae321802a915c78fbb069e42553d4156831a33cdbc329faef262d9dcffba490d496dfcc18bf0cd29cf0e2d3989bfdace55ddec3780ba0511be1992d425b81414088c83331679b4a837ba95da4fee830e8025a3e2f6cc862dd6f
def tipPrime2 : Nat := 0xb9e73827dbd91a28e1702d62f4b735f7709d1c937b5c254ac3d7e5b79170666fe0980b73f3ac8ae321802a915c78fbb069e42553d4156831a33cdbc329faef262d9dcffba490d496dfcc18bf0cd29cf0e2d3989bfdace55ddec3780ba0511be1992d425b81414088c83331679b4a837ba95da4fee830e8025a3e2f6cc862e371
def tipPrime3 : Nat := 0xb9e73827dbd91a28e1702d62f4b735f7709d1c937b5c254ac3d7e5b79170666fe0980b73f3ac8ae321802a915c78fbb069e42553d4156831a33cdbc329faef262d9dcffba490d496dfcc18bf0cd29cf0e2d3989bfdace55ddec3780ba0511be1992d425b81414088c83331679b4a837ba95da4fee830e8025a3e2f6cc862e51f

theorem strictSharedBracket : tipPrime1*tipPrime2 < Narrow.leftN ∧
    Narrow.leftN < Narrow.rightN ∧ Narrow.rightN < tipPrime2*tipPrime3 := by decide
theorem gapLengths : tipPrime2-tipPrime1 = 1538 ∧ tipPrime3-tipPrime2 = 430 := by decide

#print axioms agreeOffOneBit
#print axioms Narrow.pathHamming
#print axioms crossProduct
#print axioms disagreeOnEqualObservations
#print axioms tentComparison
#print axioms Wide.sameViews
#print axioms Narrow.sameViews
#print axioms strictSharedBracket
end Sawtooth
