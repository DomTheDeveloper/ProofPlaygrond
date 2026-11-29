module
public import Init
public section
namespace PascalBit
set_option exponentiation.threshold 20000
set_option maxRecDepth 30000

@[expose] def oddProduct : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*oddProduct n

/-- Exceptional-seed numerator for all rectangles and all linear masks. -/
theorem exactSeed : 3^2047 * (2:Nat)^354 < 2^3599 := by decide +kernel

/-- Union bound for a half-bias on at least 2^19 distinct good words, using moment 640. -/
theorem robustSeed :
    5*(2:Nat)^(2046-410+497)*3^410 * 2^(640+132) *
      (oddProduct 320 * 2^3599 + 2^(19*320)) < 2^(19*320+3599) := by decide +kernel

theorem smallEntropy : (24:Nat)^24 < 2^6*23^23 := by decide

/-- Clear denominators in the one-percent-error access bound. -/
theorem robustAccess :
    (1767*100*61+5*1270*100+125*61+95*100*61)*25*(2:Nat)^52
      + 100*61*(2046-95)*(2^52+25) < 2046*100*61*25*2^52 := by decide +kernel

abbrev gridOK (q d num den s : Nat) : Prop :=
  num^2*q > den^2*d ∧ (num^2*q-den^2*d)^2*q*s^2 > d^2*den^4

theorem codingGrid :
    gridOK 131072 29 1 50 1 ∧ gridOK 8192 38 1 10 1 ∧
    gridOK 2048 45 1 5 1 ∧ gridOK 256 62 1 2 2 := by decide +kernel

theorem listCaps :
    (131072-29)*2500 < (5593+1)*(131072-29*2500) ∧
    (8192-38)*100 < (185+1)*(8192-38*100) ∧
    (2048-45)*25 < (54+1)*(2048-45*25) ∧
    (256-62)*4 < (97+1)*(256-62*4) := by decide

/-- Exhaustive trial division of n by the integers 2,...,n-1. -/
def trialPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range (n-2)).all (fun j => n % (j+2) != 0)

theorem toothPrimes :
    [829,769,863,739].all trialPrime = true ∧
    (((List.range 23).map (fun j => 787+j)).filter trialPrime) = [787,797,809] := by
  decide +kernel

theorem toothBitCollision :
    (637501 : Nat) = 829*769 ∧ (637757 : Nat) = 863*739 ∧
    ((637501 : Nat) ^^^ 637757) = 2^8 ∧ 637501 % 256 = 61 ∧ 637757 % 256 = 61 ∧
    798^2 ≤ (637501 : Nat) ∧ (637757 : Nat) < 799^2 ∧
    787*797 < (637501 : Nat) ∧ (637757 : Nat) < 797*809 ∧
    ((829 : Nat)-(769-1)/2) % 2 = 1 ∧ ((863 : Nat)-(739-1)/2) % 2 = 0 := by
  decide +kernel

#print axioms exactSeed
#print axioms robustSeed
#print axioms smallEntropy
#print axioms robustAccess
#print axioms codingGrid
#print axioms listCaps
#print axioms toothPrimes
#print axioms toothBitCollision
end PascalBit
