import Std

/-! Finite arithmetic certificates for the 1,000-bit isolation supplement.
The character, distribution and conditional least-prime arguments are in the paper. -/
namespace SawtoothIsolation1000

/-- Trial divisors through 31 suffice on the finite ranges used below (all < 32^2). -/
private def smallPrimes (limit : Nat) : List Nat :=
  (List.range (limit+1)).filter fun n =>
    decide (2 ≤ n) && (List.range 30).all fun j => n == j+2 || n % (j+2) != 0

private def tailPrimes : List Nat := (smallPrimes 970).filter fun p => decide (251 < p)
private def tailMass : Nat := (tailPrimes.map (fun p => p-1)).prod

set_option exponentiation.threshold 2000
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

/-- 109 primes after 251 can divide a positive integer below 2^997; 110 cannot. -/
theorem tailProducts : tailPrimes.length = 109 ∧ tailPrimes.prod < 2^997 ∧
    2^997 ≤ tailPrimes.prod * 971 ∧ (smallPrimes 971).getLast? = some 971 := by decide

/-- (1-2^-16) times the lower unit density, divided by two, exceeds 4054/10000. -/
theorem rejectionFraction :
    10000 * (2^16-1) * tailMass > 4054 * 2 * 2^16 * tailPrimes.prod := by decide

/-- Four independent draws contribute at least three bits to the failure exponent. -/
theorem fourDraws : 8 * 2973^4 < 5000^4 := by decide

/-- Integer form of the union bound, including the requested 128 bits of margin. -/
theorem familyBudget (falseCount : Nat) (h : falseCount ≤ 2^496) :
    (2^128 * falseCount) * 2973^832 < 5000^832 := by
  have le := Nat.mul_le_mul_right (2973^832) (Nat.mul_le_mul_left (2^128) h)
  exact Nat.lt_of_le_of_lt le (by decide)

/-- Union over every positive nonsquare difference below 2^997, across all products. -/
theorem simultaneousBudget (differences : Nat) (h : differences ≤ 2^997) :
    (2^128 * differences) * 2973^1500 < 5000^1500 := by
  have le := Nat.mul_le_mul_right (2973^1500) (Nat.mul_le_mul_left (2^128) h)
  exact Nat.lt_of_le_of_lt le (by decide)

/-- Even the cutoff clearing both audited panels still leaves at least 4,236
complete periods per half of a 1,000-bit window. -/
theorem panelCutoff359 :
    let primes := (smallPrimes 359).filter (fun p => decide (2 < p))
    (4236 * primes.prod * 100000)^2 ≤ 3033^2 * 2^999 ∧
    56 * 10^125 < 4236 * (primes.map (fun p => (p-1)/2)).prod := by decide

/-- A modulus below 2^998 has fewer than 129 distinct prime divisors. The finite
comparison uses the product of the 129 smallest primes. -/
theorem conductorProduct : (smallPrimes 727).length = 129 ∧
    2^998 < (smallPrimes 727).prod := by decide

/-- Rational upper bound squared in the conditional application of LLS Theorem 1.1. -/
theorem conditionalCutoff :
    let den : Nat := 400*690
    let num : Nat := 695*den + 2*131*20*690 + 256*131^2
    num^2 < 2^19 * den^2 := by decide

end SawtoothIsolation1000
