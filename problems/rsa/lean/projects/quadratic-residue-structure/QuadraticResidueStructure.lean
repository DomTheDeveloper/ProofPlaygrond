module

public import PrimeField
public import TranslationStabilizer
public import CRTCount
public import SquarefreePeriod
public import OracleCount
public import IntervalCounts
public import IncompleteSums
public import DivisorBoundary
public import CharacterApproximation
public import CertifiedDivisorDecision
public import IntervalDecisionCost
public import QuotientPlateaus
public import HarmonicBoundary
public import AffineBlockCertificate
public import AffineBlockSize
public import ImplicitAffineFamily
public import ImplicitFamilyRigidity
public import ImplicitCoverageCount
public import ImplicitGroupWidth
public import VaryingAffineFamily
public import BilinearRectangle
public import BilinearBudget

/-! # Integrated exact modular cardinality and period statements -/

@[expose] public section

namespace QuadraticResidueStructure

theorem residueSquareSet_prime_eq (p : Nat) [Fact p.Prime] (K : ZMod p) :
    residueSquareSet p K = acceptedResidues K := by
  ext x
  simp only [mem_residueSquareSet, mem_acceptedResidues, Accepts]

/-- The exact two-prime count, with zero discriminants included as squares.
The parameter is nonzero in each prime field; the equation is over integers. -/
theorem two_prime_square_count (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (oddP : p ≠ 2) (oddQ : q ≠ 2) (coprime : p.Coprime q)
    (K : ZMod (p * q))
    (nonzeroP : (ZMod.chineseRemainder coprime K).1 ≠ 0)
    (nonzeroQ : (ZMod.chineseRemainder coprime K).2 ≠ 0) :
    4 * ((residueSquareSet (p * q) K).card : Int) =
      ((p : Int) + quadraticChar (ZMod p) (ZMod.chineseRemainder coprime K).1) *
      ((q : Int) + quadraticChar (ZMod q) (ZMod.chineseRemainder coprime K).2) := by
  have hp := two_mul_card_accepted_eq_quadraticChar
    (F := ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using oddP)
    (ZMod.chineseRemainder coprime K).1 nonzeroP
  have hq := two_mul_card_accepted_eq_quadraticChar
    (F := ZMod q) (by simpa only [ZMod.ringChar_zmod_n] using oddQ)
    (ZMod.chineseRemainder coprime K).2 nonzeroQ
  simp only [ZMod.card] at hp hq
  rw [card_residueSquareSet_crt coprime K,
    residueSquareSet_prime_eq, residueSquareSet_prime_eq, Nat.cast_mul]
  calc
    4 * (((acceptedResidues (ZMod.chineseRemainder coprime K).1).card : Int) *
        ((acceptedResidues (ZMod.chineseRemainder coprime K).2).card : Int)) =
        (2 * ((acceptedResidues (ZMod.chineseRemainder coprime K).1).card : Int)) *
        (2 * ((acceptedResidues (ZMod.chineseRemainder coprime K).2).card : Int)) := by ring
    _ = _ := by rw [hp, hq]

end QuadraticResidueStructure
