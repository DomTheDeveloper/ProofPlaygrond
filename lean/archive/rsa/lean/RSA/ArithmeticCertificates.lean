import RSA.GeneralizedSieve
import RSA.EquationFamilies

/-!
# Arithmetic instances of the certified-filter interface

The executable part of these constructions is a supplied Boolean predicate or
an interval-membership test. Their mathematical certificates are explicit
arguments. A shared certificate may be pulled back along different weighted
coordinate maps; equality of the coefficient products is sufficient for this
reuse, without identifying the maps or their inverse images.

Intervals are half open. A block certificate excludes square discriminants
throughout the stated interval; it is not inferred from a zero floor count.
This module does not construct certificates by an arithmetic search.
-/

namespace RSA.ArithmeticCertificates

open RSA.GeneralizedSieve RSA.EquationFamilies

/-- The integer product relation, with no implicit primality or sign assumptions. -/
def ProductRelation (N : Int) (pair : Int × Int) : Prop :=
  N = pair.1 * pair.2

/-- A problem-specific domain restriction, such as positivity and ordering,
must be stated before using the generic existence or singleton theorems. -/
def AdmissibleProductRelation (N : Int) (admissible : Int × Int → Prop)
    (pair : Int × Int) : Prop := ProductRelation N pair ∧ admissible pair

/-- The exact necessary condition on a free weighted coordinate. -/
def SquareCoordinate (N multiplier coordinate : Int) : Prop :=
  IsSquare (discriminant N multiplier coordinate)

theorem weighted_coordinate_valid (N M a b : Int) (key : a * b = M)
    (pair : Int × Int) (good : ProductRelation N pair) :
    SquareCoordinate N M (weightedSum a b pair.1 pair.2) := by
  rw [← key]
  exact weighted_discriminant_isSquare N a b pair.1 pair.2 good

/-- Transport a shared free-coordinate test to any row with the certified key. -/
def rowFilter (N M a b : Int) (key : a * b = M)
    (test : CertifiedFilter (SquareCoordinate N M)) :
    CertifiedFilter (ProductRelation N) :=
  pullback (fun pair => weightedSum a b pair.1 pair.2) test
    (weighted_coordinate_valid N M a b key)

theorem rowFilter_keep (N M a b : Int) (key : a * b = M)
    (test : CertifiedFilter (SquareCoordinate N M)) (pair : Int × Int) :
    (rowFilter N M a b key test).keep pair =
      test.keep (weightedSum a b pair.1 pair.2) := rfl

theorem rowFilter_preserves (N M a b : Int) (key : a * b = M)
    (test : CertifiedFilter (SquareCoordinate N M)) (pair : Int × Int)
    (good : ProductRelation N pair) :
    (rowFilter N M a b key test).keep pair = true :=
  (rowFilter N M a b key test).preserves pair good

/-- Restrict the arithmetic instance to the explicitly chosen solution domain.
The unrestricted integer relation has sign and ordering symmetries. -/
def admissibleRowFilter (N M a b : Int) (key : a * b = M)
    (admissible : Int × Int → Prop)
    (test : CertifiedFilter (SquareCoordinate N M)) :
    CertifiedFilter (AdmissibleProductRelation N admissible) :=
  pullback id (rowFilter N M a b key test) (fun _ good => good.1)

theorem admissibleRowFilter_keep (N M a b : Int) (key : a * b = M)
    (admissible : Int × Int → Prop)
    (test : CertifiedFilter (SquareCoordinate N M)) (pair : Int × Int) :
    (admissibleRowFilter N M a b key admissible test).keep pair =
      test.keep (weightedSum a b pair.1 pair.2) := rfl

/-- A supplied residue test must accept the residue of every integer square. -/
def SquareResidueCertificate (modulus : Int) (allowed : Int → Bool) : Prop :=
  ∀ root : Int, allowed (root ^ 2 % modulus) = true

/-- The modulus may be arbitrary for preservation; finite residue enumeration
would additionally need a positive modulus and a complete residue system. -/
def residueSquareFilter (modulus : Int) (allowed : Int → Bool)
    (certificate : SquareResidueCertificate modulus allowed) :
    CertifiedFilter IsSquare where
  keep value := allowed (value % modulus)
  preserves value good := by
    rcases good with ⟨root, hroot⟩
    rw [hroot]
    exact certificate root

def residueCoordinateFilter (N M modulus : Int) (allowed : Int → Bool)
    (certificate : SquareResidueCertificate modulus allowed) :
    CertifiedFilter (SquareCoordinate N M) :=
  pullback (discriminant N M) (residueSquareFilter modulus allowed certificate)
    (fun _ good => good)

theorem residueCoordinateFilter_keep (N M modulus : Int) (allowed : Int → Bool)
    (certificate : SquareResidueCertificate modulus allowed) (coordinate : Int) :
    (residueCoordinateFilter N M modulus allowed certificate).keep coordinate =
      allowed (discriminant N M coordinate % modulus) := rfl

/-- An exact certificate for every coordinate of the half-open block [lo, hi). -/
structure BlockCertificate (N M lo hi : Int) : Prop where
  nonsquare : ∀ coordinate : Int, lo ≤ coordinate → coordinate < hi →
    ¬ SquareCoordinate N M coordinate

/-- Restricting an already certified block needs no new arithmetic information. -/
theorem restrictBlock (N M lo hi innerLo innerHi : Int)
    (certificate : BlockCertificate N M lo hi)
    (left : lo ≤ innerLo) (right : innerHi ≤ hi) :
    BlockCertificate N M innerLo innerHi := by
  constructor
  intro coordinate hleft hright
  exact certificate.nonsquare coordinate (Int.le_trans left hleft)
    (Int.lt_of_lt_of_le hright right)

/-- Adjacent half-open blocks compose with the shared endpoint belonging only
to the right block. This statement concerns certificates, not evaluation cost. -/
theorem joinBlocks (N M lo middle hi : Int)
    (left : BlockCertificate N M lo middle)
    (right : BlockCertificate N M middle hi) :
    BlockCertificate N M lo hi := by
  constructor
  intro coordinate hleft hright
  by_cases hmiddle : coordinate < middle
  · exact left.nonsquare coordinate hleft hmiddle
  · exact right.nonsquare coordinate (by omega) hright

def blockExclusion (N M lo hi : Int) (certificate : BlockCertificate N M lo hi) :
    CertifiedExclusion (SquareCoordinate N M) where
  excludes coordinate := decide (lo ≤ coordinate ∧ coordinate < hi)
  refutes coordinate excluded := by
    have h : lo ≤ coordinate ∧ coordinate < hi := of_decide_eq_true excluded
    exact certificate.nonsquare coordinate h.1 h.2

def blockFilter (N M lo hi : Int) (certificate : BlockCertificate N M lo hi) :
    CertifiedFilter (SquareCoordinate N M) :=
  ofExclusion (blockExclusion N M lo hi certificate)

theorem blockFilter_accepts_iff (N M lo hi : Int)
    (certificate : BlockCertificate N M lo hi) (coordinate : Int) :
    (blockFilter N M lo hi certificate).keep coordinate = true ↔
      ¬ (lo ≤ coordinate ∧ coordinate < hi) := by
  simp [blockFilter, blockExclusion, ofExclusion]
  omega

/-- One block certificate induces separate, valid exclusions for every row
with this multiplier. The inverse-image regions need not be equal or disjoint. -/
def rowBlockFilter (N M a b lo hi : Int) (key : a * b = M)
    (certificate : BlockCertificate N M lo hi) :
    CertifiedFilter (ProductRelation N) :=
  rowFilter N M a b key (blockFilter N M lo hi certificate)

theorem rowBlockFilter_accepts_iff (N M a b lo hi : Int) (key : a * b = M)
    (certificate : BlockCertificate N M lo hi) (pair : Int × Int) :
    (rowBlockFilter N M a b lo hi key certificate).keep pair = true ↔
      ¬ (lo ≤ weightedSum a b pair.1 pair.2 ∧
        weightedSum a b pair.1 pair.2 < hi) :=
  blockFilter_accepts_iff N M lo hi certificate (weightedSum a b pair.1 pair.2)

theorem certified_block_excludes_row (N M a b lo hi : Int) (key : a * b = M)
    (certificate : BlockCertificate N M lo hi) (pair : Int × Int)
    (inside : lo ≤ weightedSum a b pair.1 pair.2 ∧
      weightedSum a b pair.1 pair.2 < hi) :
    ¬ ProductRelation N pair := by
  intro good
  exact certificate.nonsquare _ inside.1 inside.2
    (weighted_coordinate_valid N M a b key pair good)

end RSA.ArithmeticCertificates
