import Std

/-!
# Exact additive scan updates for an affine multiplication block

By Dom the Developer. These are local update identities and one canonical
residue step. No running-time, global completeness, or factoring claim is
encoded in these lemmas.
-/

namespace ReverseRoutes.AffineScan

def wrapBit (M B v : Int) : Int := if M ≤ v+B then 1 else 0

/-- Canonical affine residues advance by one addition and at most one subtraction. -/
theorem canonical_residue_step (M B v : Int)
    (_hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hv0 : 0 ≤ v) (hvM : v < M) :
    (v+B)%M=v+B-wrapBit M B v*M := by
  by_cases hwrap : M ≤ v+B
  · simp only [wrapBit, ite_eq_left hwrap, Int.one_mul]
    calc
      (v+B)%M = (v+B-M)%M := by simp
      _ = v+B-M := Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [wrapBit, ite_eq_right hwrap, Int.zero_mul, Int.sub_zero]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- An updated residue yields the corresponding updated high-block operand. -/
theorem operand_step (b M v B e : Int) :
    b+M*(v+B-e*M)=(b+M*v)+M*B-e*M*M := by
  grind

/-- The next candidate product is an additive update with a wrap correction. -/
theorem product_step (q p M B e : Int) :
    (q+M)*(p+M*B-e*M*M)=
      q*p+(M*p+M*B*q+M*M*B)-e*(M*M*(q+M)) := by
  grind

/-- The first-difference accumulator also has an additive update. -/
theorem difference_step (q p M B e : Int) :
    M*(p+M*B-e*M*M)+M*B*(q+M)+M*M*B=
      (M*p+M*B*q+M*M*B)+2*M*M*B-e*M*M*M := by
  grind

/-- The wrap-correction accumulator advances by a fixed integer. -/
theorem correction_step (q M : Int) :
    M*M*((q+M)+M)=M*M*(q+M)+M*M*M := by
  grind

/-- One simultaneous scan update preserves all three arithmetic invariants. -/
theorem simultaneous_step (q p M B e F D W : Int)
    (hF : F=q*p) (hD : D=M*p+M*B*q+M*M*B)
    (hW : W=M*M*(q+M)) :
    F+D-e*W=(q+M)*(p+M*B-e*M*M) ∧
    D+2*M*M*B-e*M*M*M=
      M*(p+M*B-e*M*M)+M*B*(q+M)+M*M*B ∧
    W+M*M*M=M*M*((q+M)+M) := by
  rw [hF, hD, hW]
  exact ⟨(product_step q p M B e).symm,
    (difference_step q p M B e).symm, (correction_step q M).symm⟩

end ReverseRoutes.AffineScan
