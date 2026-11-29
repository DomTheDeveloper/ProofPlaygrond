module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Factoring.Query

/-- For the second 2,048-bit control, even the geometric mean of a common-weight
    basis's determinant cannot certify the full width against the real p*D.
    Here 2698 lower-bounds log₂(NM), 1023 is the window exponent, and 1638
    strictly upper-bounds log₂(pD). This is a certificate limitation. -/
theorem commonWeightLimit (d m : ℕ) (dim : 2 ≤ d) :
    2*d*1638*m ≤ 2698*m*(m+1)+1023*d*(d-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le dim
  have sub : 2+k-1 = 1+k := by omega
  rw [sub]
  zify
  have square := sq_nonneg (2*2698*(m:ℤ)+2698-2*(2+(k:ℤ))*1638)
  nlinarith only [square,sq_nonneg (k:ℤ),Int.natCast_nonneg k]

#print axioms Factoring.Query.commonWeightLimit
end Factoring.Query
