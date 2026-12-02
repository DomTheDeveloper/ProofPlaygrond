import Std

/-! Algebra and finite residue identities for the balanced half-sum window. -/
namespace SawtoothWindowGeometry

theorem gapIdentity (p q : Int) :
    (p + q)^2 - 4 * (p*q) = (p-q)^2 := by grind

/-- Clearing denominators in the envelope for a ratio bounded by A/B. -/
theorem ratioIdentity (a b p q : Int) :
    (a+b)^2 * (p*q) - a*b*(p+q)^2 = (a*q-b*p)*(a*p-b*q) := by grind

theorem ratioBound (a b p q : Int) (upper : b*p ≤ a*q) (lower : b*q ≤ a*p) :
    a*b*(p+q)^2 ≤ (a+b)^2 * (p*q) := by
  have h := Int.mul_nonneg (show 0 ≤ a*q-b*p by omega) (show 0 ≤ a*p-b*q by omega)
  rw [← ratioIdentity] at h
  omega

theorem balancedBound (p q : Int) (ordered : q ≤ p)
    (balanced : p ≤ 2*q) : 2*(p+q)^2 ≤ 9*(p*q) := by
  have h := ratioBound 2 1 p q (by omega) (by omega)
  simpa using h

theorem weightedSquare (a b p q : Int) :
    (a*p+b*q)^2 - 4*(a*b)*(p*q) = (a*p-b*q)^2 := by grind

/-- The three-point interpolation identity after multiplying by y(1+y). -/
theorem curvatureIdentity (a b y : Int) :
    y*(a+b) + (a*y^4+b) - (1+y)*(a*y^2+b) = a*y*(1+y)*(y-1)^2 := by grind

theorem oddSquareEight : ∀ p : Fin 8, p.val % 2 = 1 → p*p = 1 := by decide

theorem weightedResidue : ∀ a b p q : Fin 8, p.val % 2 = 1 →
    a*p+b*q = (a+b*(p*q))*p := by
  intro a b p q hp
  have h := oddSquareEight p hp
  grind

end SawtoothWindowGeometry
