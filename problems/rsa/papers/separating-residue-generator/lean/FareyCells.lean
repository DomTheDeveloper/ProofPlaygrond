import Std

/-!
Arithmetic certificates for the rational endpoints of a Farey cell.

Dom the Developer
-/
namespace FareyCells

/-- Cross multiplication factors the difference of the two squared weighted
traces. Its signs certify the monotonicity used by the endpoint search. -/
theorem endpoint_difference (a b e f g h : Int) :
    (a*f+b*e)^2*(g*h) - (a*h+b*g)^2*(e*f) =
    (e*h-g*f)*(b^2*e*g-a^2*f*h) := by
  grind

/-- A determinant-one neighboring pair has an exact unit cross-difference
from each endpoint to the shared mediant. -/
theorem mediant_errors (a b c d : Int) (H : b*c-a*d=1) :
    (a+c)*b-a*(b+d)=1 ∧ c*(b+d)-(a+c)*d=1 := by
  constructor <;> grind

/-- The square discriminant check recovers the squared difference for any
true weighted sum. -/
theorem weighted_square (a b p q : Int) :
    (a*q+b*p)^2-4*a*b*(p*q)=(a*q-b*p)^2 := by
  grind

end FareyCells
