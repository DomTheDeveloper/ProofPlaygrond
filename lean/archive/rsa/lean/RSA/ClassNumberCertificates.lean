import RSA.ClassNumberMoments

namespace RSA.SawtoothIII

/-- A certified enclosure entirely above or below a row threshold fixes its turn. -/
theorem enclosureTurn (lo hi u n p r : Nat) (hu : u = 2*(n+p))
    (hl : lo ≤ u) (hh : u ≤ hi) :
    (2*(n+r) < lo → r < p) ∧ (hi < 2*(n+r) → p < r) := by omega

/-- The two adjacent integer cubes certify both strict directions at m.
The quantities are integers so a negative signed error remains meaningful. -/
def cubeCut (m : Int) : Int := 2*(1+m^3)

theorem cubeGap (a v m : Int)
    (errLo : a - v < cubeCut m - cubeCut (m-1))
    (errHi : v - a < cubeCut (m+1) - cubeCut m) :
    (v ≤ cubeCut (m-1) → a < cubeCut m) ∧
    (cubeCut (m+1) ≤ v → cubeCut m < a) := by omega

/-- Half the lower cube-spacing exceeds N for the balanced factors in the paper. -/
theorem balancedSpacing (p q : Int) (hq : 3 ≤ q) (hp : p ≤ 2*q) :
    p*q < q^3 - (q-1)^3 := by
  have ha : 0 ≤ (q-3)*q := Int.mul_nonneg (by omega) (by omega)
  have hb : 0 ≤ (2*q-p)*q := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Pointwise identity that converts the weight-six trace into an energy. -/
theorem energyKernel (n t : Int) :
    (n-t^2)^2 = (t^4-3*n*t^2+n^2) + n*t^2 := by grind

/-- Arithmetic final step of the variance bound after clearing denominators. -/
theorem varianceFloor (n massSq valueSq : Nat) (hn : 72 ≤ n)
    (hm : n^4 ≤ 4*massSq) (hv : valueSq ≤ 9*n^3) :
    n^4 + 8*valueSq ≤ 8*massSq := by
  have h : 72*n^3 ≤ n*n^3 := Nat.mul_le_mul_right _ hn
  have e : n*n^3 = n^4 := by simp [Nat.pow_succ, Nat.mul_comm]
  omega

#print axioms balancedSpacing
#print axioms energyKernel
#print axioms varianceFloor
#print axioms upperMoment
#print axioms lowerMoment
#print axioms upperTurn
#print axioms lowerTurn
#print axioms enclosureTurn
#print axioms cubeGap

end RSA.SawtoothIII
