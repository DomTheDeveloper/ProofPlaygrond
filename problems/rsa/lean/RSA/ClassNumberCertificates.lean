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

#print axioms upperMoment
#print axioms lowerMoment
#print axioms upperTurn
#print axioms lowerTurn
#print axioms enclosureTurn
#print axioms cubeGap

end RSA.SawtoothIII
