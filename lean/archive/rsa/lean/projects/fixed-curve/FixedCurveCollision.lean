import Init

namespace FixedCurveCollision

def N : Nat := 2326981664014727582718789409779272096176399345327619480698638841
def p : Nat := 42678434690689936321894022265043
def q : Nat := 54523594430756986474678777350787
def x618 : Nat := 1552966344219626164321180179112761283224040068283487939884895422
def x2982 : Nat := 1265312731178801247000889584031999969194168634036549512134575490

/-- The integer residues output by the curve calculation give a proper split. -/
theorem split_certificate :
    Nat.gcd N (x618 - x2982) = q ∧ p * q = N ∧ 1 < q ∧ q < N := by decide

def dicksonPair (t : Nat) : Nat → Nat × Nat
  | 0 => (2, t)
  | k+1 => let (a,b) := dicksonPair t k; (b, t*b-a)

/-- The sign giving the second-stage collision is plus. -/
theorem scalar_certificate :
    ((dicksonPair 618 13).1 + (dicksonPair 2982 13).1) % 3304317769 = 0 ∧
    ((dicksonPair 618 13).1 + (dicksonPair 2982 13).1) % 64259983065329 ≠ 0 ∧
    (dicksonPair 618 13).1 % 64259983065329 ≠
      (dicksonPair 2982 13).1 % 64259983065329 := by decide

#print axioms split_certificate
#print axioms scalar_certificate
end FixedCurveCollision
