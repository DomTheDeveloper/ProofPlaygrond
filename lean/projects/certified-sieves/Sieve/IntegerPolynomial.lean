import Std

/-!
# Signed polynomial certificates

A polynomial is a finite list of integer coefficients in increasing degree
order.  `eval` uses Horner evaluation.  All transformations are proved to
preserve their stated evaluation semantics.

`antiderivativeCheck A E a` checks an explicit coefficient certificate for
A(x+1)-A(x)=a E(x).  The identity needs no sign assumption on a; clients
interpreting a as a positive common denominator must impose positivity there.
The checker makes no assertion about finding certificates, parser correctness,
or runtime bounds.  Trailing zero coefficients are permitted.
-/

namespace CertifiedSieve.IntegerPolynomial

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | c :: p, x => c + x * eval p x

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c + d) :: add p q

def scale (a : Int) : Poly → Poly
  | [] => []
  | c :: p => (a * c) :: scale a p

def neg (p : Poly) : Poly := scale (-1) p

def sub (p q : Poly) : Poly := add p (neg q)

/-- Multiply the represented polynomial by its variable. -/
def shiftDegree (p : Poly) : Poly := 0 :: p

/-- Substitute x+h, retaining an explicit integral coefficient list. -/
def shiftBy : Poly → Int → Poly
  | [], _ => []
  | c :: p, h =>
      let q := shiftBy p h
      add [c] (add (shiftDegree q) (scale h q))

def shiftOne (p : Poly) : Poly := shiftBy p 1

def zeroCheck : Poly → Bool
  | [] => true
  | c :: p => decide (c = 0) && zeroCheck p

theorem eval_nil (x : Int) : eval [] x = 0 := rfl

theorem eval_constant (c x : Int) : eval [c] x = c := by
  simp [eval]

theorem eval_add (p q : Poly) (x : Int) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons c p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons d q =>
      simp only [add, eval, ih, Int.mul_add]
      omega

theorem eval_scale (a : Int) (p : Poly) (x : Int) :
    eval (scale a p) x = a * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons c p ih =>
    simp only [scale, eval, ih, Int.mul_add]
    ac_rfl

theorem eval_neg (p : Poly) (x : Int) : eval (neg p) x = -eval p x := by
  simp [neg, eval_scale]

theorem eval_sub (p q : Poly) (x : Int) :
    eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_neg]
  omega

theorem eval_shiftDegree (p : Poly) (x : Int) :
    eval (shiftDegree p) x = x * eval p x := by
  simp [shiftDegree, eval]

theorem eval_shiftBy (p : Poly) (h x : Int) :
    eval (shiftBy p h) x = eval p (x + h) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [shiftBy, eval_add, eval_constant, eval_shiftDegree,
      eval_scale, ih, eval, Int.add_mul]
    omega

theorem eval_shiftOne (p : Poly) (x : Int) :
    eval (shiftOne p) x = eval p (x + 1) :=
  eval_shiftBy p 1 x

theorem zeroCheck_eq_true_iff (p : Poly) :
    zeroCheck p = true ↔ ∀ c, c ∈ p → c = 0 := by
  induction p with
  | nil => simp [zeroCheck]
  | cons c p ih => simp [zeroCheck, ih]

theorem zeroCheck_sound (p : Poly) (accepted : zeroCheck p = true) (x : Int) :
    eval p x = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have ha : c = 0 ∧ zeroCheck p = true := by
      simpa [zeroCheck] using accepted
    simp [eval, ha.1, ih ha.2]

/-- Coefficient residual for a discrete antiderivative identity. -/
def differenceResidual (A E : Poly) (a : Int) : Poly :=
  sub (sub (shiftOne A) A) (scale a E)

def antiderivativeCheck (A E : Poly) (a : Int) : Bool :=
  zeroCheck (differenceResidual A E a)

theorem eval_differenceResidual (A E : Poly) (a x : Int) :
    eval (differenceResidual A E a) x =
      eval A (x + 1) - eval A x - a * eval E x := by
  simp only [differenceResidual, eval_sub, eval_shiftOne, eval_scale]

theorem antiderivativeCheck_sound (A E : Poly) (a : Int)
    (accepted : antiderivativeCheck A E a = true) (x : Int) :
    eval A (x + 1) - eval A x = a * eval E x := by
  have hz := zeroCheck_sound (differenceResidual A E a) accepted x
  rw [eval_differenceResidual] at hz
  omega

/-- Integer polynomials respect congruent inputs, including zero or negative
moduli under Lean's Euclidean remainder convention. -/
theorem eval_congruent (p : Poly) (D x y : Int)
    (same : x % D = y % D) : eval p x % D = eval p y % D := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [eval]
    rw [Int.add_emod c (x * eval p x), Int.add_emod c (y * eval p y),
      Int.mul_emod x (eval p x) D, Int.mul_emod y (eval p y) D, same, ih]

theorem eval_periodic_mod (p : Poly) (D n : Int) :
    eval p (n + D) % D = eval p n % D := by
  apply eval_congruent
  exact Int.add_emod_self

/-- A kernel-evaluated certificate for a discrete antiderivative of x². -/
theorem square_antiderivative_certificate :
    antiderivativeCheck [0, 1, -3, 2] [0, 0, 1] 6 = true := by
  decide

/-- A kernel-evaluated certificate for a discrete antiderivative of x³. -/
theorem cubic_antiderivative_certificate :
    antiderivativeCheck [0, 0, 1, -2, 1] [0, 0, 0, 1] 4 = true := by
  decide

end CertifiedSieve.IntegerPolynomial

#print axioms CertifiedSieve.IntegerPolynomial.eval_nil
#print axioms CertifiedSieve.IntegerPolynomial.eval_constant
#print axioms CertifiedSieve.IntegerPolynomial.eval_add
#print axioms CertifiedSieve.IntegerPolynomial.eval_scale
#print axioms CertifiedSieve.IntegerPolynomial.eval_neg
#print axioms CertifiedSieve.IntegerPolynomial.eval_sub
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftDegree
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftBy
#print axioms CertifiedSieve.IntegerPolynomial.eval_shiftOne
#print axioms CertifiedSieve.IntegerPolynomial.zeroCheck_eq_true_iff
#print axioms CertifiedSieve.IntegerPolynomial.zeroCheck_sound
#print axioms CertifiedSieve.IntegerPolynomial.eval_differenceResidual
#print axioms CertifiedSieve.IntegerPolynomial.antiderivativeCheck_sound
#print axioms CertifiedSieve.IntegerPolynomial.eval_congruent
#print axioms CertifiedSieve.IntegerPolynomial.eval_periodic_mod

#print axioms CertifiedSieve.IntegerPolynomial.square_antiderivative_certificate
#print axioms CertifiedSieve.IntegerPolynomial.cubic_antiderivative_certificate
