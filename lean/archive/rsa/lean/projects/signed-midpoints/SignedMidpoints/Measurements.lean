import SignedMidpoints.Analytic
import SignedMidpoints.Geometry

noncomputable section
namespace SignedMidpoints
open Real
def logRatio (p q : ℝ) := log (p/q)/log 2
def frequency (N : ℝ) (m : ℕ) := 2*m/(log N/log 2)
def harmonic (N p : ℝ) (m : ℕ) := 4*sin (2*π*m*log p/log N)^2
def cosineScore (f z : ℝ) := cos (π*f*z)
def grayDigit (n : ℕ) : ℕ := (n%2+(n/2)%2)%2
theorem gray_inverse (x y : Bool) : xor x (xor x y)=y := by cases x <;> cases y <;> decide
def gainBound (d k : ℕ) := 4*d^2*2^(k+(k+d-1)/d)
def latticeDimension (m : ℕ) := 2*m+1
def latticeDet (m N X : ℕ) := N^(m*(m+1)/2)*X^(latticeDimension m*(latticeDimension m-1)/2)
def radiusExponent (m : ℝ) := m/(4*m+2)
theorem quarter_gap (m : ℝ) (hm : 0≤m) : 1/4-radiusExponent m=1/(8*m+4) := by
  unfold radiusExponent; field_simp <;> ring
theorem finite_radii : radiusExponent 1=1/6 ∧ radiusExponent 2=1/5 ∧ radiusExponent 3=3/14 ∧ radiusExponent 9=9/38 := by norm_num [radiusExponent]
def readingWidth (r : ℕ) : ℝ := (1/8)^r
theorem width_step (r : ℕ) : readingWidth (r+1)=readingWidth r/8 := by simp [readingWidth,pow_succ,div_eq_mul_inv]
def localSum (N S m : ℤ) := ∃ a : ℤ, (a^2-S*a+N) ≡ 0 [ZMOD m]
def localAllPowers (N S : ℤ) (p : ℕ) := ∀ k : ℕ, localSum N S (p^k)
def oddSimpleClasses (ell legendre : ℤ) := (ell-2-legendre)/2
def oddDensity (ell : ℝ) (square : Bool) :=
  if square then (ell-3)/(2*ell)+1/(ell*(ell+1)) else (ell-1)/(2*ell)
def twoDensity (N : ℕ) : ℚ := if N%4=3 then 1/8 else if N%8=5 then 1/16 else 1/48
def sumBinBudget (k b : ℕ) := 2^(k-b-2)
theorem precision_budgets : sumBinBudget 1024 1022=1 ∧ sumBinBudget 1024 1002=1048576 := by decide +kernel
def signedSlope (c r : ℝ) := 2*c*log r
def allowsSign (m y center x : ℝ) (sign : ℤ) := |m*(center+sign*x)-y|≤1/2
def gaussianTerm (N n : ℕ) (tau v : ℝ) := v*((N:ℝ)/n)^2*exp (-tau^2*(log ((N:ℝ)/n))^2/2)
def gaussianBias (N tau : ℝ) :=
  let a := tau^2/(8*N^2)
  8*(log (2*N))^2*exp (-a)/(1-exp (-a))+3*N^2*exp (-tau^2*(log 2)^2/2)
def realDelta (x : ℝ) := 4*exp (-2)*sinh x^2
def finiteClassValue (D : ℕ) (chi : ℕ → ℤ) : ℚ :=
  -(∑ a ∈ Finset.range D, (a:ℚ)*chi a)/D
def gammaSlope (M : ℕ) (psi : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Finset.range M, (psi (j+1):ℝ)*log (Real.Gamma ((j+1:ℕ)/ (M:ℝ)))
/-- An explicitly bounded *direction* algorithm. The machine, its bit-step
    evaluator, and binary input/output conventions must be fixed by the caller. -/
def DirectionRequirement (run : ℕ → ℕ → ℕ → Option Bool) : Prop :=
  ∃ C d : ℕ, ∀ p q t : ℕ, p.Prime → q.Prime → q<p → Nat.sqrt (p*q)<t →
    run (p*q) t (C*((p*q).log2+t.log2+2)^d)=some (decide (t<p))
end SignedMidpoints
