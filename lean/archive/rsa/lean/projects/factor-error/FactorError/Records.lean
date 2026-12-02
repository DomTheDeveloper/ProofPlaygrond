import FactorError.Cases
import FactorError.Geometry
import FactorError.Extensions

namespace FactorError.Records
open FactorError.Cases
noncomputable section
/-- Original cohort values are data given to four or five decimal places. All
columns are percentages. A population bound and empirical extrema have different quantifiers. -/
structure Observation where
  guesses : ℕ
  boundPercent : ℚ
  medianPercent : ℚ
  maximumPercent : ℚ
deriving DecidableEq

def original192 : List Observation := [
  ⟨1,17.1573,4.3685,15.4127⟩,⟨18,0.9627,0.2367,0.9056⟩,
  ⟨100,0.1733,0.0555,0.1671⟩,⟨2048,0.00846,0.00210,0.00723⟩]

def originalPassMillis : ℚ := 12.6
def originalTimingRuns : ℕ := 15
def baselineRate : ℕ := 10^9
def learnedCorrect : List ℕ := [501,493,480]
def positiveLabels : ℕ := 507
def heldoutSize : ℕ := 1000

def continuousLo (n : ℕ) : ℝ := (n:ℝ)/2^1024
def continuousHi (n : ℕ) : ℝ := Real.sqrt n
def integerLo (n b : ℕ) := max (2^(b-1)) ((n+2^b-2)/(2^b-1))
def harmonicEstimate (n : ℕ) := harmonic (continuousLo n) (continuousHi n)
def transferred (n control p : ℕ) : ℝ := harmonicEstimate n*p/harmonicEstimate control
def percentError (estimate trueValue : ℝ) := 100*(estimate/trueValue-1)
def confirmProduct (n p q : ℕ) : Bool := decide (1<p ∧ p≤q ∧ p*q=n)

theorem controls_confirm : confirmProduct n19 p19 q19=true ∧ confirmProduct n20 p20 q20=true := by decide
theorem transfer_identity (c s p : ℝ) (hs : s≠0) (hp : p≠0) :
    c/(1+percentError s p/100)=c*p/s := by
  unfold percentError; rw [show ∀ e : ℝ, 100*e/100=e by intro e; ring]; exact anchor_transfer hs hp

def oddBelow : ℕ → ℕ
  | 0 => 0
  | n+1 => oddBelow n + (if n%2=1 then 1 else 0)

theorem odd_below_eq (n : ℕ) : oddBelow n=n/2 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [oddBelow,ih]; split <;> omega
theorem odd_inclusive (l u : ℕ) : oddBelow (u+1)-oddBelow l=oddPositions l u := by
  rw [odd_below_eq,odd_below_eq]; rfl

def smallDivisorMiss (N limit : ℕ) := ∀ d, 2≤d → d≤limit → ¬d∣N
def squareScanMiss (N start count : ℕ) := ∀ h, start≤h → h<start+count → ∀ v : ℕ, h^2≠N+v^2
def geometricGuess (N : ℕ) (i M : ℕ) : ℝ :=
  continuousLo N*(stepRatio (continuousLo N) (continuousHi N) M)^i
def cellGuess (N i M : ℕ) : ℝ :=
  harmonic (geometricGuess N i M) (geometricGuess N (i+1) M)
def gridMiss (N M : ℕ) : Prop := ∀ i<M, ¬ (round (cellGuess N i M)) ∣ (N:ℤ)
def case21DirectRecord : Prop :=
  smallDivisorMiss n21 2000000 ∧ squareScanMiss n21 ((n21-1).sqrt+1) 1000000 ∧ gridMiss n21 2048
def case21UnknownDirection : Prop := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p<q ∧ p*q=n21 ∧ p^4*2^2048>n21^3

def case21MinusOrderRecord : Prop :=
  ∀ r : ℕ, Nat.Prime r → r∣n21 → sparseObstruction (r-1) 100000 100000000
def case21PlusOrderRecord : Prop :=
  ∃ r : ℕ, Nat.Prime r ∧ r∣n21 ∧ sparseObstruction (r+1) 20000 2000000

/-- Definition of the grid's sufficient time projection. Both inputs are modeled as real numbers. -/
def gridThreshold (L U : ℝ) := Real.log (U/L)/Real.log ((1+1/(2*U))/(1-1/(2*U)))
def smallSideCover (side radius : ℕ) := (side+2*radius)/(2*radius+1)

theorem signed_offset_examples :
    Nat.powMod 2 ((2466988879+1)/2-49669) 2466988879=2^31 ∧
    Nat.powMod 2 ((2466988879+1)/2-49710) 2466988879*2^10 %2466988879=1 ∧
    (49700:ℕ)^2=2466988879+1761^2 := by decide +kernel
end
end FactorError.Records
