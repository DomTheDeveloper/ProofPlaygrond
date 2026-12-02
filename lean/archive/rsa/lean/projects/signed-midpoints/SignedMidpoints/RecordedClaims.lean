import SignedMidpoints.Instances
import SignedMidpoints.Measurements

/-! Specifications for external finite computations. These are propositions with
specific inputs. Defining them does not import an external result as an axiom. -/
noncomputable section
namespace SignedMidpoints
def cleared (N start length : ℤ) : Prop :=
  ∀ H : ℤ, start≤H → H<start+length → ¬ ∃ z : ℤ, H^2-N=z^2
def scannedWindows (N R t : ℤ) : Prop :=
  cleared N (R+1) (2^34) ∧ cleared N ((t*t+N)/(2*t)-2^33+1) (2^34)
def rsa280Windows := scannedWindows N280 R280 T280
def rsa2048Windows := scannedWindows N2048 R2048 T2048
def rsa280MultipliedScan : Prop :=
  ∀ k : ℕ, 1≤k → k≤2^20 → ∀ j : ℕ, j<256 →
    let m := (4*k:ℤ)*N280
    let a := (Nat.sqrt (m-1).toNat+1+j : ℕ)
    ¬ ∃ z : ℤ, (a:ℤ)^2-m=z^2
def rsa280Pollard : Prop :=
  let M := (Finset.range (10^6)).lcm (fun i => i+1)
  Nat.gcd (2^M-1) N280.toNat=1
def challengeLocalLowerBound : Prop :=
  let ok := fun (s : ℤ) => ∀ l : ℕ, l.Prime → l≤719 → localAllPowers N2048 s l
  let sums := fun (lo hi : ℤ) => {s : ℤ | lo≤s ∧ s≤hi ∧ ok s}
  let U := (2^1024-1:ℤ)
  2^881 < Set.ncard (sums (Nat.sqrt (4*N2048).toNat+1)
    (T2048+(N2048+T2048-1)/T2048-1)) ∧
  2^881 < Set.ncard (sums (T2048+N2048/T2048+1) (U+N2048/U))
def conditioning (N x : ℝ) := -4*Real.log (x^2/N)/(x-N/x)
def gaussianSeries (N : ℕ) (tau : ℝ) (lambda2 : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, gaussianTerm N (n+1) tau (lambda2 (n+1))
def gaussianEstimate (N : ℕ) (tau : ℝ) (lambda2 : ℕ → ℝ) : Prop :=
  0≤gaussianSeries N tau lambda2-lambda2 N ∧
    gaussianSeries N tau lambda2-lambda2 N≤gaussianBias N tau
def adaptiveContraction (a b lo hi : ℝ) : Prop :=
  a≤lo ∧ lo≤hi ∧ hi≤b ∧ hi-lo≤(b-a)/8
def harmonicError (N : ℕ) (p f observation : ℝ) : Prop :=
  |1-observation/2-cosineScore f (logRatio p (N/p))| ≤ 1/256+2*Real.pi/2047
def centerError (U width : ℝ) := U*((2:ℝ)^(width/4)-1)+1/2
def latticeRadius (N : ℝ) (m : ℕ) :=
  N^(radiusExponent m) * ((2:ℝ)^((m:ℝ)/2)*Real.sqrt (2*m+1))^(-(1:ℝ)/m)
end SignedMidpoints
