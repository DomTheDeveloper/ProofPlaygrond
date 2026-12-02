import RSA.ToothCatalogue
import Std

set_option exponentiation.threshold 4096

namespace RSA.ToothModels
open RSA.ToothCatalogue RSA.ToothGeometry

/-! Positive rational estimates are encoded by numerator/denominator.
The probability bounds below are arithmetic bounds under the stated sampling
law. A sample AUC and a deterministic decision theorem have different types. -/
def capBits (bits : Nat) := 2^bits-1
def upperHalf (N cap : Nat) := (cap^2+N)/(2*cap)
def bandEstimate (N a b : Nat) : Nat × Nat := (max (a*b) N,min (a*b) N)
/-- Cross-multiplied multiplicative error for the reflected band estimator. -/
theorem band_ratio {a b p q : Nat} (ha : 0<a) (lo : a≤p) (hi : p≤b) (ord : p≤q) :
    let estimate := bandEstimate (p*q) a b
    a*q*estimate.2 ≤ b*p*estimate.1 ∧ a*p*estimate.1 ≤ b*q*estimate.2 := by
  by_cases h : a*b ≤ p*q
  · simp only [bandEstimate,Nat.max_eq_right h,Nat.min_eq_left h]
    have h₁ := Nat.mul_le_mul_right (b*q) (Nat.mul_le_mul lo lo)
    have h₂ := Nat.mul_le_mul_right (a*q) (Nat.mul_le_mul hi hi)
    grind
  · have h' : p*q ≤ a*b := by omega
    have qb : q ≤ b := by
      by_cases bad : b<q
      · have e := Nat.mul_lt_mul_of_pos_left bad ha
        have f := Nat.mul_le_mul_right q lo
        omega
      · omega
    simp only [bandEstimate,Nat.max_eq_left h',Nat.min_eq_right h']
    have h₁ := Nat.mul_le_mul_right (a*p) (Nat.mul_le_mul qb qb)
    have aq := Nat.le_trans lo ord
    have h₂ := Nat.mul_le_mul_right (b*p) (Nat.mul_le_mul aq aq)
    grind

def ratioFromState (x y c : Nat) := ((y+c*x)^2,y^2)
def noCarryMaximum (N M floorSqrt : Nat) := M+N/M-2*(floorSqrt+1)
def nextTip (primes : List Nat) (P : Nat) := primes.find? (fun q => P<q)
def lowerPrime (primes : List Nat) (t : Nat) := (primes.filter (fun q => decide (q≤t))).getLast?
def integerIndex (i : Nat) :=
  let row := (1+Nat.sqrt (8*(i-1)+1))/2
  (row+1,i-row*(row-1)/2)
theorem sqrt_witness {n r : Nat} (lo : r*r≤n) (hi : n<(r+1)*(r+1)) : n.sqrt=r := by
  have ha := Nat.sqrt_le n
  have hb := Nat.lt_succ_sqrt n
  change n < (n.sqrt+1)*(n.sqrt+1) at hb
  by_cases h : r+1 ≤ n.sqrt
  · have e := Nat.mul_le_mul h h
    omega
  · by_cases h' : n.sqrt+1 ≤ r
    · have e := Nat.mul_le_mul h' h'
      omega
    · omega

theorem unrank_examples : integerIndex 14=(6,4) ∧ integerIndex 20=(7,5) := by
  have h₁ : Nat.sqrt 105 = 10 := sqrt_witness (by decide) (by decide)
  have h₂ : Nat.sqrt 153 = 12 := sqrt_witness (by decide) (by decide)
  simp [integerIndex, h₁, h₂]

def closedRows (N P : Nat) (columns : List Nat) :=
  columns.filter fun q => decide (2≤q ∧ q<P ∧ N=P*q)
def includesSquares (primeAt : Nat → Nat) (r : Nat) :=
  (List.range r).map fun c => term primeAt r (c+1)
def indexSumRow (s : Nat) (primeAt : Nat → Nat) :=
  (((List.range s).filter (fun c => decide (0<c ∧ 2*c<s))).map fun c => term primeAt (s-c) c)
def sameDigits (base : Nat) (digits : Nat → Nat → Nat) (p q : Nat) := digits base p = digits base q

theorem erased_wedge {N P a b : Nat} (hN : 0<N) (ha : 0<a) (hb : 0<b) :
    (b<P ∧ P*a<N ∧ N<P*b) ↔
    (whiteWedge N a b).1≤P ∧ P≤(whiteWedge N a b).2 := by
  simp only [whiteWedge,Nat.max_le]
  have uh : P≤(N-1)/a ↔ P*a≤N-1 := Nat.le_div_iff_mul_le ha
  have lh : N/b<P ↔ N<P*b := Nat.div_lt_iff_lt_mul hb
  omega

/-- The parameter bound for the initial square-form quotient branch:
s²<N and N+d²=(s+1)² imply b=1 if d²≤s and the factors differ. -/
theorem first_quotient_one {s u d : Nat} (hd : 1≤d) (h : u+d*d=2*s+1)
    (small : d*d≤s) : 2*s/u=1 := by
  have hd' := Nat.mul_le_mul hd hd
  have hu : 0<u := by omega
  apply Nat.div_eq_of_lt_le <;> omega

/-- Arithmetic core of the first-square necessity proof. The forward quotient
and either possible reverse square force the sharp bound on the half-gap. -/
theorem quotient_cutoff {s u b t d : Int} (dpos : 0<d) (_bpos : 0<b)
    (upper : 2*s<(b+1)*u) (remEq : u=2*s+1-d^2)
    (squareEq : t^2=1+b*(2*s-b*u)) (size : t^2≤2*s)
    (options : t=d ∨ t=2*d) : d^2≤s := by
  rcases options with h|h
  · subst t
    have e : (b-1)*((b+1)*u-2*s)=0 := by grind
    have either := Int.mul_eq_zero.mp e
    rcases either with z|z
    · have hb : b=1 := by omega
      subst b; grind
    · omega
  · subst t
    have hs : (2*d)^2=4*d^2 := by grind
    have hn : 0≤d*d := Int.mul_nonneg (by omega) (by omega)
    have he : d^2=d*d := by grind
    rw [hs] at size
    omega

def firstStep (N : Nat) : Bool :=
  let s := N.sqrt
  let u := N-s*s
  let b := 2*s/u
  let P := b*u-s
  let Q := 1+b*(s-P)
  let t := Q.sqrt
  let h := s-(s-P)%t
  let V := (N-h*h)/t
  let proper := fun z => 1<Nat.gcd z N && Nat.gcd z N<N
  t*t==Q && ((s+h)/V)*V==2*h && (proper V || proper h)

def firstCutoffClaim (p q : Nat) : Prop :=
    firstStep (p*q) = true ↔ firstTwoUpdates ((p*q).sqrt) ((q-p)/2)
theorem sharp_91 : firstCutoffClaim 7 13 ∧ (13-7)^2=4*(91:Nat).sqrt := by
  have h₁ : Nat.sqrt 91 = 9 := sqrt_witness (by decide) (by decide)
  have h₂ : Nat.sqrt 9 = 3 := sqrt_witness (by decide) (by decide)
  simp [firstCutoffClaim, firstStep, firstTwoUpdates, h₁, h₂] <;> decide

/-- Squared rational forms of the terminal rounding and componentwise relative-error bounds. -/
def roundsTo (N L y p : Nat) : Prop :=
  (2*p-1)^2*L^2 < 4*y^2*N ∧ 4*y^2*N < (2*p+1)^2*L^2
def relativeErrorBound (N q _y c t : Nat) : Prop :=
  (c*t)^4*N < 64*q^4
def rationalStrip (f g k j b c t : Int) : Prop :=
  j^2*f < k*g ∧ (b*j+c)^2*f-b^2*k*g=c*t

def ceilDiv (a b : Nat) := (a+b-1)/b
def B : Nat := 2^1023
def fourthCeil (k : Nat) := 1+(k-1).sqrt.sqrt
def sqrtCeil (k : Nat) := 1+(k-1).sqrt
def maxPrimeCount := ceilDiv (B*(2*125506*710-709*100000)) (100000*709*710)
def minHighPrimeCount :=
  B*(2*100000*1000*709-125506*1415*710)/(710*100000*1000*709)
def firstBoundCount (weights : List Nat) :=
  ceilDiv (32*B*(weights.map fourthCeil).sum) ((2*B^2).sqrt.sqrt) +
    3*(weights.map sqrtCeil).sum
def sampleDenominator := minHighPrimeCount*(minHighPrimeCount-1)
def firstNumerator (ws : List Nat) := maxPrimeCount*firstBoundCount ws

/-- Common denominator L times the product of weights for the two-update sum. -/
def secondBoundCount (weights : List Nat) :=
  let L := sqrtCeil B
  let den := L * weights.foldl (·*·) 1
  let one := fun k =>
    let J := (2*k).sqrt
    let T := 2*L*fourthCeil k
    let pairs := ((List.range J).map fun j0 =>
      let j := j0+1
      ((((List.range (2*j)).map (·+1)).filter (fun c => (2*j)%c==0)).map
        (fun c => 6*c*T*(den/k)+2*L*den)).sum).sum
    J*(288*B*(den/L)+2*den)+pairs
  ceilDiv ((weights.map one).sum) den

/-- Clearing the denominator in a uniform finite sampling law. The counts M, H
and C are, respectively, an upper bound on first primes, a lower bound on
high primes, and a uniform upper bound on admissible second integers. -/
theorem sampling_bound (success total M H C numerator denominator : Nat)
    (hits : success≤M*C) (cohort : H*(H-1)≤total)
    (budget : denominator*(M*C)<numerator*(H*(H-1))) :
    denominator*success<numerator*total :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hits)
    (Nat.lt_of_lt_of_le budget (Nat.mul_le_mul_left _ cohort))

def notebookProbabilityChecks : Bool :=
  firstNumerator weights21 * 10^147 < 5*sampleDenominator &&
  maxPrimeCount * secondBoundCount [1] * 10^148 < 8*sampleDenominator &&
  maxPrimeCount * secondBoundCount weights21 * 10^145 < 3*sampleDenominator

/-- Measured decimal AUCs are scaled by 1000. No population assertion. -/
def reportedAUC : List (String × Nat) :=
  [("pooled",513),("128-bit",515),("256-bit",508),("decoy",504),("withdrawn normalization",576),
   ("near factor 32-bit",588),("near factor 128-bit",544),("near factor 256-bit",519)]
def probeBench : List (Nat × Nat × Nat) :=
  [(40,3783,12004),(50,43067,25594),(60,5400000,117000),(70,58000000,420000),
   (80,26000000000,777000),(90,745000000,3800000)]
end RSA.ToothModels
