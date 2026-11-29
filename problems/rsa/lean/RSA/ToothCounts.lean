import RSA.ToothCertificate
import Std

/-! Integer numerators for the truncated prime-power models. The denominator in
a Model is shared by its density coefficients. A separate list counts
progressions using their original (usually shorter) moduli. -/
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace RSA.ToothCounts
open RSA.ToothCertificate

def splitBases : List Nat := [17,41,43,47,53,61,67,71,73,83,97,107,109,113,131,137,139,157,179,181,223,241,269,281,293,317,367,373,397,409,419,421,431,443,449,457,461,479,487,491,499,503,521,541,547,557,563,599,601,607,617,619,631,653,659,661,683,691]
def inertBases : List Nat := [3,5,7,11,13,19,23,29,31,37,59,79,89,101,103,127,149,151,163,167,173,191,193,197,199,211,227,229,233,239,251,257,263,271,277,283,307,311,313,331,337,347,349,353,359,379,383,389,401,433,439,463,467,509,523,569,571,577,587,593,613,641,643,647,673,677,701]
def nonzeroClasses (r : Nat) (split : Bool) := if split then (r-3)/2 else (r-1)/2
def firstPowerClasses (r : Nat) (split : Bool) := if split then (r+1)/2 else (r-1)/2
def layerClasses (r : Nat) := r-1
def infiniteDensity (r : Nat) (split : Bool) : Nat × Nat :=
  if split then ((r-3)*(r+1)+2,2*r*(r+1)) else (r-1,2*r)

def squareResidues (r : Nat) := ((List.range r).map fun y => y*y%r).eraseDups
def splitTableOK (r : Nat) (split : Bool) : Bool := ((squareResidues r).contains (N%r)) == split

theorem partition_sizes : splitBases.length=58 ∧ inertBases.length=67 := by decide
theorem prime_partition : (entries.map Prod.fst).all (fun r => splitBases.contains r != inertBases.contains r) = true ∧
    (splitBases++inertBases).all (fun r => (entries.map Prod.fst).contains r) = true := by
  set_option maxRecDepth 5000 in decide +kernel

/-- Coefficients of (u+vz)P(z), in increasing degree. -/
def linear (u v : Nat) (xs : List Nat) : List Nat :=
  List.zipWith (·+·) ((xs.map (u*·))++[0]) (0::xs.map (v*·))

structure Model where
  mass : List Nat
  den : Nat
  counts : List Nat

def baseRegular := 2*inertBases.foldl (fun a r => a*((r-1)/2)) 1
def baseDen := inertBases.foldl (·*·) 16

def addPrime (K : Nat) (tail : Bool) (model : Model) (r : Nat) : Model :=
  let M := r^(2*K+2)
  let u := (r-3)/2
  let extra := if tail then 2 else 0
  let v := ((List.range K).map fun j => (r-1)*(M/r^(2*(j+1)+1))).sum+extra
  ⟨linear (u*(M/r)) v model.mass, model.den*M,
    linear u (K*(r-1)+extra) model.counts⟩

def model (K : Nat) (tail : Bool) : Model :=
  splitBases.foldl (addPrime K tail) ⟨[baseRegular],baseDen,[baseRegular]⟩

def boundsAt (L : Nat) (K : Nat) : List (Nat × Nat) :=
  let lo := model K false
  let hi := model K true
  let a := List.zipWith (fun mass c => (L*mass+lo.den-1)/lo.den-c) lo.mass lo.counts
  let b := List.zipWith (fun mass c => L*mass/hi.den+c) hi.mass hi.counts
  a.zip b

def intersect (a b : Nat × Nat) := (max a.1 b.1,min a.2 b.2)
def bounds (L : Nat) : Nat × Nat :=
  let buckets := (List.range 5).foldl (fun acc K =>
    List.zipWith intersect acc (boundsAt L K)) (List.replicate (splitBases.length+1) (0,L))
  ((buckets.map Prod.fst).sum,min L (buckets.map Prod.snd).sum)

def lowCount : Nat := 141567049671042788639499741295853733592409863638577121434836911622491234560944547069682603646551391301304182314118915416660484379195856419955900739755688062343679702774888774989481528053516203447833742684514876297513524118918559039620047662755943133171042023254165834
def highCount : Nat := 141567072115227416516119918014936348495482075206691912486594053732890174336547929635175936711272121960852482704525556076448311271492718965750485619108915489620628776557423149366055883480705942303170557956061679683453973651112696189574955125994516633335874101858914717
theorem share_cross_products :
    49999996*(lowCount+highCount) ≤ 100000000*lowCount ∧
    100000000*highCount ≤ 50000004*(lowCount+highCount) := by decide

/-- This checks the complete coefficient arithmetic using Lean's evaluator.
The generic enclosure of the actual sieve by this model is specified below. -/
def arithmeticReplay : Bool :=
  bounds (cut-lower+1) == (lowCount,highCount) &&
  bounds (upper-cut) == (lowCount,highCount)

def survives (m : Nat) : Prop :=
  let D := (m : Int)^2-N
  RSA.ToothMidpoint.squareAtAllPowers D 2 ∧
    ∀ e ∈ entries, RSA.ToothMidpoint.squareAtAllPowers D (e.1 : Int)

/-- Pure specification of the finite interval count; never evaluated at full width. -/
noncomputable def semanticCount (start len : Nat) : Nat := by
  classical
  exact ((List.range len).filter fun j => decide (survives (start+j))).length

/-- Precisely the comparison between residue-class enumeration and the
all-exponent predicate. The manuscript proves this via simple-root classes,
CRT and progression discrepancy. -/
def modelEncloses : Prop := ∀ start len, (bounds len).1 ≤ semanticCount start len ∧
    semanticCount start len ≤ (bounds len).2

/-- Numerical share bound conditional on the actual two interval enclosures.
Cross multiplication avoids rounding any probability. -/
theorem survivor_share {A B : Nat} (ha : lowCount ≤ A ∧ A ≤ highCount)
    (hb : lowCount ≤ B ∧ B ≤ highCount) :
    49999996*(A+B) ≤ 100000000*A ∧ 100000000*A ≤ 50000004*(A+B) := by
  have h := share_cross_products
  omega

end RSA.ToothCounts
