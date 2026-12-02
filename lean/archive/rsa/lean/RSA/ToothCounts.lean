import RSA.ToothCertificate
import RSA.ToothPrefix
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
def bucketEnclosure (L : Nat) (Ks : List Nat) (F : Nat → List (Nat × Nat))
    (seed : List (Nat × Nat)) : Nat × Nat :=
  let buckets := Ks.foldl (fun acc K => List.zipWith intersect acc (F K)) seed
  ((buckets.map Prod.fst).sum,min L (buckets.map Prod.snd).sum)

def seedBuckets (L : Nat) : List (Nat × Nat) := List.replicate (splitBases.length+1) (0,L)
def bounds (L : Nat) : Nat × Nat := bucketEnclosure L (List.range 5) (boundsAt L) (seedBuckets L)

def enclosesCount (b : Nat × Nat) (v : Nat) : Prop := b.1≤v ∧ v≤b.2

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

/-- Indicator for the actual all-power predicate, including heights below sqrt(N). -/
noncomputable def indicator (m : Nat) : Nat := by
  classical
  exact if survives m then 1 else 0

noncomputable def semanticCount (start len : Nat) : Nat :=
  RSA.ToothPrefix.segmentSum indicator start len

theorem count_as_filter (start len : Nat) : semanticCount start len =
    ((List.range len).filter (fun j => @decide (survives (start+j)) (Classical.propDecidable _))).length := by
  classical
  induction len with
  | zero => rfl
  | succ len ih =>
    unfold semanticCount at ih ⊢
    by_cases h : survives (start+len) <;>
      simp [RSA.ToothPrefix.segmentSum, List.range_succ, List.filter_append, indicator, ih, h]

theorem split_length (start k j : Nat) :
    semanticCount start (k+j) = semanticCount start k + semanticCount (start+k) j := by
  unfold semanticCount
  induction j with
  | zero => simp [RSA.ToothPrefix.segmentSum]
  | succ j ih => simp [Nat.add_assoc, RSA.ToothPrefix.segmentSum, ih]

theorem count_positive (start len m : Nat) (h₀ : start≤m) (h₁ : m<start+len)
    (hm : survives m) : 1≤semanticCount start len := by
  classical
  induction len with
  | zero => omega
  | succ k ih =>
    have eq : semanticCount start (k+1) = semanticCount start k + indicator (start+k) := rfl
    rw [eq]
    by_cases last : m=start+k
    · have e : indicator (start+k)=1 := by subst m; simp [indicator,hm]
      omega
    · have h := ih (by omega)
      omega

theorem whole_blocks (start k : Nat) : k ≤ semanticCount start (period*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let a := start+period*k
    obtain ⟨m,ha,hb,hr⟩ := every_block a
    have h := count_positive a period m ha hb (surviving_class m hr)
    rw [Nat.mul_succ,split_length]
    dsimp [a] at h
    omega

/-- A lower bound for the semantic all-power count in every translated interval,
independent of the truncated density model. -/
theorem periodic_lower (start len : Nat) : len/period ≤ semanticCount start len := by
  have h := whole_blocks start (len/period)
  have h₀ := Nat.mod_add_div len period
  have e : period*(len/period)+len%period=len := by omega
  have h₁ := split_length start (period*(len/period)) (len%period)
  rw [e] at h₁
  omega

/-- Precisely the comparison between residue-class enumeration and the
all-exponent predicate. The manuscript proves this via simple-root classes,
CRT and progression discrepancy. -/
def modelEncloses : Prop := ∀ start len, enclosesCount (bounds len) (semanticCount start len)

/-- A disjoint census by the number of singular primes has one actual count per bucket. -/
def coversBuckets : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | (lo,hi)::bs, x::xs => lo≤x ∧ x≤hi ∧ coversBuckets bs xs
  | _, _ => False

theorem intersect_covers (as bs : List (Nat × Nat)) (xs : List Nat)
    (ha : coversBuckets as xs) (hb : coversBuckets bs xs) :
    coversBuckets (List.zipWith intersect as bs) xs := by
  induction as generalizing bs xs with
  | nil => cases xs <;> cases bs <;> simp_all [coversBuckets]
  | cons b rest ih =>
    cases xs with
    | nil => simp [coversBuckets] at ha
    | cons x xs =>
      cases bs with
      | nil => simp [coversBuckets] at hb
      | cons c cs =>
        obtain ⟨h₁,h₂,h₃⟩ := ha
        obtain ⟨h₄,h₅,h₆⟩ := hb
        exact ⟨Nat.max_le.mpr ⟨h₁,h₄⟩,Nat.le_min.mpr ⟨h₂,h₅⟩,ih cs xs h₃ h₆⟩

theorem fold_covers (approximants : Nat → List (Nat × Nat)) (Ks : List Nat)
    (seed : List (Nat × Nat)) (xs : List Nat) (initial : coversBuckets seed xs)
    (boundsK : ∀ K ∈ Ks, coversBuckets (approximants K) xs) :
    coversBuckets (Ks.foldl (fun acc K => List.zipWith intersect acc (approximants K)) seed) xs := by
  induction Ks generalizing seed with
  | nil => exact initial
  | cons K Ks ih =>
    have h₀ : coversBuckets (approximants K) xs := boundsK K (by simp)
    have h₁ := intersect_covers seed (approximants K) xs initial h₀
    exact ih (List.zipWith intersect seed (approximants K)) h₁
      (fun k hk => boundsK k (by simp [hk]))

theorem sum_covers (bs : List (Nat × Nat)) (xs : List Nat) (h : coversBuckets bs xs) :
    (bs.map Prod.fst).sum ≤ xs.sum ∧ xs.sum ≤ (bs.map Prod.snd).sum := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [coversBuckets]
  | cons b bs ih =>
    cases xs with
    | nil => simp [coversBuckets] at h
    | cons x xs =>
      obtain ⟨h₁,h₂,h₃⟩ := h
      have h := ih xs h₃
      simp only [List.map_cons,List.sum_cons]
      omega

theorem count_le_length (start len : Nat) : semanticCount start len ≤ len := by
  classical
  induction len with
  | zero => exact Nat.le_refl 0
  | succ len ih =>
    have e : semanticCount start (len+1)=semanticCount start len+indicator (start+len) := rfl
    have h : indicator (start+len)≤1 := by
      by_cases t : survives (start+len) <;> simp [indicator,t]
    omega

/-- Local proof obligation: the disjoint singular-prime buckets have the specified
truncated progression bounds for each of the five precisions independently. -/
def localDecomposition : Prop := ∀ start len, ∃ xs : List Nat,
    semanticCount start len = xs.sum ∧
    coversBuckets (seedBuckets len) xs ∧
    ∀ K ∈ List.range 5, coversBuckets (boundsAt len K) xs

/-- The full intersection and clipping argument on abstract finite bucket models. -/
theorem finish_buckets (len total : Nat) (Ks : List Nat) (F : Nat → List (Nat × Nat))
    (seed : List (Nat × Nat)) (xs : List Nat) (hs : total=xs.sum) (cap : total≤len)
    (init : coversBuckets seed xs) (allK : ∀ k ∈ Ks, coversBuckets (F k) xs) :
    enclosesCount (bucketEnclosure len Ks F seed) total := by
  let merged := Ks.foldl (fun acc k => List.zipWith intersect acc (F k)) seed
  have hall : coversBuckets merged xs := fold_covers F Ks seed xs init allK
  have e := sum_covers merged xs hall
  change (merged.map Prod.fst).sum≤total ∧ total≤min len (merged.map Prod.snd).sum
  exact ⟨Nat.le_trans e.1 (Nat.le_of_eq hs.symm),
    Nat.le_min.mpr ⟨cap,Nat.le_trans (Nat.le_of_eq hs) e.2⟩⟩

attribute [local irreducible] boundsAt seedBuckets bucketEnclosure semanticCount enclosesCount

/-- Specialization to the five computed levels keeps each coefficient model opaque. -/
theorem model_of_local_decomposition (certificate : localDecomposition) : modelEncloses := by
  intro start len
  obtain ⟨xs,hs,init,hK⟩ := certificate start len
  exact finish_buckets len (semanticCount start len) (List.range 5) (boundsAt len)
    (seedBuckets len) xs hs (count_le_length start len) init hK

/-- Numerical share bound conditional on the actual two interval enclosures.
Cross multiplication avoids rounding any probability. -/
theorem survivor_share {A B : Nat} (ha : lowCount ≤ A ∧ A ≤ highCount)
    (hb : lowCount ≤ B ∧ B ≤ highCount) :
    49999996*(A+B) ≤ 100000000*A ∧ 100000000*A ≤ 50000004*(A+B) := by
  have h := share_cross_products
  omega

end RSA.ToothCounts
