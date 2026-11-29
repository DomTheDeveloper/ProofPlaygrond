import RSA.ToothGeometry
import RSA.ToothMidpoint
import RSA.ToothIdentities
import Std

/-! Formulas and quantifiers in the companion paper. Open questions take an
externally fixed bit-machine evaluator with an explicit fuel argument. -/
namespace RSA.ToothCatalogue
open RSA.ToothGeometry
open RSA.ToothMidpoint

def triangularIndex (i : Nat) : Prop := ∃ r, i = triangle r
def vertexRow (primeAt : Nat → Nat) (r : Nat) :=
  ((List.range (r-1)).map fun c => term primeAt r (c+1))
def sumRow (primeAt : Nat → Nat) (r : Nat) := (vertexRow primeAt r).sum
def rankInRows (primeAt : Nat → Nat) (rows : List Nat) (h : Nat) :=
  ((rows.flatMap (vertexRow primeAt)).filter (fun x => decide (x ≤ h))).length
def columnCount (pi : Nat → Nat) (N q rank : Nat) := pi (N/q)-rank
def orderedCount (pi primeAt : Nat → Nat) (smallRanks : List Nat) (N : Nat) :=
  (smallRanks.map fun j => columnCount pi N (primeAt (j-1)) j).sum

/-- Numeric heights through x admit exactly the partner ranks j+1 through pi(x/q). -/
def partnerRanks (j last : Nat) : List Nat :=
  ((List.range last).filter (fun i => decide (j≤i))).map (·+1)

theorem partner_count (j last : Nat) : (partnerRanks j last).length=last-j := by
  unfold partnerRanks
  simp only [List.length_map]
  induction last with
  | zero => simp
  | succ last ih =>
    by_cases h : j≤last <;>
      simp [List.range_succ,List.filter_append,h,ih] <;> omega

theorem sorted_rank_count (pi primeAt : Nat → Nat) (rows : List Nat) (x : Nat) :
    orderedCount pi primeAt rows x =
      (rows.flatMap (fun j => partnerRanks j (pi (x/primeAt (j-1))))).length := by
  induction rows with
  | nil => rfl
  | cons j js ih =>
    simp [orderedCount, columnCount, List.flatMap_cons, partner_count] at ih ⊢
    omega

theorem sum_products (P : Nat) (xs : List Nat) :
    (xs.map (fun x => P*x)).sum=P*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

theorem row_sum_formula (primeAt : Nat → Nat) (r : Nat) :
    sumRow primeAt r = primeAt (r-1)*((List.range (r-1)).map primeAt).sum := by
  rw [←sum_products]
  simp [sumRow, vertexRow, term, List.map_map, Function.comp_def]

/-- Find each exact preimage in a finite triangle. -/
def vertexIndices (primeAt : Nat → Nat) (rows : List Nat) (N : Nat) :=
  rows.flatMap fun r =>
    ((List.range (r-1)).filter (fun k => term primeAt r (k+1) == N)).map
        (fun k => index r (k+1))

def firstPrimes := [2,3,5,7,11,13,17,19,23,29,31]
def samplePrime (i : Nat) := firstPrimes[i]?.getD 0
theorem inverse_controls :
    vertexIndices samplePrime (List.range 12) 91 = [14] ∧
    vertexIndices samplePrime (List.range 12) 187 = [20] ∧
    vertexIndices samplePrime (List.range 12) 191 = [] := by decide

def whiteWedge (N a b : Nat) := (max (b+1) (N/b+1), (N-1)/a)
def rowHeightCount (P previous : Nat) := P*(previous-2)+1
def blackCount (rows : Nat) := triangle rows
def whiteCount (P : Nat → Nat) (rows : Nat) :=
  ((List.range rows).map fun j => rowHeightCount (P (j+1)) (P j)).sum - blackCount rows

/-- Numerator and denominator of the one-based crossing coordinate. -/
def crossing (slot L R : Nat) : Nat × Nat :=
  if L+R=0 then (slot,1) else (slot*(L+R)+L,L+R)
theorem slice_controls :
    crossing 20 0 0 = (20,1) ∧ crossing 25 54 22 = (1954,76) ∧
    crossing 32 26 66 = (2970,92) ∧ crossing 39 42 16 = (2304,58) ∧
    crossing 48 32 30 = (3008,62) := by decide

/-- Proof-carrying square-root endpoints avoid a dependency on a particular
sqrt implementation. ceilRoot denotes the least integer at least sqrt(n). -/
def floorRoot (n s : Nat) : Prop := s*s ≤ n ∧ n < (s+1)^2
def ceilRoot (n s : Nat) : Prop := n ≤ s*s ∧ (s=0 ∨ (s-1)^2 < n)
def prefixStart (T sqrtDepth : Nat) := max 2 (T-sqrtDepth)
def prefixRange (A B : Nat) := (List.range (B+1-A)).map (fun j => A+j)
def actualPrefix (N T sqrtN sqrtDepth : Nat) :=
  prefixOn N (prefixRange (prefixStart T sqrtDepth) sqrtN)

def decodeCut (oracle : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => lo
  | k+1 =>
    if oracle (lo+2^k-1) then decodeCut oracle lo k
    else decodeCut oracle (lo+2^k) k

theorem decodeCut_correct (hit : Nat) (oracle : Nat → Bool)
    (spec : ∀ t, oracle t = true ↔ hit ≤ t) (k lo : Nat)
    (hl : lo ≤ hit) (hr : hit < lo+2^k) : decodeCut oracle lo k = hit := by
  induction k generalizing lo with
  | zero => simp at hr; unfold decodeCut; omega
  | succ k ih =>
    simp only [decodeCut]
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at hr
    split
    next h => exact ih _ hl (by have := (spec _).mp h; omega)
    next h =>
      have hn : ¬ hit ≤ lo+2^k-1 := fun hh => h ((spec _).mpr hh)
      exact ih _ (by omega) (by omega)

/-- SQUFOF forward and reverse data, with the sign stored in the integer form. -/
def squareFormStep (s P Q U : Int) :=
  let b := (s+P)/Q
  (b, b*Q-P, U+2*b*P-b*b*Q)
def reverseSeed (D s P t : Int) :=
  let h := s-(s-P)%t
  (h,(D-h*h)/t)
def reverseDigits (x y b : Int) := (y,x+b*y)
def reverseTerminal (p P W : Int) := P=p ∧ (W=p ∨ W=2*p)
def secondReverse (N s h V : Int) : Prop :=
  let u := ((s+h)/V)*V-h
  1 < u ∧ u ≠ h ∧ (N-u*u=u*V ∨ N-u*u=2*u*V)
def extraDigit (s h t : Nat) := (s+h)/t
def roundingCondition (x y c t : Nat) := 2*c*t < (y+c*x)^2
def firstReverseBand (D h t : Nat) : Prop := h*h < D ∧ D < (h+t)^2
def firstFermat (s d : Nat) := d*d ≤ 2*s
def firstTwoUpdates (s d : Nat) := d*d ≤ s
def fermatProbes (p q s : Nat) := (p+q)/2-s
def fermatWithin (p d H : Nat) : Prop := d < H ∨ (d-H)^2 < 2*H*p
def signedError (p q L y c t : Int) (r : Nat) := p*L^2-q*y^2=(-1)^r*c*t
def reciprocalStep (oldNum oldDen newNum newDen b : Int) : Prop :=
  newDen*oldDen = newNum*(b*oldDen+oldNum)
def weights21 : List Nat := [1,3,5,7,11,15,21,33,35,45,55,77,105,165,231,315,385,495,693,1155,3465]
def sameLeftover (B left right : Nat) : Prop := B < left ∧ left ≤ B^2 ∧ left=right

theorem error_orientation (p q L y c t : Int) (h : 0 < c*t)
    (positive : p*L^2-q*y^2=c*t) : q*y^2 < p*L^2 := by omega
theorem two_step_example : secondReverse 19897 141 139 48 ∧
    roundingCondition 1 5 2 12 ∧ signedError 101 197 7 5 2 12 2 := by
  unfold secondReverse roundingCondition signedError
  decide
theorem stored_census_arithmetic :
    17810+7491+315001=340302 ∧ 539133+529671=1068804 ∧
    17848+4503+255654+62297=340302 := by decide

/-- A finite constrained-projection box checks a weighted sum level and its discriminant. -/
def weightedLevel (a b P Q : Int) := a*P+b*Q
def discriminant (N a b level : Int) := level^2-4*a*b*N
def probesAllowed (bitWidth C k : Nat) := C*(bitWidth+1)^k

/-- A fixed evaluator's fourth input is a budget of binary-machine steps.
This predicate asks for a single program and polynomial for every balanced input. -/
def FastPrefix (run : Nat → Nat → Nat → Nat → Option Bool)
    (balanced : Nat → Nat → Prop) : Prop :=
  ∃ prog C k : Nat, ∀ p q T : Nat, balanced p q → T ≤ p*q →
    run prog (p*q) T (probesAllowed ((p*q).log2+1) C k) = some (decide (p+q ≤ 2*T))

/-- The evaluator emits a finite list of positive weights and proposed starting
centers. A hit must occur within the same polynomial allowance and must
encode the given nontrivial factor pair. Input to the machine is only N. -/
def FastLevels (run : Nat → Nat → Nat → List (Nat × Nat × Nat))
    (balanced : Nat → Nat → Prop) : Prop :=
  ∃ prog C k : Nat, ∀ p q : Nat, balanced p q →
    let fuel := probesAllowed ((p*q).log2+1) C k
    let candidates := run prog (p*q) fuel
    candidates.length ≤ fuel ∧ ∃ a b start d : Nat,
      (a,b,start) ∈ candidates ∧ 0<a ∧ 0<b ∧ d≤fuel ∧ start+d=a*p+b*q

end RSA.ToothCatalogue
