import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Lean.Elab.Tactic.Omega

/-! Statements from the one-bit Pascal study. A named proposition records a
mathematical obligation. Only declarations introduced with "theorem" supply a proof.
The query model exposes bits of the product; its finite decision trees may choose
positions adaptively and perform unrestricted computation between reads. -/
namespace PascalPrediction.Paper
open scoped BigOperators
open Filter

noncomputable section

def countWord (p q k : ℕ) := (p-(q-1)/2) % 2^k
def degree (k t : ℕ) := (k+t-1)/t-1
def questions (t : ℕ) := (2^t)^2
def bitDot (t a b : ℕ) : Bool :=
  decide (((Finset.range t).filter (fun i ↦ a.testBit i && b.testBit i)).card % 2 = 1)

def fieldMul (t modulus a b : ℕ) : ℕ :=
  let step := fun (state : ℕ × ℕ) (i : ℕ) ↦
    let next := state.2 <<< 1
    (if b.testBit i then state.1 ^^^ state.2 else state.1,
     if next.testBit t then next ^^^ modulus else next)
  ((List.range t).foldl step (0,a)).1

def symbol (k t modulus c x : ℕ) : ℕ :=
  ((List.range (degree k t+1)).reverse).foldl
    (fun z i ↦ fieldMul t modulus x z ^^^ ((c >>> (t*i)) % 2^t)) 0

def label (k t modulus : ℕ) (offset : ℕ → Bool) (c x y : ℕ) : Bool :=
  offset c ^^ bitDot t y (symbol k t modulus c x)

def hits (Q : ℕ) (f g : ℕ → ℕ → Bool) : ℕ :=
  ((Finset.range Q).sum (fun x ↦ ((Finset.range Q).filter (fun y ↦ f x y = g x y)).card))

def walsh (Q t : ℕ) (f : ℕ → ℕ → Bool) (x v : ℕ) : ℤ :=
  ∑ y ∈ Finset.range Q, if f x y = bitDot t y v then 1 else -1

def multiplicity (scale : ℕ) (W : ℤ) := scale*W.natAbs
def hasseConstraints (m : ℕ) := m*(m+1)/2
def monomialCount (D d : ℕ) := (Finset.range D).sum (fun j ↦ D-d*j)
def listBound (Q d : ℕ) (rho : ℝ) := ((Q:ℝ)-d)/(rho^2*Q-d)
def interpolationSlack (Q d scale : ℕ) (rho : ℝ) : Prop :=
  (d:ℝ)*(1+1/((scale:ℝ)*Real.sqrt Q)) < rho^2*Q

/-- The full list after the empirical agreement filter at threshold num/den. -/
def qualifying (k t modulus num den : ℕ) (offset : ℕ → Bool) (answer : ℕ → ℕ → Bool) :=
  (Finset.range (2^k)).filter (fun c ↦
    num*questions t ≤ den*hits (2^t) answer (label k t modulus offset c))

def binaryModulus (m : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (Nat.log2 m+1),
    Polynomial.monomial i (if m.testBit i then (1:ZMod 2) else 0)

def fieldModulus (t m : ℕ) : Prop := 0 < t ∧ Nat.log2 m=t ∧ Irreducible (binaryModulus m)

/-- Worst-case cardinality for every answer table. For correlation ρ, Parseval
gives total squared Walsh mass Q³ over Q rows. Give point (x,v) multiplicity
λ|Wₓ(v)|. The number of vanishing constraints is at most
(λ²Q³+λQ^(5/2))/2. Weight i+dj<D gives at least D²/(2d) monomials.
With D=ceil(λρQ²) and the strict slack these homogeneous constraints have a
nonzero solution. A qualifying polynomial receives at least D hits counted
with multiplicity, so its substitution vanishes. For extraction, take roots
of the constant-in-X specialization, substitute Y=u+XZ, remove common powers
of X, and iterate. At a root of multiplicity s the next specialization has
degree at most s, bounding the total number of live branches by the starting
Y degree. Check every output's signed grid correlation. Align codewords to
the answer vector; squared length of their sum is bounded by
L+L(L-1)d/Q, and Cauchy–Schwarz bounds it below by L²ρ².
The interpolation, extraction-complexity and Gram steps are manuscript arguments. -/
def SoftListBound : Prop :=
  ∀ (k t modulus num den : ℕ), 0 < k → fieldModulus t modulus → 0 < den →
    den < 2*num → num ≤ den →
    ∀ (offset : ℕ → Bool) (answer : ℕ → ℕ → Bool),
      let rho : ℝ := 2*(num:ℝ)/(den:ℝ)-1
      let Q : ℕ := 2^t
      let d : ℕ := degree k t
      (d:ℝ) < rho^2*(Q:ℝ) →
        ((qualifying k t modulus num den offset answer).card:ℝ) ≤ listBound Q d rho

/-- A deterministic one-tape binary machine with a blank, writing and moving at
each nonterminal step. States and transition tables are finite and independent of input. -/
inductive Cell | blank | zero | one deriving DecidableEq
inductive Step (s : Type) | halt (answer : Bool) | move (next : s) (write : Cell) (right : Bool)
structure Machine where
  states : ℕ
  init : Fin states
  delta : Fin states → Cell → Step (Fin states)

def run (M : Machine) : ℕ → Fin M.states → List Cell → List Cell → Option Bool
  | 0, _, _, _ => none
  | fuel+1, state, left, right =>
    match M.delta state (right.headD Cell.blank) with
    | .halt answer => some answer
    | .move next write true => run M fuel next (write::left) right.tail
    | .move next write false =>
      run M fuel next left.tail ((left.headD Cell.blank)::write::right.tail)

def digits (w v : ℕ) : List Cell :=
  (List.range w).map (fun i ↦ if v.testBit i then Cell.one else Cell.zero)

def input (b t n x y : ℕ) : List Cell :=
  digits b n ++ [Cell.blank] ++ digits t x ++ [Cell.blank] ++ digits t y

/-- At the fixed one-percent advantage, choose t via degree and strict slack,
and use the least monic degree-t irreducible in the stated binary representation. -/
def params (b t m : ℕ) : Prop :=
  let k := (b+3)/4-1
  fieldModulus t m ∧ (∀ r, fieldModulus t r → m ≤ r) ∧
    5000*(k+1) ≤ 2^t ∧ 2^t < 10000*(k+1)

/-- Open uniform product-only predictor. The same machine and polynomial clock
must work on every input. Each query must halt, and agreement is required separately
for each eligible product. The public offset used here is zero. -/
def ProductOnlyPredictor : Prop :=
  ∃ (M : Machine) (K e : ℕ), ∀ (q p : ℕ), q.Prime → p.Prime → 2 < q → q < p → p < 2*q →
    let n := p*q
    let b := Nat.log2 n+1
    let k := (b+3)/4-1
    ∀ t m, params b t m →
      let f := fun x y ↦ run M (K*(1+b+2*t)^e) M.init [] (input b t n x y)
      (∀ x < 2^t, ∀ y < 2^t, (f x y).isSome) ∧
        51*questions t ≤ 100*hits (2^t) (fun x y ↦ (f x y).getD false)
          (label k t m (fun _ ↦ false) (countWord p q k))

def eligible (w : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2^w)).product (Finset.range (2^w))).filter (fun z ↦
    2^(w-1) ≤ z.1 ∧ z.1 < z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ 2^(2*w-1) ≤ z.1*z.2)

def productPrefix (w t n : ℕ) := n / 2^(2*w-t)
def binCount (w t m a r : ℕ) := ((eligible w).filter
  (fun z ↦ productPrefix w t (z.1*z.2)=a ∧ z.1%m=r)).card
def prefixOpt (w t : ℕ) : ℝ :=
  ((∑ a ∈ Finset.range (2^t), max (binCount w t 4 a 1) (binCount w t 4 a 3) : ℕ):ℝ) /
    (eligible w).card

theorem optimal_bin (ones threes : ℕ) (answer : Bool) :
    (if answer then ones else threes) ≤ max ones threes := by cases answer <;> simp

def prefixLength (α : ℝ) (w : ℕ) := ⌊α*(2*w)⌋₊
/-- Let X=2^w. A prefix bin is [A,A+Δ), where H=Δ/X has size X^(1-2α).
For (A+Δ)/X < q < sqrt A, the p interval has length Δ/q between H and 2H.
The floors of A/q are distinct there. Discretize interval lengths in steps
H/(log X)² and apply the almost-all short-interval prime estimate at each
length. Distinct starts bound the number of exceptional q; endpoint losses
cost O((H+1)²). Summation over primes q in either reduced class mod 4 gives
the same primeCountMain, uniformly for A/X² bounded away from one. Products
in the omitted top strip have limiting mass O(η²); let η tend to zero.
The inequality 1-2α > 2/15 gives α < 13/30. This proof uses the external
analytic prime-distribution estimates cited in the register. -/
def LeadingBitLimit : Prop := ∀ α : ℝ, 0 < α → α < 13/30 →
  Tendsto (fun w ↦ prefixOpt w (prefixLength α w)) atTop (nhds (1/2:ℝ))

def jointTV (w t m : ℕ) : ℝ :=
  let S : ℝ := (eligible w).card
  let A := Finset.range (2^t)
  let R := Finset.range m
  (∑ a ∈ A, ∑ r ∈ R, |(binCount w t m a r : ℝ)/S -
    ((∑ j ∈ R, (binCount w t m a j:ℝ))/S) *
    ((∑ z ∈ A, (binCount w t m z r:ℝ))/S)|)/2

/-- Repeating the bulk count for each reduced residue gives the main term
with φ(m) in the denominator. For fixed B, Siegel–Walfisz is uniform over
m ≤ (log X)^B; the exceptional-start errors absorb powers of log X. Sum the
per-class errors before sending the mass of the omitted top strip to zero. -/
def ResidueIndependence : Prop := ∀ α : ℝ, 0 < α → α < 13/30 → ∀ B : ℕ,
  ∀ moduli : ℕ → ℕ, (∀ᶠ w in atTop, 1 ≤ moduli w ∧
      (moduli w:ℝ) ≤ (Real.log (2^(w:ℕ):ℝ))^B) →
      Tendsto (fun w ↦ jointTV w (prefixLength α w) (moduli w)) atTop (nhds 0)

def primeCountMain (Δ z X : ℝ) (phi : ℕ) :=
  Δ / ((phi:ℝ)*(Real.log X)^2) * Real.log (Real.sqrt z / z)

def seedBit {F : Type*} [Field F] (coordinate : F → ℕ) (m c : ℕ) (a : F) (v : ℕ) :=
  bitDot m v (coordinate (a^c))
def dressedBit (k c u : ℕ) (h : ℕ → Bool) := h c ^^ bitDot k u c
def exactSeedFail (n k m : ℕ) : ℝ := (3:ℝ)^n * (2^(k+1:ℕ)/2^m + 2^k/2^m)
def evenPairings (j : ℕ) := (Finset.range j).prod (fun i ↦ 2*i+1)
def momentFail : ℝ := 2^640*((evenPairings 320:ℝ)/2^(19*320) + 1/2^3599)
def binaryEntropy (s : ℝ) := -(s*Real.logb 2 s+(1-s)*Real.logb 2 (1-s))
def residualEntropy (g : ℕ) (err δ : ℝ) :=
  let gamma := 4*err+δ
  binaryEntropy gamma + 19 + gamma*(g-19)
def blockReadBound : ℝ := 2046-5*Real.logb 2 1850000-5/4-95-
  (4/100+1/2^52)*(2046-95)
def polynomialDimension (g j : ℕ) := (Finset.range (j+1)).sum (fun i ↦ g.choose i)
def stopBound (g j : ℕ) : ℝ := 1/2^52+1850000*(polynomialDimension g j:ℝ)/2^g

inductive Tree | leaf (value : Bool) | ask (i : ℕ) (zero one : Tree)
def Tree.answer : Tree → ℕ → Bool
  | .leaf v, _ => v
  | .ask i z o, n => if n.testBit i then o.answer n else z.answer n
def Tree.probes : Tree → ℕ → Finset ℕ
  | .leaf _, _ => ∅
  | .ask i z o, n => insert i (if n.testBit i then o.probes n else z.probes n)

def meanReads (w : ℕ) (tree : Tree) : ℝ :=
  (∑ z ∈ eligible w, ((tree.probes (z.1*z.2)).card:ℝ))/(eligible w).card
def meanError (w : ℕ) (h : ℕ → Bool) (tree : Tree) : ℝ :=
  (((eligible w).filter (fun z ↦ tree.answer (z.1*z.2) ≠ h (countWord z.2 z.1 497))).card:ℝ) /
    (eligible w).card

/-- A finite distribution over deterministic trees models independent private coins.
The error constraint applies to the mixture, allowing different errors at different seeds.
For exact trees, choose m distinct words on each sufficiently large
subcube before sampling a seed. The indicator of its affine label subspace is
a sum of dual characters. Every nontrivial character has mean at most 2^(k-m).
A union bound over 3^n subcubes bounds the probability of any large monochromatic
leaf; every surviving exact leaf gives a list of at most 4,095 words.
For approximate trees the 640th moment of the sum of good labels on a leaf
has an even-tuple contribution ≤ 639!! M^320. The remaining tuples contribute
at most M^640·2^(-3599). Markov bounds the chance of |sum|≥M/2 for M≥2^19.
Outside that failure event, the probability of discarding a good large leaf
is ≤4η. Condition on outside bits and coins: prefix-free distinct-query
transcripts bound the remaining conditional entropy. Sum the five block
inequalities to get blockReadBound. These are the manuscript probabilistic
and entropy arguments; the historical finite inequalities have Lean proofs. -/
def GoodAccessSeed (h : ℕ → Bool) : Prop :=
  (∀ u < 2^497, ∀ tree, meanError 1024 (fun c ↦ dressedBit 497 c u h) tree = 0 →
    (18819:ℝ)/10 < meanReads 1024 tree) ∧
  (∀ u < 2^497, ∀ (n : ℕ) (trees : Fin n → Tree) (prob : Fin n → ℝ),
    (∀ i, 0 ≤ prob i) → ∑ i, prob i = 1 →
    ∑ i, prob i*meanError 1024 (fun c ↦ dressedBit 497 c u h) (trees i) ≤ 1/100 →
    (17676:ℝ)/10 < ∑ i, prob i*meanReads 1024 (trees i))

open Classical

def SeededAccessBound {F : Type*} [Field F] [Fintype F] (coordinate : F → ℕ) : Prop :=
  by
  classical
  let A := (Finset.univ : Finset F).product (Finset.range (2^4096))
  let bad := A.filter (fun z ↦ ¬ GoodAccessSeed (fun c ↦ seedBit coordinate 4096 c z.1 z.2))
  exact (Fintype.card F = 2^4096) →
    (∀ a, coordinate a < 2^4096) → Function.Injective coordinate →
    (∀ a b, coordinate (a+b) = coordinate a ^^^ coordinate b) →
    bad.card * 2^132 < A.card

/-- The oracle-free search goal is expressed bitwise so the very same bounded
Boolean Turing model can be used for both a predictor and a factor algorithm. -/
def PolyFactor (balanced : Bool) : Prop :=
  ∃ (M : Machine) (K e : ℕ), ∀ q p : ℕ, q.Prime → p.Prime → q ≤ p →
    (balanced = true → 2 < q ∧ q < p ∧ p < 2*q) →
    let n := p*q
    let b := Nat.log2 n+1
    ∀ i < b, run M (K*(1+b)^e) M.init []
      (digits b n ++ [Cell.blank] ++ digits b i) = some (q.testBit i)

def ConditionalReduction : Prop := ProductOnlyPredictor → PolyFactor true

def NaturalBitEquivalences : Prop :=
  ∀ (q p : ℕ), q.Prime → p.Prime → 2 < q → q < p → p < 2*q → p*q%4=1 →
    let bit := countWord p q 1 = 1
    (bit ↔ q%4=1) ∧ (bit ↔ ∃ u : ℤ, ((p*q:ℕ):ℤ) ∣ u^2+1) ∧
    (bit ↔ ∃ a b : ℕ, a^2+b^2=p*q)

theorem modulo_eight_ambiguous :
    13*17%8=5 ∧ 7*11%8=5 ∧ countWord 17 13 1=1 ∧ countWord 11 7 1=0 ∧
    (13:ℕ).Prime ∧ (17:ℕ).Prime ∧ (7:ℕ).Prime ∧ (11:ℕ).Prime ∧
    17 < 2*13 ∧ 11 < 2*7 := by decide +kernel

def listReadsBound (L : ℕ) : ℝ := 19419/10-5*Real.logb 2 L
/-- At fixed outside bits truncate each exact tree after j in-block probes,
giving a degree-j real polynomial on the block cube. Distinct good words have
orthogonal sign characters under uniform u. The mean squared projection onto
the evaluation subspace is at most its dimension Σ_{i≤j} binom(g,i). This gives
stopBound after summing outside settings. Sum the complementary probabilities
to obtain the mean cost. -/
def projectionMeanBound : Prop :=
  ∀ (trees : ℕ → Tree), (∀ u < 2^497, meanError 1024 (fun c ↦ bitDot 497 u c) (trees u)=0) →
    (76797:ℝ)/100 <
      (∑ u ∈ Finset.range (2^497), meanReads 1024 (trees u))/(2^497)

def selectedCensus : List (ℕ × ℕ × ℕ × ℕ) :=
  [(18,7,543,325), (24,10,19546,10761), (28,12,228713,121413),
   (32,13,2753877,1409197), (36,15,34893133,17678492),
   (40,17,452073928,227870656), (42,18,1640336073,824654735)]

def CensusClaim : Prop :=
  ∀ s ∈ selectedCensus, let w := s.1/2
                         let t := s.2.1
                         (eligible w).card=s.2.2.1 ∧
                           (∑ a ∈ Finset.range (2^t),
                            max (binCount w t 4 a 1) (binCount w t 4 a 3))=s.2.2.2

def idealTreeCost (U : Finset ℕ) (answer : ℕ → Bool) :=
  sInf {reads : ℕ | ∃ tree : Tree, (∀ n ∈ U, tree.answer n=answer n) ∧
    reads=∑ n ∈ U, (tree.probes n).card}

def treeProducts (w : ℕ) := (eligible w).image (fun z ↦ z.1*z.2)
def wordForProduct (w n k : ℕ) :=
  (((eligible w).filter (fun z ↦ z.1*z.2=n)).image
    (fun z ↦ countWord z.2 z.1 k)).sum id
def treeCost16 (mask : ℕ) :=
  idealTreeCost (treeProducts 8) (fun n ↦ mask.testBit (wordForProduct 8 n 4))

/-- For a nonconstant label on a finite population U, splitting once on a bit
costs |U| and leaves two smaller optimization problems. Minimize over splitting
positions. A monochromatic set has zero remaining cost. The empirical optimum
for the entire four-bit output is 987 reads over the 148 products. -/
def TreeCensusClaim : Prop :=
  (treeProducts 8).card=148 ∧ treeCost16 0xAAAA=805 ∧ treeCost16 0x117D=815 ∧
    treeCost16 (65535-0x117D)=815 ∧ (∀ mask < 65536, treeCost16 mask ≤ 815)

theorem sample_arithmetic :
    8221+8163=16384 ∧ 8142+8242=16384 ∧ 191*16=3056 ∧ 167*10=1670 ∧
    167*16=2672 ∧ (55280+9424+768+64=65536) ∧ 16*65536=1048576 := by decide

/-- For a finite outside setting, this integer version of the entropy inputs is
the fraction of completions having distinct count words. -/
def uniqueInBlock (w k mask : ℕ) (pair : ℕ × ℕ) : Prop :=
  ∀ z ∈ eligible w, (z.1*z.2 &&& mask)=(pair.1*pair.2 &&& mask) →
    countWord z.2 z.1 k=countWord pair.2 pair.1 k → z=pair

/-- A decoder for a finite table can be tested against the exact oracle on every input. -/
def ExhaustiveFour (offset : ℕ → Bool) (decoded : ℕ → Finset ℕ) : Prop :=
  ∀ table < 65536, decoded table =
    qualifying 4 2 7 13 16 offset (fun x y ↦ table.testBit (4*x+y))

def gridBin (offset : ℕ → Bool) (size : ℕ) :=
  ((Finset.range 65536).filter (fun a ↦
    (qualifying 4 2 7 13 16 offset (fun x y ↦ a.testBit (4*x+y))).card=size)).card

/-- Finite-field sparsity and small bias. In a compatible binary coordinate
basis the mean over masks is zero at every nonzero field value. -/
def SeedRootBound {F : Type*} [Field F] [Fintype F] (k : ℕ) : Prop := by
  classical
  exact ∀ T : Finset ℕ, T.Nonempty → (∀ c ∈ T, c < 2^k) →
    ((Finset.univ : Finset F).filter (fun a ↦ ∑ c ∈ T, a^c = 0)).card < 2^k

def blockLengths : List ℕ := [410,409,409,409,409]
def largeLeafMassBound (err delta : ℝ) := 4*err+delta
def blockBadSeedBound : ℝ := exactSeedFail 2046 497 4096 +
  5*(2:ℝ)^(2046-410)*3^410*2^497*momentFail

def exactGrid497 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(51,131072,29,17179869184,5593), (55,8192,38,67108864,185),
   (60,2048,45,4194304,54), (75,256,62,65536,97), (90,128,70,16384,4)]

/-- The Hasse interpolation vanishing and extraction arguments use a bivariate
polynomial represented by coefficients in F[X]. The evaluation map substitutes P for Y. -/
def substY {F : Type*} [Field F] (G : Polynomial (Polynomial F)) (P : Polynomial F) :=
  G.eval P
def weightedLT {F : Type*} [Field F] (G : Polynomial (Polynomial F)) (d D : ℕ) : Prop :=
  ∀ j ∈ G.support, ∀ i ∈ (G.coeff j).support, i+d*j < D
def weightSubstitution : Prop :=
  ∀ (F : Type) [Field F] (G : Polynomial (Polynomial F)) (P : Polynomial F) (d D : ℕ),
    P.natDegree ≤ d → weightedLT G d D → substY G P ≠ 0 → (substY G P).natDegree < D
def multiplicityVanishing : Prop :=
  ∀ (F : Type) [Field F] (Z : Finset F) (P : Polynomial F) (w : F → ℕ) (D : ℕ),
    (∀ x ∈ Z, (Polynomial.X-Polynomial.C x)^(w x) ∣ P) →
    D ≤ ∑ x ∈ Z, w x → P.natDegree < D → P=0

def interpolationUnknowns (d : ℕ) := (d+1)+(2*d+1)
theorem two_word_budget (d : ℕ) : interpolationUnknowns d=3*d+2 := by
  unfold interpolationUnknowns; omega

def exceptionalRowWeight (J d e : ℕ) := J*d+e
def shortlistPrecision (b : ℕ) := (b+3)/4-1

def TinyGridDistributions : Prop :=
  (List.range 4).map (gridBin (fun _ ↦ false)) = [56048,8080,1152,256] ∧
  (List.range 4).map (gridBin (fun c ↦ c.testBit 0)) = [55280,9424,768,64]

end
end PascalPrediction.Paper
