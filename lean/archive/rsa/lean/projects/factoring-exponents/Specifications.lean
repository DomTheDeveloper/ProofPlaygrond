import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Statements for the remaining paper-level arguments. These predicates are
never assumed by the checked factoring and recovery theorems. -/
namespace SemiprimeSpecifications
open Finset

/-- Parallel undirected edges appear as separate indices. An edge has two
distinct endpoints, and no vertex occurs in more than P copies. For z≥1
the finite exponential-moment bound is stated on the exact sample space. -/
def readKMoment : Prop := ∀ (g K P m : ℕ), 2≤K → 0<P →
  ∀ (e : Fin m → Fin g × Fin g), (∀ j, (e j).1 ≠ (e j).2) →
  (∀ i : Fin g, (univ.filter fun j => (e j).1=i ∨ (e j).2=i).card≤P) →
  ∀ (a b : Fin K), a≠b → ∀ z : ℝ, 1≤z →
    let load := fun f : Fin g → Fin K => (univ.filter fun j =>
      (f (e j).1=a ∧ f (e j).2=b) ∨ (f (e j).1=b ∧ f (e j).2=a)).card
    ((∑ f : Fin g → Fin K, z^(load f))/(K:ℝ)^g)^P ≤
      (1+2/(K:ℝ)^2*(z^P-1))^m

/-- Counts for the two orientations when a weight layer is partitioned into batches. -/
def batchSize (t m : ℕ) := (2^t+m-1)/m
def batchesPerLayer (t m i : ℕ) := (t.choose i+batchSize t m-1)/batchSize t m

/-- The estimates refer to positive bit costs and include fixed powers of
bit length. T is a cost for an entire split on binary input. -/
def hybridBitBound (T : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ p q : ℕ,
  Nat.Prime p → Nat.Prime q → p≤q →
  T (p*q) ≤ C*(1+(p*q).log2)^d*(1+p.sqrt) ∧
  ∀ u v : ℕ, 0<u → 0<v → u.Coprime v → u*v≤6 → (u*v).Coprime (p*q) →
    T (p*q) ≤ C*(1+(p*q).log2)^d*
      (1+((u*p-v*q)+(v*q-u*p))^2/(u*v*p*q).sqrt)

/-- Certificate for an individual guess in a shared baby-step table. -/
def hintListWork (J U s t : ℕ) := J+J*U/2^(s+t)
def localOrderTarget (s K : ℕ) := 2^(2*s)*(K+1)

def positiveDivisor (p N : ℕ) : Prop := 1<p ∧ p<N ∧ p∣N

/-- The exact trial interval in the ordinary Fermat search for odd p and q. -/
def fermatCount (p q : ℕ) := (p+q)/2-(p*q).sqrt

/-- Cost of a single multiplication graph contraction, with a prefix-fixing
recovery method versus one packed first moment. -/
def prefixCost (forward : ℕ → ℕ) (w : ℕ) := ∑ i ∈ range w, forward i
def packedCost (forward decode : ℕ) := forward+decode

end SemiprimeSpecifications
