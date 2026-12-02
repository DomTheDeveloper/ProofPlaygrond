import PrimeGraph.Equivalence
import PrimeGraph.ExactCount
import PrimeGraph.Projection
import Mathlib.Data.Nat.Pairing

/-!
# Open complexity questions and precise implementation targets
By Dom the Developer.

Every question is a definition of type Prop. No question is assumed as a fact.
Time bounds constrain actual executions of one fixed finite-control machine,
quantified before all inputs. Input length is canonical binary length.

The exact-counter and cumulative-counter reductions in ExactCount are checked
as functional correctness and oracle-query bounds. Compiling those reductions
into the bit machine with a polynomial trace overhead is a separate refinement
obligation; this file does not silently claim that refinement.
-/
namespace PrimeGraph.Frontier
open PrimeGraph.MachineModel

/-- A concrete halting execution must satisfy both the task and its time bound. -/
def SolvesWithin (M : Machine) (inputOK : Nat → Prop)
    (outputOK : Nat → Nat → Nat → Prop) (bound : Nat → Nat) : Prop :=
  ∀ input : List Bool, Canonical input → inputOK (decode input) →
    ∃ (steps : Nat) (finish : Config M),
      Runs M steps (initial M input) finish ∧ Halted M finish ∧
      outputOK (decode input) (decode finish.left) (decode finish.right) ∧
      steps ≤ bound input.length

/-- The same program and constants apply uniformly to every admitted input. -/
def HasPolynomialSolution (inputOK : Nat → Prop)
    (outputOK : Nat → Nat → Nat → Prop) : Prop :=
  ∃ (M : Machine) (C k : Nat), 0 < C ∧
    SolvesWithin M inputOK outputOK (fun n => C * (n + 1) ^ k)

def encodeExactQuery (N t : Nat) : Nat := Nat.pair N t

def decodeExactQuery (code : Nat) : Nat × Nat := Nat.unpair code

theorem decode_encode_exact_query (N t : Nat) :
    decodeExactQuery (encodeExactQuery N t) = (N, t) :=
  Nat.unpair_pair N t

def encodeCumulativeQuery (N t Z : Nat) : Nat := Nat.pair N (Nat.pair t Z)

def decodeCumulativeQuery (code : Nat) : Nat × Nat × Nat :=
  let first := Nat.unpair code
  let rest := Nat.unpair first.2
  (first.1, rest.1, rest.2)

theorem decode_encode_cumulative_query (N t Z : Nat) :
    decodeCumulativeQuery (encodeCumulativeQuery N t Z) = (N, t, Z) := by
  simp [encodeCumulativeQuery, decodeCumulativeQuery]

/-- The target is a product of two distinct primes; the threshold is unrestricted. -/
def ExactInputOK (code : Nat) : Prop := Semiprime (decodeExactQuery code).1

def ExactOutputOK (code left _right : Nat) : Prop :=
  left = ExactCount.exactCount (decodeExactQuery code).1 (decodeExactQuery code).2

/-- Open existence question for an exact product-prefix counter. -/
def PolynomialExactCounting : Prop := HasPolynomialSolution ExactInputOK ExactOutputOK

def CumulativeInputOK (code : Nat) : Prop := Semiprime (decodeCumulativeQuery code).1

def CumulativeOutputOK (code left _right : Nat) : Prop :=
  let q := decodeCumulativeQuery code
  left = ExactCount.cumulativeCount q.1 q.2.1 q.2.2

/-- Open existence question for a uniform count below a product threshold. -/
def PolynomialCumulativeCounting : Prop :=
  HasPolynomialSolution CumulativeInputOK CumulativeOutputOK

/-- The oracle reductions are proved; their full machine refinement remains pending. -/
def ExactCountingFactoringBridgeTarget : Prop :=
  PolynomialExactCounting ↔ PrimeGraph.Equivalence.PolynomialFactoring

/-- The two-counter-call reduction still needs its machine-level implementation. -/
def CumulativeCountingFactoringBridgeTarget : Prop :=
  PolynomialCumulativeCounting → PrimeGraph.Equivalence.PolynomialFactoring

/-- Open converse: a factorer is not here proved sufficient for the cumulative count. -/
def FactoringToCumulativeCountingQuestion : Prop :=
  PrimeGraph.Equivalence.PolynomialFactoring → PolynomialCumulativeCounting

structure ProjectionState where
  m : Nat
  R : Nat
  H : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

/-- Encodes the modulus itself, so its bit length is charged. -/
def encodeProjectionState (s : ProjectionState) : Nat :=
  Nat.pair s.m (Nat.pair s.R (Nat.pair s.H (Nat.pair s.a s.b)))

def decodeProjectionState (code : Nat) : ProjectionState :=
  let first := Nat.unpair code
  let second := Nat.unpair first.2
  let third := Nat.unpair second.2
  let fourth := Nat.unpair third.2
  { m := first.1, R := second.1, H := third.1, a := fourth.1, b := fourth.2 }

theorem decode_encode_projection_state (s : ProjectionState) :
    decodeProjectionState (encodeProjectionState s) = s := by
  cases s
  simp [encodeProjectionState, decodeProjectionState]

def ProjectionState.Valid (s : ProjectionState) : Prop :=
  (∃ r : Nat, s.m = 2 ^ (r + 1)) ∧ s.R % 2 = 1 ∧ s.R < s.m ∧ s.H < s.m

/-- Standard signed-integer representation: nonnegative/even, negative/odd. -/
def encodeSigned : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def decodeSigned (n : Nat) : Int :=
  if n % 2 = 0 then ((n / 2 : Nat) : Int) else -((n / 2 : Nat) : Int) - 1

theorem decode_encode_signed (z : Int) : decodeSigned (encodeSigned z) = z := by
  cases z with
  | ofNat n =>
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simp only [encodeSigned, decodeSigned, hm, ↓reduceIte, hd]
      rfl
  | negSucc n =>
      have hm : (2 * n + 1) % 2 ≠ 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simp only [encodeSigned, decodeSigned, ite_eq_right hm, hd]
      omega

def LocalOptimizerInputOK (code : Nat) : Prop := (decodeProjectionState code).Valid

/-- The output must attain the minimum over every nonzero integer direction. -/
def LocalOptimizerOutputOK (code left right : Nat) : Prop :=
  let s := decodeProjectionState code
  let alpha := decodeSigned left
  let beta := decodeSigned right
  (alpha ≠ 0 ∨ beta ≠ 0) ∧
    ∀ a b : Int, (a ≠ 0 ∨ b ≠ 0) →
      Projection.directionCount s.m s.R s.H s.a s.b alpha beta ≤
      Projection.directionCount s.m s.R s.H s.a s.b a b

/--
Pending machine-level formalization target for the written fixed-dimension ILP
argument. The paper argument invokes Lenstra; no Lenstra runtime assumption is
introduced into the kernel by this definition. This is distinguished from a
new conjecture that the mathematical local problem is polynomial-time solvable.
-/
def LocalOptimizerPolynomialTarget : Prop :=
  HasPolynomialSolution LocalOptimizerInputOK LocalOptimizerOutputOK

/-- Open global bridge; the local optimizer alone has not supplied a selector. -/
def OptimizerSufficesForFactoringQuestion : Prop :=
  LocalOptimizerPolynomialTarget → PrimeGraph.Equivalence.PolynomialFactoring

/-- Open separation question; it includes the currently unproved negative claim. -/
def StrictLocalSeparation : Prop :=
  LocalOptimizerPolynomialTarget ∧ ¬PrimeGraph.Equivalence.PolynomialFactoring

/-- Both answers to the graph question are retained as explicit propositions. -/
def NoPolynomialGraphRecovery : Prop := ¬PrimeGraph.Equivalence.PolynomialGraphRecovery

def NoPolynomialFactoring : Prop := ¬PrimeGraph.Equivalence.PolynomialFactoring

theorem negative_graph_question_iff_factoring :
    NoPolynomialGraphRecovery ↔ NoPolynomialFactoring :=
  PrimeGraph.Equivalence.no_polynomial_graph_iff_no_polynomial_factoring

theorem linear_factoring_implies_polynomial
    (h : PrimeGraph.Equivalence.LinearFactoring) :
    PrimeGraph.Equivalence.PolynomialFactoring := by
  obtain ⟨M, C, hC, hM⟩ := h
  exact ⟨M, C, 1, hC, by simpa using hM⟩

theorem linear_graph_implies_polynomial
    (h : PrimeGraph.Equivalence.LinearGraphRecovery) :
    PrimeGraph.Equivalence.PolynomialGraphRecovery := by
  apply PrimeGraph.Equivalence.polynomial_graph_iff_factoring.mpr
  exact linear_factoring_implies_polynomial
    (PrimeGraph.Equivalence.linear_graph_iff_factoring.mp h)

theorem separation_excludes_polynomial_graph (h : StrictLocalSeparation) :
    NoPolynomialGraphRecovery :=
  PrimeGraph.Equivalence.no_polynomial_graph_iff_no_polynomial_factoring.mpr h.2

/-- Every positive query code really has a canonical machine input. -/
theorem canonical_representation_exists (n : Nat) (hn : 0 < n) :
    ∃ bits : List Bool, Canonical bits ∧ decode bits = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h1 : n = 1
      · subst n
        exact ⟨[true], Canonical.one, rfl⟩
      have hq : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      obtain ⟨bits, hc, hd⟩ := ih (n / 2) hlt hq
      let bit := decide (n % 2 = 1)
      refine ⟨bit :: bits, Canonical.cons bit hc, ?_⟩
      change (if bit then 1 else 0) + 2 * decode bits = n
      rw [hd]
      by_cases hm : n % 2 = 1
      · simp [bit, hm]
        omega
      · simp [bit, hm]
        omega

theorem exact_query_has_canonical_input (N t : Nat) (hN : 0 < N) :
    ∃ bits : List Bool, Canonical bits ∧ decode bits = encodeExactQuery N t := by
  apply canonical_representation_exists
  exact Nat.lt_of_lt_of_le hN (Nat.left_le_pair N t)

theorem cumulative_query_has_canonical_input (N t Z : Nat) (hN : 0 < N) :
    ∃ bits : List Bool, Canonical bits ∧ decode bits = encodeCumulativeQuery N t Z := by
  apply canonical_representation_exists
  exact Nat.lt_of_lt_of_le hN (Nat.left_le_pair N (Nat.pair t Z))

theorem valid_projection_has_canonical_input (s : ProjectionState) (hs : s.Valid) :
    ∃ bits : List Bool, Canonical bits ∧ decode bits = encodeProjectionState s := by
  apply canonical_representation_exists
  have hm : 0 < s.m := by
    obtain ⟨r, hr⟩ := hs.1
    rw [hr]
    exact Nat.pow_pos (by decide)
  exact Nat.lt_of_lt_of_le hm (Nat.left_le_pair s.m _)

end PrimeGraph.Frontier
