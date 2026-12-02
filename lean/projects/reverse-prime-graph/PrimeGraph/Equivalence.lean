import PrimeGraph.MachineModel

/-!
# Endpoint graph recovery is the same computational task as factoring
By Dom the Developer.

The encoding here is the two endpoint bit strings. All prefix residues are
determined by those strings. This theorem does not charge construction of an
explicit exponentially wide graph; it does not assert any algorithm is fast.
-/
namespace PrimeGraph.Equivalence
open MachineModel

def PrefixCompatible (N p q : Nat) : Prop :=
  ∀ r : Nat, ((p % 2 ^ r) * (q % 2 ^ r)) % 2 ^ r = N % 2 ^ r

theorem product_gives_all_prefixes (N p q : Nat) (h : p * q = N) :
    PrefixCompatible N p q := by
  intro r
  calc
    ((p % 2 ^ r) * (q % 2 ^ r)) % 2 ^ r = (p * q) % 2 ^ r :=
      (Nat.mul_mod p q (2 ^ r)).symm
    _ = N % 2 ^ r := congrArg (fun z => z % 2 ^ r) h

theorem prefixes_force_product (n N p q : Nat)
    (hN : N < 2 ^ n) (hpq : p * q < 2 ^ n)
    (hprefix : ((p % 2 ^ n) * (q % 2 ^ n)) % 2 ^ n = N % 2 ^ n) :
    p * q = N := by
  have h := (Nat.mul_mod p q (2 ^ n)).trans hprefix
  simpa only [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hN] using h

/-- Finite prefix conditions plus the target product-width bound. -/
def AcceptedEndpoints (n N p q : Nat) : Prop :=
  Prime p ∧ Prime q ∧ q < p ∧ p * q < 2 ^ n ∧
    ∀ r, r ≤ n → ((p % 2 ^ r) * (q % 2 ^ r)) % 2 ^ r = N % 2 ^ r

theorem acceptedEndpoints_iff_factors (n N p q : Nat) (hN : N < 2 ^ n) :
    AcceptedEndpoints n N p q ↔ OrderedFactors N p q := by
  constructor
  · rintro ⟨hp, hq, horder, hbound, hprefix⟩
    exact ⟨hp, hq, horder, prefixes_force_product n N p q hN hbound (hprefix n (Nat.le_refl n))⟩
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · simpa only [h.2.2.2] using hN
    · intro r _
      exact product_gives_all_prefixes N p q h.2.2.2 r

def GraphWithin (M : Machine) (bound : Nat → Nat) : Prop :=
  ∀ input : List Bool, Canonical input → Semiprime (decode input) →
    ∃ (steps : Nat) (finish : Config M),
      Runs M steps (initial M input) finish ∧ Halted M finish ∧
      AcceptedEndpoints input.length (decode input) (decode finish.left) (decode finish.right) ∧
      steps ≤ bound input.length

/-- Same machine, same actual trace and same bound, for the endpoint encoding. -/
theorem graphWithin_iff_factorsWithin (M : Machine) (bound : Nat → Nat) :
    GraphWithin M bound ↔ FactorsWithin M bound := by
  constructor
  · intro h input hc hs
    obtain ⟨steps, finish, run, halt, endpoint, time⟩ := h input hc hs
    exact ⟨steps, finish, run, halt,
      (acceptedEndpoints_iff_factors _ _ _ _ (decode_lt_pow_length input)).mp endpoint, time⟩
  · intro h input hc hs
    obtain ⟨steps, finish, run, halt, factors, time⟩ := h input hc hs
    exact ⟨steps, finish, run, halt,
      (acceptedEndpoints_iff_factors _ _ _ _ (decode_lt_pow_length input)).mpr factors, time⟩

/-- Open proposition, not a theorem and not an axiom. -/
def PolynomialFactoring : Prop :=
  ∃ (M : Machine) (C k : Nat), 0 < C ∧
    FactorsWithin M (fun n => C * (n + 1) ^ k)

/-- Open proposition, equivalent to PolynomialFactoring in this encoding. -/
def PolynomialGraphRecovery : Prop :=
  ∃ (M : Machine) (C k : Nat), 0 < C ∧
    GraphWithin M (fun n => C * (n + 1) ^ k)

theorem polynomial_graph_iff_factoring :
    PolynomialGraphRecovery ↔ PolynomialFactoring := by
  constructor <;> rintro ⟨M, C, k, hC, h⟩
  · exact ⟨M, C, k, hC, (graphWithin_iff_factorsWithin M _).mp h⟩
  · exact ⟨M, C, k, hC, (graphWithin_iff_factorsWithin M _).mpr h⟩

/-- The negative question is retained too; no hardness conjecture is assumed. -/
theorem no_polynomial_graph_iff_no_polynomial_factoring :
    (¬PolynomialGraphRecovery) ↔ (¬PolynomialFactoring) :=
  not_congr polynomial_graph_iff_factoring

def LinearFactoring : Prop :=
  ∃ (M : Machine) (C : Nat), 0 < C ∧ FactorsWithin M (fun n => C * (n + 1))

def LinearGraphRecovery : Prop :=
  ∃ (M : Machine) (C : Nat), 0 < C ∧ GraphWithin M (fun n => C * (n + 1))

theorem linear_graph_iff_factoring : LinearGraphRecovery ↔ LinearFactoring := by
  constructor <;> rintro ⟨M, C, hC, h⟩
  · exact ⟨M, C, hC, (graphWithin_iff_factorsWithin M _).mp h⟩
  · exact ⟨M, C, hC, (graphWithin_iff_factorsWithin M _).mpr h⟩

def FactorExecution (M : Machine) (input : List Bool) (steps : Nat) : Prop :=
  ∃ finish : Config M, Runs M steps (initial M input) finish ∧ Halted M finish ∧
    OrderedFactors (decode input) (decode finish.left) (decode finish.right)

def CorrectFactorer (M : Machine) : Prop :=
  ∀ input, Canonical input → Semiprime (decode input) →
    ∃ steps, FactorExecution M input steps

def FasterOn (candidate reference : Machine) (input : List Bool) : Prop :=
  ∃ a b, FactorExecution candidate input a ∧ FactorExecution reference input b ∧ a < b

theorem not_faster_than_self (M : Machine) (input : List Bool) :
    ¬FasterOn M M input := by
  rintro ⟨a, b, ⟨left, runL, haltL, _⟩, ⟨right, runR, haltR, _⟩, hab⟩
  have h := (halting_runs_unique runL haltL runR haltR).1
  omega

/-- A correct factorer cannot be strictly faster than every correct factorer. -/
theorem not_faster_than_every_factorer (M : Machine) (input : List Bool)
    (hM : CorrectFactorer M) :
    ¬(∀ reference, CorrectFactorer reference → FasterOn M reference input) := by
  intro h
  exact not_faster_than_self M input (h M hM)

/-- An open comparison for a specified executable reference, using actual traces. -/
def EventualSpeedupOver (reference : Machine) : Prop :=
  ∃ candidate, CorrectFactorer candidate ∧ CorrectFactorer reference ∧
    ∃ threshold, ∀ input, Canonical input → Semiprime (decode input) →
      threshold ≤ input.length → FasterOn candidate reference input

end PrimeGraph.Equivalence
