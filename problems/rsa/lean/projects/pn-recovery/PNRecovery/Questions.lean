module
public import PNRecovery.Endpoint
public import PNRecovery.Grid24

@[expose] public section
/-! # Research specifications and their status
By Dom the Developer. These propositions are definitions, never axioms.
The adaptive parallel-width specification is proved in ParallelWidth.lean.
The endpoint-machine goals and general modular-index goal remain unproved.
The execution model below must be supplied and independently connected to
a concrete bit machine before any bit-complexity conclusion is justified. -/
namespace PNRecovery.Questions

structure EndpointMachine where
  Program : Type
  run : Program → ℕ → ℕ → Option (ℤ × ℕ)

def bitLength (N : ℕ) : ℕ := N.log2+1

def PolynomialEndpointWindow (M : EndpointMachine) : Prop :=
  ∃ prog : M.Program, ∃ C k : ℕ, 0<C ∧
    ∀ p q : ℕ, p.Prime → q.Prime → q<p →
      ∃ estimate : ℤ, ∃ radius steps : ℕ,
        steps≤C*(bitLength (p*q))^k ∧ M.run prog (p*q) steps=some (estimate,radius) ∧
        |estimate-(Endpoint.endpoint (p*q) : ℤ)|≤(radius : ℤ) ∧
        radius^6≤(p*q)*(C*(bitLength (p*q))^k)^6

def PolynomialExactEndpoint (M : EndpointMachine) : Prop :=
  ∃ prog : M.Program, ∃ C k : ℕ, 0<C ∧
    ∀ p q : ℕ, p.Prime → q.Prime → q<p →
      ∃ steps : ℕ, steps≤C*(bitLength (p*q))^k ∧
        M.run prog (p*q) steps=some ((Endpoint.endpoint (p*q) : ℤ),0)

/-- The universal rounded-width specification, proved by
`PNRecovery.ParallelWidth.adaptive_parallel_width`. It is stronger than
checking and certifying the area of each proposed block separately. -/
def AdaptiveParallelWidthStatement : Prop :=
  ∀ N D c u h : ℕ, 64≤N → 1≤D → 1≤c → N≤c^3*D → 1≤h →
    2*(u+h)≤N-1 →
    let Q := 32*N
    let A := Nat.sqrt (Q^2*(N+u^2))
    let B := Nat.sqrt (Q^2*(N+(u+h)^2))
    40*c*Q*h≤63*A →
    let b : ℤ := (Q : ℤ)*h
    let r : ℤ := (B : ℤ)-A
    let C : ℤ := Nat.sqrt (N*(b^2-r^2).toNat)
    let J : ℤ := ((A : ℤ)+1)*h-r*u
    0≤2*(J-C) ∧ 2*(J-C)<(D : ℤ)*Q

def ContainsModularSolutions (N M a b c d r s : ℤ) : Prop :=
  ∀ t y : ℤ, (y^2-t^2)%M=N%M → Grid24.AffineLattice a b c d r s t y

/-- The all-moduli index formula remains to be formalized. Modulus 24 has
a separate checked sharpness theorem. Exact exponents are certified here
by divisibility and nondivisibility. -/
def GeneralModularIndexStatement : Prop :=
  ∀ N M : ℤ, ∀ e₂ e₃ : ℕ, 0<M → Int.gcd N M=1 →
    (2 : ℤ)^e₂ ∣ M → ¬(2 : ℤ)^(e₂+1) ∣ M →
    (3 : ℤ)^e₃ ∣ M → ¬(3 : ℤ)^(e₃+1) ∣ M →
    let D : ℤ := (2 : ℤ)^(min e₂ 3)*(3 : ℤ)^(min e₃ 1)
    (∃ a b c d r s : ℤ, |a*d-b*c|=D ∧ ContainsModularSolutions N M a b c d r s) ∧
    (∀ a b c d r s : ℤ, ContainsModularSolutions N M a b c d r s → a*d-b*c ∣ D)

end PNRecovery.Questions
