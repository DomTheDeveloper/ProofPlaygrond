import Solution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs

/-! Explicit targets. Each definition denotes a proposition. No declaration
assumes that a polynomial-time factor finder, a suitable prefactor, an
efficient prefix oracle, or the proposed faster grid machine exists. -/
namespace SemiprimeQuestions
open Factoring

def polynomialFactoring : Prop := ∃ (M : FactoringMachine) (A d : ℕ),
  FactorsWithin M (fun b => A*(b+1)^d)

def polynomialPrefactors : Prop := ∃ (M : FactoringMachine) (B d : ℕ), ∀ k : ℕ,
  0<k → FactorsWithin M (fun b => B*k^d*2^(b/k))

/-- The predicate checked by public successful-offset queries. -/
def useful (N a b x : ℕ) : Prop := ∃ t : ℕ,
  x^2=4*N*a*b+t^2 ∧ 1<Nat.gcd ((x-t)/2) N ∧ Nat.gcd ((x-t)/2) N<N

def usefulPrefix (N : ℕ) (candidates : List (ℕ × ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ z ∈ candidates.take k, useful N z.1 z.2.1 z.2.2

/-- Every true prefix query stays true when more candidates are appended. -/
theorem usefulAppend {N : ℕ} {xs ys : List (ℕ × ℕ × ℕ)} :
    (∃ z ∈ xs, useful N z.1 z.2.1 z.2.2) →
    ∃ z ∈ xs++ys, useful N z.1 z.2.1 z.2.2 := by
  rintro ⟨z,hm,hu⟩
  exact ⟨z,List.mem_append_left _ hm,hu⟩

/-- Factor-ratio promise discovery. The caller's bit model charges generating
and writing the list. Existence of a useful entry alone does not price it. -/
def cheapDirections (polytime : (ℕ → List (ℕ × ℕ)) → Prop) : Prop :=
  ∃ gen, polytime gen ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p<q → q≤2*p →
    ∃ z ∈ gen (p*q), 0<z.1 ∧ 0<z.2 ∧ (z.1*z.2).Coprime (p*q) ∧
      ((z.1*p-z.2*q)+(z.2*q-z.1*p))^4 ≤ p*q

/-- Time target suggested by the stronger probabilistic coloring argument.
The archived checked replacement driver instead uses a sixth-power grid. -/
noncomputable def eighthBaseRate : Prop :=
  ∃ M : FactoringMachine, M.FiniteAlphabets ∧ ∃ C : ℝ, 0<C ∧ ∀ b : ℕ,
    (M.time b : ℝ) ≤ 2^((C*(1+b))/(1+Real.log (1+b))^(Real.log (12/11)/Real.log 8))

/-- Divisor-cover component of the prefactored difference-set conjecture.
Explicit constructions and the cost of prefactorizations are additional hypotheses. -/
def divisorCover (X : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ n : ℕ, 0<n → n≤X → ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ n ∣ (a-b)+(b-a)

end SemiprimeQuestions
