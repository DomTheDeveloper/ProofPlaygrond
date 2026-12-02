module

public import Research.Main

/-! Comparison with the fixed Formal Conjectures source at commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. The definition and target below are
copied from FormalConjectures/ErdosProblems/535.lean (Apache 2.0).
Only the namespace changes to allow both definitions to coexist. -/
@[expose] public section
open Filter Real
namespace Upstream535
noncomputable def f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}

theorem lower_bound : ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (N : ℝ) ^ (c / log (log (N : ℝ))) ≤ (f 3 N : ℝ) :=
  Erdos535.erdos_535.variants.lower_bound

example : f = Erdos535.f := rfl

end Upstream535
