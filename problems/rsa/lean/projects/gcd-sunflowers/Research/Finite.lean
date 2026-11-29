module

public import Research.Tower

@[expose] public section
namespace SunflowerResearch

theorem tower_vertices (t : ℕ) : Fintype.card (tower t).V = 6^t := by
  induction t with
  | zero => change Fintype.card Unit = 6^0; simp
  | succ t ih =>
    change Fintype.card (Σ _ : Fin 6, (tower t).V) = 6^(t+1)
    simp [Fintype.card_sigma, ih, pow_succ, Nat.mul_comm]

/-- A finite arithmetic version at every depth and every block count. -/
theorem tower_squarefree_integers (t m : ℕ) :
    ∃ A : Finset ℕ, A.card = (10^nodes t)^m ∧
      (∀ n ∈ A, Squarefree n ∧ n.primeFactors.card = 3^t*m ∧
        n ≤ Nat.nth Nat.Prime (m*6^t-1)^(3^t*m)) ∧ ¬ GcdBlocks.HasGcdSubset 3 A := by
  classical
  obtain ⟨cnt, hu, hf⟩ := tower_certificate t
  simpa only [cnt, tower_vertices] using
    GcdBlocks.template_bound (by decide : 2 ≤ 3) (members (tower t)) hu hf m

/-- Ten thousand squarefree products of nine primes can all avoid equal pairwise GCDs. -/
theorem ten_thousand_nine_factors :
    ∃ A : Finset ℕ, A.card = 10000 ∧ (∀ n ∈ A, Squarefree n ∧
      n.primeFactors.card = 9 ∧ n ≤ Nat.nth Nat.Prime 35^9) ∧ ¬ GcdBlocks.HasGcdSubset 3 A := by
  exact tower_squarefree_integers 2 1

end SunflowerResearch
