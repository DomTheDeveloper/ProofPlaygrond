import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Transfer of a normalized main term to a count using second-moment bounds. -/
namespace Antiprime.PopulationTransfer

open Filter
open scoped BigOperators Topology

/-- Finite Cauchy–Schwarz comparison for arbitrary functions on the index set.
The squared discrepancies and the sum may in particular be indexed by primes. -/
theorem discrepancy_bound {ι : Type*} (Q : Finset ι) (c μ : ι → ℝ) (J : ℝ)
    (energy : ∑ i ∈ Q, (c i-μ i)^2 ≤ J) :
    ((∑ i ∈ Q, c i)-(∑ i ∈ Q, μ i))^2 ≤ (Q.card : ℝ)*J := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) (fun i => c i-μ i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _))

/-- If the normalized energy (including the number of observations) tends to
zero and the predicted main term tends to L, the measured main term tends
to L. The index sets, count functions and normalizing scales can all vary. -/
theorem asymptotic_transfer {α ι : Type*} (l : Filter α) (Q : α → Finset ι)
    (c μ : α → ι → ℝ) (J scale : α → ℝ) (L : ℝ)
    (energy : ∀ᶠ t in l, ∑ i ∈ Q t, (c t i-μ t i)^2 ≤ J t)
    (variance : Tendsto (fun t => ((Q t).card:ℝ)*J t/(scale t)^2) l (𝓝 0))
    (main : Tendsto (fun t => (∑ i ∈ Q t, μ t i)/scale t) l (𝓝 L)) :
    Tendsto (fun t => (∑ i ∈ Q t, c t i)/scale t) l (𝓝 L) := by
  let d := fun t => ((∑ i ∈ Q t, c t i)-(∑ i ∈ Q t, μ t i))/scale t
  have dsq : Tendsto (fun t => (d t)^2) l (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun t => sq_nonneg (d t))) _ variance
    filter_upwards [energy] with t h
    dsimp only [d]
    rw [div_pow]
    exact div_le_div_of_nonneg_right
      (discrepancy_bound (Q t) (c t) (μ t) (J t) h) (sq_nonneg _)
  have dzero : Tendsto d l (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using dsq.sqrt
  have sums := dzero.add main
  simpa only [d, Pi.add_apply, sub_div, sub_add_cancel, zero_add] using sums

end Antiprime.PopulationTransfer
