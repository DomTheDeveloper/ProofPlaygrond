module

public import DivisorBoundary

/-!
# A harmonic main term does not resolve divisor boundaries

The exact rational decomposition of a finite floor sum is a harmonic main
term minus a sum of normalized remainders. At neighboring numerators, the
remainder difference is the harmonic sum minus the actual divisor count.
Consequently a large common bias in the harmonic main-term estimates does
not produce the strict paired accuracy required by the half-unit certificate.

For the distinct-prime prefix below the square-root cutoff, the divisor count
is zero or one. From cutoff seven onward, the harmonic main-term surrogate
has paired error strictly greater than one half on every such query.

This is an audit of this specified surrogate. It is not a lower bound for
richer analytic estimates, arithmetic algorithms, or factorization.
-/

@[expose] public section

namespace QuadraticResidueStructure

open scoped BigOperators

/-- The finite rational harmonic sum over the supplied denominators. -/
def finiteHarmonicSum (indices : Finset Nat) : Rat :=
  ∑ d ∈ indices, 1 / (d : Rat)

/-- Sum the remainders normalized by their denominators. Positive denominators
are an explicit hypothesis of the floor-sum decomposition below. -/
def finiteRemainderSum (N : Nat) (indices : Finset Nat) : Rat :=
  ∑ d ∈ indices, (N % d : Nat) / (d : Rat)

/-- The quotient-remainder law, expressed without approximation in the rationals. -/
theorem floor_quotient_harmonic_decomposition (N d : Nat) (positive : 0 < d) :
    ((N / d : Nat) : Rat) =
      (N : Rat) * (1 / (d : Rat)) - (N % d : Nat) / (d : Rat) := by
  have divisorNonzero : (d : Rat) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  have division : ((N % d : Nat) : Rat) + (d : Rat) * ((N / d : Nat) : Rat) =
      (N : Rat) := by exact_mod_cast (Nat.mod_add_div N d)
  field_simp
  nlinarith

/-- The remainder term is exact; omitting it is an approximation. -/
theorem finiteFloorSum_harmonic_decomposition (N : Nat) (indices : Finset Nat)
    (positiveIndices : ∀ d ∈ indices, 0 < d) :
    (finiteFloorSum N indices : Rat) =
      (N : Rat) * finiteHarmonicSum indices - finiteRemainderSum N indices := by
  unfold finiteFloorSum finiteHarmonicSum finiteRemainderSum
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d member
  exact floor_quotient_harmonic_decomposition N d (positiveIndices d member)

/-- The residual difference retains precisely the divisor-count information
removed from the smooth main term. -/
theorem finiteRemainderSum_neighbor_difference (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) (positiveIndices : ∀ d ∈ indices, 0 < d) :
    finiteRemainderSum N indices - finiteRemainderSum (N - 1) indices =
      finiteHarmonicSum indices - (finiteDivisorCount N indices : Rat) := by
  have plusModel := finiteFloorSum_harmonic_decomposition N indices positiveIndices
  have minusModel := finiteFloorSum_harmonic_decomposition (N - 1) indices positiveIndices
  have neighbor : (finiteFloorSum N indices : Rat) -
      (finiteFloorSum (N - 1) indices : Rat) = (finiteDivisorCount N indices : Rat) := by
    exact_mod_cast (finiteFloorSum_neighbor_difference N indices positive)
  have predecessor : ((N - 1 : Nat) : Rat) = (N : Rat) - 1 := by
    exact_mod_cast (show (N : Int) - 1 = (N - 1 : Nat) by omega).symm
  rw [predecessor] at minusModel
  nlinarith

/-- An arbitrary common additive bias cancels. The remaining error of the
harmonic main-term surrogate is exactly the harmonic sum minus the count. -/
theorem harmonic_main_term_paired_error (N : Nat) (indices : Finset Nat)
    (positive : 0 < N) (bias : Rat) :
    (((N : Rat) * finiteHarmonicSum indices + bias) -
        (((N - 1 : Nat) : Rat) * finiteHarmonicSum indices + bias)) -
      (finiteDivisorCount N indices : Rat) =
        finiteHarmonicSum indices - (finiteDivisorCount N indices : Rat) := by
  have predecessor : ((N - 1 : Nat) : Rat) = (N : Rat) - 1 := by
    exact_mod_cast (show (N : Int) - 1 = (N - 1 : Nat) by omega).symm
  rw [predecessor]
  ring

/-- Adding denominators cannot decrease the harmonic sum. This monotonicity
also permits zero, whose rational reciprocal is zero. -/
theorem finiteHarmonicSum_mono (small large : Finset Nat) (subset : small ⊆ large) :
    finiteHarmonicSum small ≤ finiteHarmonicSum large := by
  apply Finset.sum_le_sum_of_subset_of_nonneg subset
  intro d _ _
  positivity

/-- The first prefix needed by the uniform half-unit failure bound. -/
theorem finiteHarmonicSum_two_seven :
    finiteHarmonicSum (Finset.Icc 2 7) = 223 / 140 := by
  norm_num [finiteHarmonicSum, Finset.sum_Icc_succ_top]

/-- Every prefix extending through seven has harmonic mass strictly above 3/2. -/
theorem finiteHarmonicSum_prefix_gt_three_halves (t : Nat) (atLeastSeven : 7 ≤ t) :
    (3 / 2 : Rat) < finiteHarmonicSum (Finset.Icc 2 t) := by
  have subset : Finset.Icc 2 7 ⊆ Finset.Icc 2 t := by
    intro d member
    rcases Finset.mem_Icc.mp member with ⟨lower, upper⟩
    exact Finset.mem_Icc.mpr ⟨lower, le_trans upper atLeastSeven⟩
  have mono := finiteHarmonicSum_mono _ _ subset
  rw [finiteHarmonicSum_two_seven] at mono
  linarith

/-- For a zero-or-one target count and harmonic mass above 3/2, the error
strictly exceeds the half-unit decision threshold. -/
theorem harmonic_count_error_gt_half (harmonic : Rat) (count : Nat)
    (large : (3 / 2 : Rat) < harmonic) (atMostOne : count ≤ 1) :
    (1 / 2 : Rat) < |harmonic - (count : Rat)| := by
  have countBound : (count : Rat) ≤ 1 := by exact_mod_cast atMostOne
  have signed : (1 / 2 : Rat) < harmonic - (count : Rat) := by linarith
  exact lt_of_lt_of_le signed (le_abs_self _)

/-- The harmonic main-term surrogate, with any shared additive bias, fails the
strict half-unit paired-error criterion on every distinct-prime prefix with
`7 ≤ t` and `t*t ≤ p*q`. This excludes this surrogate only. -/
theorem semiprime_harmonic_main_term_error_gt_half (p q t : Nat)
    (primeP : Nat.Prime p) (primeQ : Nat.Prime q) (ordered : p < q)
    (cutoff : t * t ≤ p * q) (atLeastSeven : 7 ≤ t) (bias : Rat) :
    (1 / 2 : Rat) <
      |((((p * q : Nat) : Rat) * finiteHarmonicSum (Finset.Icc 2 t) + bias) -
          (((p * q - 1 : Nat) : Rat) * finiteHarmonicSum (Finset.Icc 2 t) + bias)) -
        (finiteDivisorCount (p * q) (Finset.Icc 2 t) : Rat)| := by
  rw [harmonic_main_term_paired_error (p * q) (Finset.Icc 2 t)
    (Nat.mul_pos primeP.pos primeQ.pos) bias]
  apply harmonic_count_error_gt_half _ _
    (finiteHarmonicSum_prefix_gt_three_halves t atLeastSeven)
  rw [semiprime_divisorCount_boundary p q t primeP primeQ ordered cutoff]
  split_ifs <;> omega

end QuadraticResidueStructure
