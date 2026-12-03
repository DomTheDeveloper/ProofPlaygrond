import Std

/-!
# Exact finite enumeration and output counts for a periodic filter

`candidates M allowed n` enumerates complete periods below `n`, followed by
the admissible residues in the final incomplete period. `allowed` may contain
duplicates or be unordered. Every occurrence is retained; lengths below count
occurrences rather than distinct values. Membership is exact when `M > 0` and
every allowed residue is less than `M`.

The theorems count this actual list's outputs. They do not certify the time or
space used by an implementation, nor do they formalize real asymptotic limits.
For a fixed positive period and a fixed nonempty residue list, their finite
bounds support the usual mathematical conclusion that output count is linear
in the upper bound. No statement here applies that conclusion to a changing
period or to a separately bounded search problem.
-/

namespace PeriodicWheelCost

def candidates (period : Nat) (allowed : List Nat) (upper : Nat) : List Nat :=
  ((List.range (upper / period)).flatMap fun q =>
    allowed.map fun r => q * period + r) ++
  ((allowed.filter fun r => decide (r < upper % period)).map fun r =>
    (upper / period) * period + r)

/-- Exact output-occurrence count, including the final partial period. -/
theorem length_exact (period upper : Nat) (allowed : List Nat) :
    (candidates period allowed upper).length =
      (upper / period) * allowed.length +
        (allowed.filter fun r => decide (r < upper % period)).length := by
  simp [candidates, List.length_flatMap, List.map_const']

/-- Complete periods give the lower bound; the final period adds at most one
copy of the allowed-residue list. These count occurrences even with duplicates. -/
theorem length_bounds (period upper : Nat) (allowed : List Nat) :
    (upper / period) * allowed.length ≤ (candidates period allowed upper).length ∧
    (candidates period allowed upper).length ≤ (upper / period + 1) * allowed.length := by
  rw [length_exact]
  have tailBound := List.length_filter_le (fun r => decide (r < upper % period)) allowed
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Exact membership, with the period and residue-range premises exposed. -/
theorem mem_iff (period upper x : Nat) (allowed : List Nat)
    (positive : 0 < period) (bounded : ∀ r ∈ allowed, r < period) :
    x ∈ candidates period allowed upper ↔ x < upper ∧ x % period ∈ allowed := by
  have decomp : (upper / period) * period + upper % period = upper := by
    simpa [Nat.mul_comm] using Nat.div_add_mod upper period
  simp only [candidates, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro member
    rcases member with ⟨q, qbound, r, rmem, rfl⟩ | ⟨r, ⟨rmem, rbound⟩, rfl⟩
    · have rbound := bounded r rmem
      have blockBound : (q + 1) * period ≤ (upper / period) * period :=
        Nat.mul_le_mul_right period (by omega)
      simp only [Nat.add_mul, Nat.one_mul] at blockBound
      refine ⟨by omega, ?_⟩
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rbound] using rmem
    · refine ⟨by omega, ?_⟩
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (bounded r rmem)] using rmem
  · rintro ⟨xbound, residueMem⟩
    have xdecomp : (x / period) * period + x % period = x := by
      simpa [Nat.mul_comm] using Nat.div_add_mod x period
    by_cases quotientBefore : x / period < upper / period
    · exact Or.inl ⟨x / period, quotientBefore, x % period, residueMem, xdecomp⟩
    · have remBound := Nat.mod_lt upper positive
      have ceiling : upper < (upper / period + 1) * period := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have quotientBound := (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_trans xbound ceiling)
      have quotientEqual : x / period = upper / period := by omega
      rw [quotientEqual] at xdecomp
      exact Or.inr ⟨x % period, ⟨residueMem, by omega⟩, xdecomp⟩

/-- Advancing the upper bound by one positive period adds exactly one full
allowed list's worth of output occurrences. -/
theorem length_add_period (period upper : Nat) (allowed : List Nat)
    (positive : 0 < period) :
    (candidates period allowed (upper + period)).length =
      (candidates period allowed upper).length + allowed.length := by
  rw [length_exact, length_exact, Nat.add_div_right _ positive, Nat.add_mod_right]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end PeriodicWheelCost

#print axioms PeriodicWheelCost.length_exact
#print axioms PeriodicWheelCost.length_bounds
#print axioms PeriodicWheelCost.mem_iff
#print axioms PeriodicWheelCost.length_add_period
