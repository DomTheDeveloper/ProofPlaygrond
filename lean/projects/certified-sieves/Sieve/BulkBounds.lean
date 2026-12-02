import Sieve.Periodic

/-!
# Magnitude bounds for periodic correction tables

The bounds apply to arbitrary signed integer-valued sequences. No polynomial
hypothesis is needed. They certify magnitudes, table length, and the existing
builder's declared source-evaluation count. They do not formalize bit lengths,
allocation overhead, elapsed time, or a machine-level storage bound.

With ordinary signed binary encoding, the proved D+1 table entries and
D*(D-1) magnitude bound imply O(D log(D+1)) bits for the integer payload.
This prose consequence assumes that encoding; it is not a Lean bit-cost theorem.
-/

namespace CertifiedSieve.BulkBounds

/-- The difference between two Euclidean remainders has magnitude at most D-1. -/
theorem remainder_difference_bound (u v D : Int) (positive : 0 < D) :
    -(D - 1) ≤ u % D - v % D ∧ u % D - v % D ≤ D - 1 := by
  have hu0 := Int.emod_nonneg u (show D ≠ 0 by omega)
  have huD := Int.emod_lt_of_pos u positive
  have hv0 := Int.emod_nonneg v (show D ≠ 0 by omega)
  have hvD := Int.emod_lt_of_pos v positive
  omega

/-- The floor-difference correction bound allows signed numerators and offsets. -/
theorem correction_bound (P E : Nat → Int) (D : Int)
    (positive : 0 < D) (i : Nat) :
    -(D - 1) ≤ Periodic.correction P E D i ∧
      Periodic.correction P E D i ≤ D - 1 := by
  exact remainder_difference_bound (P i) (P i + E i) D positive

/-- A finite signed sequence with pointwise bounds has the corresponding sum
bounds. A separate b>=0 hypothesis is unnecessary: the hypotheses already
suffice, including the empty prefix. -/
theorem prefix_bounded (f : Nat → Int) (b : Int) (n : Nat)
    (bounds : ∀ i, i < n → -b ≤ f i ∧ f i ≤ b) :
    -((n : Int) * b) ≤ Periodic.«prefix» f n ∧
      Periodic.«prefix» f n ≤ (n : Int) * b := by
  induction n with
  | zero => simp [Periodic.«prefix»]
  | succ n ih =>
    have last := bounds n (by omega)
    have previous := ih (by intro i hi; exact bounds i (by omega))
    rw [Periodic.prefix_succ]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- A nonnegative per-term bound can be charged against a longer supplied
length cap, while retaining the sharper prefix theorem above. -/
theorem prefix_bounded_by_cap (f : Nat → Int) (b : Int)
    (nonnegative : 0 ≤ b) (n cap : Nat) (length_bound : n ≤ cap)
    (bounds : ∀ i, i < n → -b ≤ f i ∧ f i ≤ b) :
    -((cap : Int) * b) ≤ Periodic.«prefix» f n ∧
      Periodic.«prefix» f n ≤ (cap : Int) * b := by
  have hp := prefix_bounded f b n bounds
  have hm : (n : Int) * b ≤ (cap : Int) * b :=
    Int.mul_le_mul_of_nonneg_right (by omega) nonnegative
  omega

/-- Any correction prefix is bounded by its own length times D-1. -/
theorem correction_prefix_bounded (P E : Nat → Int) (D : Int)
    (positive : 0 < D) (n : Nat) :
    -((n : Int) * (D - 1)) ≤ Periodic.«prefix» (Periodic.correction P E D) n ∧
      Periodic.«prefix» (Periodic.correction P E D) n ≤ (n : Int) * (D - 1) := by
  apply prefix_bounded
  intro i _
  exact correction_bound P E D positive i

/-- Every prefix within a full residue period has the common magnitude bound. -/
theorem correction_prefix_within_period (P E : Nat → Int) (D n : Nat)
    (positive : 0 < D) (within : n ≤ D) :
    -((D : Int) * ((D : Int) - 1)) ≤
        Periodic.«prefix» (Periodic.correction P E (D : Int)) n ∧
      Periodic.«prefix» (Periodic.correction P E (D : Int)) n ≤
        (D : Int) * ((D : Int) - 1) := by
  apply prefix_bounded_by_cap _ ((D : Int) - 1) (by omega) n D within
  intro i _
  exact correction_bound P E (D : Int) (by omega) i

/-- The actual cached entry equals the proved bounded prefix. -/
theorem correction_cache_entry_bounded (P E : Nat → Int) (D j : Nat)
    (positive : 0 < D) (within : j ≤ D) :
    -((D : Int) * ((D : Int) - 1)) ≤
        Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ∧
      Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ≤
        (D : Int) * ((D : Int) - 1) := by
  rw [Periodic.prefixCache_entry _ D j within]
  exact correction_prefix_within_period P E D j positive within

/-- A complete representation certificate: D+1 entries, exactly D declared
source evaluations, and the signed magnitude bound on every valid table entry.
The source count deliberately excludes arithmetic and allocation costs. -/
theorem correction_cache_certificate (P E : Nat → Int) (D : Nat)
    (positive : 0 < D) :
    (Periodic.prefixCache (Periodic.correction P E (D : Int)) D).size = D + 1 ∧
    (Periodic.buildPrefixAux (Periodic.correction P E (D : Int)) 0 0 D).2 = D ∧
    (∀ j, j ≤ D →
      -((D : Int) * ((D : Int) - 1)) ≤
          Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ∧
        Periodic.cacheRead (Periodic.prefixCache (Periodic.correction P E (D : Int)) D) j ≤
          (D : Int) * ((D : Int) - 1)) := by
  refine ⟨Periodic.prefixCache_size _ D, Periodic.buildPrefixAux_calls _ 0 0 D, ?_⟩
  intro j hj
  exact correction_cache_entry_bounded P E D j positive hj

end CertifiedSieve.BulkBounds

#print axioms CertifiedSieve.BulkBounds.remainder_difference_bound
#print axioms CertifiedSieve.BulkBounds.correction_bound
#print axioms CertifiedSieve.BulkBounds.prefix_bounded
#print axioms CertifiedSieve.BulkBounds.prefix_bounded_by_cap
#print axioms CertifiedSieve.BulkBounds.correction_prefix_bounded
#print axioms CertifiedSieve.BulkBounds.correction_prefix_within_period
#print axioms CertifiedSieve.BulkBounds.correction_cache_entry_bounded
#print axioms CertifiedSieve.BulkBounds.correction_cache_certificate
