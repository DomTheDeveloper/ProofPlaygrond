import AntiprimeProbability
import Mathlib.NumberTheory.Chebyshev

/-! Earliest stage budget that covers at least one residual order. -/
namespace Antiprime.MinimumBudget

/-- Largest full prime-power divisor for positive n; the empty maximum for 1 is zero. -/
def maxPrimePower (n : ℕ) : ℕ := n.primeFactors.sup (fun p => p ^ n.factorization p)

theorem maxPrimePower_one : maxPrimePower 1 = 0 := by simp [maxPrimePower]

theorem dvd_coveredLcm_iff {n L : ℕ} (hn : n ≠ 0) :
    n ∣ Budget.coveredLcm L ↔ maxPrimePower n ≤ L := by
  change n ∣ Nat.lcmUpto L ↔ _
  rw [← Nat.factorization_le_iff_dvd hn (Nat.lcmUpto_ne_zero L)]
  constructor
  · intro h
    apply Finset.sup_le
    intro p hmem
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hpow := h p
    rw [Nat.factorization_lcmUpto _ hp] at hpow
    by_cases hL : L=0
    · subst L
      have nonzero : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
        (Nat.support_factorization (n:=n) ▸ hmem)
      simp at hpow
      exact False.elim (nonzero hpow)
    · exact (Nat.le_log_iff_pow_le hp.one_lt hL).mp hpow
  · intro h p
    by_cases hmem : p ∈ n.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hmem
      have hle := (Finset.sup_le_iff.mp h) p hmem
      have pos : 0 < p ^ n.factorization p := Nat.pow_pos hp.pos
      rw [Nat.factorization_lcmUpto _ hp]
      exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : L ≠ 0)).mpr hle
    · have hs : p ∉ n.factorization.support := by simpa only [Nat.support_factorization] using hmem
      rw [Finsupp.notMem_support_iff.mp hs]
      exact Nat.zero_le _

/-- Least budget where at least one order divides lcm(1,...,L). -/
def firstBudget (a b : ℕ) : ℕ := min (maxPrimePower a) (maxPrimePower b)

theorem covered_iff {a b L : ℕ} (ha : 0<a) (hb : 0<b) :
    a ∣ Budget.coveredLcm L ∨ b ∣ Budget.coveredLcm L ↔ firstBudget a b ≤ L := by
  rw [dvd_coveredLcm_iff ha.ne',dvd_coveredLcm_iff hb.ne']
  exact min_le_iff.symm

theorem first_crossing {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    (a ∣ Budget.coveredLcm (firstBudget a b) ∨ b ∣ Budget.coveredLcm (firstBudget a b)) ∧
    ∀ L < firstBudget a b, ¬(a ∣ Budget.coveredLcm L ∨ b ∣ Budget.coveredLcm L) := by
  exact ⟨(covered_iff ha hb).2 le_rfl,
    fun _ h hyes => (Nat.not_le_of_lt h) ((covered_iff ha hb).1 hyes)⟩

theorem first_with_one (b : ℕ) : firstBudget 1 b = 0 := by
  simp [firstBudget,maxPrimePower_one]

end Antiprime.MinimumBudget
