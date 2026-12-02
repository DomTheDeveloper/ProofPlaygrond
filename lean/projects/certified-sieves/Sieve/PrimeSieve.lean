import Std

/-!
# Exhaustive proper-divisor filtering for finite prime generation

This is a deliberately simple, completely specified finite sieve:
test every candidate against its smaller possible divisors, then filter a
finite range. It is not the optimized marking algorithm of Eratosthenes.
The theorems below certify its accepted set and output membership.
They do not claim an optimized runtime or a machine-level complexity bound.
-/

namespace CertifiedSieve.PrimeSieve

/-- The elementary divisor-based specification of primality. -/
def primeSpec (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- Finite, executable proper-divisor filtering. -/
def passes (n : Nat) : Bool :=
  decide (2 ≤ n) &&
    (List.range n).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

/-- Every number from zero through the inclusive bound is tested. -/
def primeSieve (bound : Nat) : List Nat :=
  (List.range (bound + 1)).filter passes

theorem passes_iff_primeSpec (n : Nat) :
    passes n = true ↔ primeSpec n := by
  unfold passes primeSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    have hnpos : 0 < n := by omega
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
    have hdle : d ≤ n := Nat.le_of_dvd hnpos hd
    by_cases heq : d = n
    · exact Or.inr heq
    · have hdlt : d < n := by omega
      have htest := h.2 d hdlt
      have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hd
      have hsmall : d < 2 := by
        rcases htest with hsmall | hnot
        · exact hsmall
        · exact False.elim (hnot hmod)
      exact Or.inl (by omega)
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hdlt
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · apply Or.inr
      intro hmod
      have hd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases h.2 d hd with hunit | hself
      · omega
      · omega

theorem mem_primeSieve_iff (bound n : Nat) :
    n ∈ primeSieve bound ↔ n ≤ bound ∧ primeSpec n := by
  constructor
  · intro h
    have hfilter := List.mem_filter.mp h
    have hlt : n < bound + 1 := List.mem_range.mp hfilter.1
    exact ⟨by omega, (passes_iff_primeSpec n).1 hfilter.2⟩
  · intro h
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega),
      (passes_iff_primeSpec n).2 h.2⟩

theorem primeSieve_sound {bound n : Nat}
    (h : n ∈ primeSieve bound) : primeSpec n :=
  ((mem_primeSieve_iff bound n).1 h).2

theorem primeSieve_complete {bound n : Nat}
    (hbound : n ≤ bound) (hprime : primeSpec n) :
    n ∈ primeSieve bound :=
  (mem_primeSieve_iff bound n).2 ⟨hbound, hprime⟩

end CertifiedSieve.PrimeSieve

#print axioms CertifiedSieve.PrimeSieve.passes_iff_primeSpec
#print axioms CertifiedSieve.PrimeSieve.mem_primeSieve_iff
#print axioms CertifiedSieve.PrimeSieve.primeSieve_sound
#print axioms CertifiedSieve.PrimeSieve.primeSieve_complete

