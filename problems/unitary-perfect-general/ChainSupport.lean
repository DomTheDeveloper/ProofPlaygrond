import ChainBalance
import Mathlib.Data.Nat.Factorization.Basic

/-! Disjointness and the odd-prime forcing rule for Mersenne square chains.
Dom the Developer. -/

namespace UnitaryChain

/-- Removing powers of two from an entry minus one identifies its odd base. -/
theorem entry_odd_part (p i : ℕ) (hp : p % 4 = 3) :
    ordCompl[2] (entry p i - 1) = (p-1)/2 := by
  have ht : p-1 = 2*((p-1)/2) := by omega
  have hn : ¬ 2 ∣ ((p-1)/2) := by omega
  have h : entry p i - 1 = 2^(i+1) * ((p-1)/2) := by
    simp only [entry, Nat.add_sub_cancel]
    conv_lhs => rw [ht]
    rw [pow_succ, Nat.mul_assoc]
  rw [h, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hn]

theorem bases_equal_of_shared_entry {p q i j : ℕ}
    (hp : p % 4 = 3) (hq : q % 4 = 3) (h : entry p i = entry q j) : p = q := by
  have he := congrArg (fun z => ordCompl[2] (z-1)) h
  change ordCompl[2] (entry p i - 1) = ordCompl[2] (entry q j - 1) at he
  rw [entry_odd_part _ _ hp, entry_odd_part _ _ hq] at he
  omega

theorem internal_mod_four (p i : ℕ) (hp : p % 4 = 3) :
    entry p (i+1) % 4 = 1 := by
  have ht : p-1 = 2*((p-1)/2) := by omega
  have he : entry p (i+1) = 4*(2^i*((p-1)/2))+1 := by
    unfold entry
    conv_lhs => rw [ht, pow_succ]
    ring
  omega

/-- A component successor forces each of its odd prime divisors into n. -/
theorem prime_forced {n u v r : ℕ} (h : u*v = 2*n)
    (hr : r.Prime) (hodd : r ≠ 2) (hd : r ∣ u) : r ∣ n := by
  have h' : r ∣ 2*n := h ▸ dvd_mul_of_dvd_left hd v
  rcases hr.dvd_mul.mp h' with h₂ | hn
  · exact (hodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h₂)).elim
  · exact hn

end UnitaryChain
