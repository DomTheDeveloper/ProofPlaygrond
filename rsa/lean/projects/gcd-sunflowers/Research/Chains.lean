module

public import Init

/-! A bound on the number of distinct prime divisors alone cannot force an equal-GCD triple. -/
@[expose] public section
namespace GcdChains

/-- The first two consecutive pairwise GCDs in a strict divisibility chain already differ. -/
theorem strict_chain {a b c : Nat} (hab : a ∣ b) (hbc : b ∣ c) (hne : a ≠ b) :
    Nat.gcd a b ≠ Nat.gcd b c := by
  simpa only [Nat.gcd_eq_left hab, Nat.gcd_eq_left hbc] using hne

/-- This infinite obstruction works for every integer base greater than one. -/
theorem powers {b i j k : Nat} (hb : 1 < b) (hij : i < j) (hjk : j < k) :
    Nat.gcd (b^i) (b^j) ≠ Nat.gcd (b^j) (b^k) :=
  strict_chain (Nat.pow_dvd_pow b (Nat.le_of_lt hij)) (Nat.pow_dvd_pow b (Nat.le_of_lt hjk))
    (Nat.ne_of_lt (Nat.pow_lt_pow_right hb hij))

/-- Every finite length is attainable using only positive powers of the single prime 2. -/
theorem arbitrarily_many (m : Nat) : ∃ a : Fin m → Nat,
    (∀ i, a i = 2^(i.val + 1)) ∧ (∀ i j, a i = a j → i = j) ∧
    ∀ i j k, i < j → j < k → Nat.gcd (a i) (a j) ≠ Nat.gcd (a j) (a k) := by
  refine ⟨fun i => 2^(i.val+1), fun _ => rfl, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hij : i.val = j.val
    · exact hij
    rcases Nat.lt_or_gt_of_ne hij with lt | gt
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.succ_lt_succ lt))) h)
    · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.succ_lt_succ gt))) h.symm)
  · intro i j k hij hjk
    exact powers (by decide) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjk)

end GcdChains
