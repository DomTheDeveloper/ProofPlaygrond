import Std

/-!
# Counts of accepted candidates in a finite interval

By Dom the Developer.

The function counts accepted integer positions in `[s, s+n)`. The results
below concern operation counts and finite coverage, not machine timings.
-/

namespace RSA.BoundedRecovery

/-- Number of accepted positions in the half-open interval `[s, s+n)`. -/
def count (f : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f s n + if f (s+n) then 1 else 0

@[simp] theorem count_zero (f : Nat → Bool) (s : Nat) : count f s 0 = 0 := rfl

/-- No interval contains more accepted positions than positions. -/
theorem count_le_length (f : Nat → Bool) (s n : Nat) : count f s n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
      simp only [count]
      split <;> omega

/-- A pointwise stronger filter can only decrease the number of accepted positions. -/
theorem count_mono (f g : Nat → Bool) (s n : Nat)
    (h : ∀ x, f x = true → g x = true) : count f s n ≤ count g s n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
      simp only [count]
      have hi : (if f (s+n) then 1 else 0) ≤ (if g (s+n) then 1 else 0) := by
        cases hf : f (s+n) <;> cases hg : g (s+n) <;> simp_all
      omega

/-- An accepted offset strictly inside the interval gives a positive count. -/
theorem count_pos_of_accepted (f : Nat → Bool) (s n j : Nat)
    (hj : j < n) (hit : f (s+j) = true) : 0 < count f s n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : j < n
      · have pos := ih h
        simp only [count]
        split <;> omega
      · have eq : j = n := by omega
        subst j
        simp [count, hit]

/-- Absolute-coordinate form of finite coverage. -/
theorem count_pos_of_mem (f : Nat → Bool) (s n x : Nat)
    (lo : s ≤ x) (hi : x < s+n) (hit : f x = true) : 0 < count f s n := by
  apply count_pos_of_accepted f s n (x-s) (by omega)
  simpa [Nat.add_sub_of_le lo] using hit

/-- Splitting a contiguous interval preserves its exact count. -/
theorem count_add (f : Nat → Bool) (s n m : Nat) :
    count f s (n+m) = count f s n + count f (s+n) m := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
      simp [count, Nat.add_assoc, ih]

end RSA.BoundedRecovery
