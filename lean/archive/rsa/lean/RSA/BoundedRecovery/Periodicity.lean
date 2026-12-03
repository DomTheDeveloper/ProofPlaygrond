import RSA.BoundedRecovery.Counting

/-!
# Exact counts and limits of a fixed periodic filter

By Dom the Developer.

These are uniform arithmetic statements about the actual finite count function.
They prove the constant-factor scan-length limitation without importing a
machine-time model or assuming a running-time conclusion.
-/

namespace RSA.BoundedRecovery

/-- Repeating a period any natural number of times preserves the predicate. -/
theorem periodic_add_mul (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s q : Nat) : f (s+q*k) = f s := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]

/-- Translating a finite interval by one period preserves its count. -/
theorem count_shift_period (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s n : Nat) :
    count f (s+k) n = count f s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [count, ih]
      rw [show s+k+n = (s+n)+k by omega, period]

/-- Translating by any whole number of periods preserves the count. -/
theorem count_shift_period_mul (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s q n : Nat) :
    count f (s+q*k) n = count f s n := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, count_shift_period f k period]
      exact ih

/-- Every complete period contributes the same number of accepted positions. -/
theorem count_full_periods (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s q : Nat) :
    count f s (q*k) = q*count f s k := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, count_add, ih, count_shift_period_mul f k period]
      simp [Nat.succ_mul]

/-- Moving a complete period's starting point by one preserves its count. -/
theorem count_period_start_succ (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s : Nat) :
    count f (s+1) k = count f s k := by
  have split := count_add f s 1 k
  have one : count f s 1 = (if f s then 1 else 0) := by simp [count]
  have tail : count f s (k+1) = count f s k + (if f s then 1 else 0) := by
    rw [count, period]
  rw [show 1+k = k+1 by omega, one, tail] at split
  omega

/-- A complete period contains the same number of hits at every starting point. -/
theorem count_period_start_independent (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s : Nat) :
    count f s k = count f 0 k := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [count_period_start_succ f k period, ih]

/-- Exact full-block plus remainder decomposition, with no asymptotic notation. -/
theorem count_periodic_decomposition (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    count f s W = (W/k)*count f s k + count f s (W%k) := by
  have split : (W/k)*k+W%k = W := by
    have h := Nat.div_add_mod W k
    grind
  calc
    count f s W = count f s ((W/k)*k+W%k) := by rw [split]
    _ = count f s ((W/k)*k) + count f (s+(W/k)*k) (W%k) := count_add _ _ _ _
    _ = (W/k)*count f s k + count f s (W%k) := by
      rw [count_full_periods f k period, count_shift_period_mul f k period]

/-- Decomposition using the fixed residue census on `[0,k)`. -/
theorem count_periodic_residue_decomposition (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    count f s W = (W/k)*count f 0 k + count f s (W%k) := by
  rw [count_periodic_decomposition f k period, count_period_start_independent f k period]

/-- Clearing the density denominator gives an exact integer identity. -/
theorem count_periodic_weighted_identity (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    k*count f s W + count f s k*(W%k) =
      count f s k*W + k*count f s (W%k) := by
  have eq := count_periodic_decomposition f k period s W
  have split := Nat.div_add_mod W k
  grind

/-- The scaled count differs from its periodic density by at most one period. -/
theorem count_periodic_error_bounds (f : Nat → Bool) (k : Nat) (hk : 0 < k)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    k*count f s W ≤ count f s k*W + k*k ∧
      count f s k*W ≤ k*count f s W + k*k := by
  have eq := count_periodic_weighted_identity f k period s W
  have ha := count_le_length f s k
  have hb := count_le_length f s (W%k)
  have hr := Nat.mod_lt W hk
  have ar := Nat.mul_le_mul_right (W%k) ha
  have br := Nat.mul_le_mul_left k hb
  have rk := Nat.mul_le_mul_left k (Nat.le_of_lt hr)
  omega

/-- Signed form of the density error: `|k*C-a*W| ≤ k²`, expressed as bounds. -/
theorem count_periodic_signed_error (f : Nat → Bool) (k : Nat) (hk : 0 < k)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    -((k : Int)^2) ≤ (k : Int)*(count f s W : Int) -
        (count f s k : Int)*(W : Int) ∧
      (k : Int)*(count f s W : Int) -
        (count f s k : Int)*(W : Int) ≤ (k : Int)^2 := by
  have bounds := count_periodic_error_bounds f k hk period s W
  have upper : (k : Int)*(count f s W : Int) ≤
      (count f s k : Int)*(W : Int) + (k : Int)*(k : Int) := by
    exact_mod_cast bounds.1
  have lower : (count f s k : Int)*(W : Int) ≤
      (k : Int)*(count f s W : Int) + (k : Int)*(k : Int) := by
    exact_mod_cast bounds.2
  grind

/-- Density-error bounds using the fixed number of allowed residues. -/
theorem count_periodic_residue_error (f : Nat → Bool) (k : Nat) (hk : 0 < k)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) :
    -((k : Int)^2) ≤ (k : Int)*(count f s W : Int) -
        (count f 0 k : Int)*(W : Int) ∧
      (k : Int)*(count f s W : Int) -
        (count f 0 k : Int)*(W : Int) ≤ (k : Int)^2 := by
  have h := count_periodic_signed_error f k hk period s W
  rwa [count_period_start_independent f k period] at h

/-- An accepted point reduces to an accepted offset in the initial period. -/
theorem periodic_residue_hit (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s j : Nat) :
    f (s+j) = f (s+j%k) := by
  have split := Nat.div_add_mod j k
  have eq : s+j = (s+j%k)+(j/k)*k := by grind
  rw [eq, periodic_add_mul f k period]

/-- Any accepted offset witnesses that each complete period contributes. -/
theorem count_period_positive_of_hit (f : Nat → Bool) (k : Nat) (hk : 0 < k)
    (period : ∀ x, f (x+k) = f x) (s j : Nat) (hit : f (s+j) = true) :
    0 < count f s k := by
  apply count_pos_of_accepted f s k (j%k) (Nat.mod_lt j hk)
  rw [← periodic_residue_hit f k period]
  exact hit

/-- The number of complete periods is a lower bound when a period is nonempty. -/
theorem count_ge_full_periods (f : Nat → Bool) (k : Nat)
    (period : ∀ x, f (x+k) = f x) (s W : Nat)
    (nonempty : 0 < count f s k) : W/k ≤ count f s W := by
  have eq := count_periodic_decomposition f k period s W
  have mul := Nat.mul_le_mul_left (W/k) (show 1 ≤ count f s k by omega)
  simp only [Nat.mul_one] at mul
  omega

/-- A nonempty periodic filter with a retained endpoint has uniform linear bounds. -/
theorem count_periodic_linear_bounds (f : Nat → Bool) (k : Nat) (hk : 0 < k)
    (period : ∀ x, f (x+k) = f x) (s W : Nat) (hW : 0 < W)
    (endpoint : f (s+(W-1)) = true) :
    W ≤ 2*k*count f s W ∧ count f s W ≤ W := by
  have positive := count_pos_of_accepted f s W (W-1) (by omega) endpoint
  have nonempty := count_period_positive_of_hit f k hk period s (W-1) endpoint
  have qle := count_ge_full_periods f k period s W nonempty
  have split := Nat.div_add_mod W k
  have rem := Nat.mod_lt W hk
  have one : W/k+1 ≤ 2*count f s W := by omega
  have mul := Nat.mul_le_mul_left k one
  constructor
  · grind
  · exact count_le_length f s W

/-- Concrete constants for a modulus-128 periodic wheel. -/
theorem count_periodic_128_bounds (f : Nat → Bool)
    (period : ∀ x, f (x+128) = f x) (s W : Nat) (hW : 0 < W)
    (endpoint : f (s+(W-1)) = true) :
    W ≤ 256*count f s W ∧ count f s W ≤ W := by
  simpa using count_periodic_linear_bounds f 128 (by decide) period s W hW endpoint

end RSA.BoundedRecovery
