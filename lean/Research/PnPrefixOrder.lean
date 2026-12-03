import Research.PnScaling

/-!
# The minimum recurrence order through the first divisor-swap jump

Byline: Dom the Developer

The recurrence is homogeneous with constant rational coefficients. Its last
required output is the first jump. Extending the observation window changes
the fitting problem.
-/

namespace PnScaling

/-- The recurrence must fit every window whose output lies at or before q. -/
def FitsPrefix (u : ℕ → ℚ) (q k : ℕ) : Prop :=
  ∃ c : Fin k → ℚ, ∀ n, n + k ≤ q →
    u (n + k) = ∑ i, c i * u (n + i.val)

/-- Only windows starting at zero and one need to be fitted at order m
on a prefix ending at m+1. Two coefficients suffice. -/
theorem fits_one_before_jump {u : ℕ → ℚ} {m : ℕ} (hm : 2 ≤ m)
    (hramp : ∀ i, i ≤ m → u i = (i : ℚ)) :
    FitsPrefix u (m+1) m := by
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  let a := u (m+1) - 2 * (m : ℚ)
  refine ⟨fun i => (if i = j₀ then a else 0) +
    (if i = j₁ then (m : ℚ) else 0), ?_⟩
  intro n hn
  simp_rw [add_mul, ite_mul, zero_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change u (n+m) = a*u (n+0) + (m : ℚ)*u (n+1)
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [hramp _ (by omega : m ≤ m), hramp 0 (by omega), hramp 1 (by omega)]
  · simp only [Nat.add_zero, Nat.one_add]
    rw [hramp 1 (by omega), hramp 2 hm]
    dsimp [a]
    ring

/-- The exact minimum for an arithmetic ramp followed by a nonzero jump. -/
theorem first_jump_minimum {u : ℕ → ℚ} {q : ℕ} (hq : 3 ≤ q)
    (hramp : ∀ i, i < q → u i = (i : ℚ)) (hjump : u q ≠ (q : ℚ)) :
    FitsPrefix u q (q-1) ∧ ∀ k, FitsPrefix u q k → q-1 ≤ k := by
  constructor
  · have he : q-1+1 = q := by omega
    simpa only [he] using (fits_one_before_jump (u := u) (m := q-1)
      (by omega) (fun i hi => hramp i (by omega)))
  · intro k hfit
    by_contra h
    have hd : u q - (q : ℚ) ≠ 0 := sub_ne_zero.mpr hjump
    exact no_short_homogeneous_recurrence hd (by omega : k+1 < q) u
      hramp (by ring) hfit

/-- For ordered prime factors with smaller prime at least three, the
prefix up to the first jump has minimum order exactly q-1. -/
theorem semiprime_first_jump_minimum {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q < p) (hq3 : 3 ≤ q) :
    let u := fun n => (orbit (p*q) n : ℚ)
    FitsPrefix u q (q-1) ∧ ∀ k, FitsPrefix u q k → q-1 ≤ k := by
  dsimp only
  have hqL : q < p*q - (p-q) :=
    lt_of_le_of_lt (sqrt_between_factors hp hq hqp).1
      (sqrt_before_outer_wrap hp hq hqp)
  apply first_jump_minimum hq3
  · intro i hi
    simp [orbit_prefix hp hq hqp i (lt_trans hi hqL), hi]
  · rw [orbit_prefix hp hq hqp q hqL, ite_eq_right (by omega)]
    exact_mod_cast (by omega : q+(p-q) ≠ q)


/-- The smaller prime two is exceptional. An order-one homogeneous
recurrence started at zero cannot reach one, regardless of the jump. -/
theorem prefix_at_two_minimum (u : ℕ → ℚ) (hz : u 0 = 0) (ho : u 1 = 1) :
    FitsPrefix u 2 2 ∧ ∀ k, FitsPrefix u 2 k → 2 ≤ k := by
  constructor
  · refine ⟨fun i => if i = (1 : Fin 2) then u 2 else 0, ?_⟩
    intro n hn
    have he : n = 0 := by omega
    subst n
    simp [ite_mul, ho]
  · intro k hfit
    by_contra h
    obtain ⟨c, hc⟩ := hfit
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · have hh := hc 1 (by decide)
      simp [ho] at hh
    · have hh := hc 0 (by decide)
      simp [ho, hz] at hh

/-- This formula includes every pair of distinct primes in increasing
order q < p, including the boundary case q = 2. -/
theorem semiprime_prefix_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) :
    let u := fun n => (orbit (p*q) n : ℚ)
    let m := max 2 (q-1)
    FitsPrefix u q m ∧ ∀ k, FitsPrefix u q k → m ≤ k := by
  by_cases h : 3 ≤ q
  · simpa [max_eq_right (by omega : 2 ≤ q-1)] using
      semiprime_first_jump_minimum hp hq hqp h
  · have h2 := hq.two_le
    have he : q = 2 := by omega
    subst q
    have hL : 2 < p*2-(p-2) :=
      lt_of_le_of_lt (sqrt_between_factors hp hq hqp).1
        (sqrt_before_outer_wrap hp hq hqp)
    apply prefix_at_two_minimum
    · rfl
    · rw [orbit_prefix hp hq hqp 1 (by omega)]
      simp

end PnScaling

#print axioms PnScaling.semiprime_prefix_order
