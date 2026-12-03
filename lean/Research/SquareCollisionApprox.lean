import Research.SquareCollisionCount
import Reverse.PrimeFoundation
import Mathlib.Tactic.Ring

/-!
# A uniform relative approximation for square collisions

For products of distinct odd primes, an integer accuracy parameter k ≥ 1 gives
relative error strictly below 1/k. The second output counts visited trial divisors.
-/
namespace Research.SquareCollisionApprox

/-- Visit s+1, s, ..., 2, stopping at the first proper divisor. -/
def probe (N : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none, 0)
  | s + 1 =>
    if s+2 < N ∧ s+2 ∣ N then (some (s+2), 1)
    else
      let result := probe N s
      (result.1, result.2+1)

theorem probe_spec (N s : ℕ) :
    (probe N s).2 ≤ s ∧
    (∀ d, (probe N s).1 = some d → 1 < d ∧ d < N ∧ d ∣ N) ∧
    ((probe N s).1 = none → ∀ d, 2 ≤ d → d ≤ s+1 → d < N → ¬ d ∣ N) := by
  induction s with
  | zero =>
    simp [probe]
    omega
  | succ s ih =>
    by_cases h : s+2 < N ∧ s+2 ∣ N
    · simp [probe, h]
    · simp only [probe, ite_eq_right h]
      refine ⟨by have := ih.1; omega, ih.2.1, ?_⟩
      intro miss d hlo hhi hproper hd
      by_cases hlast : d = s+2
      · exact h (hlast ▸ ⟨hproper, hd⟩)
      · exact ih.2.2 miss d hlo (by omega) hproper hd

/-- Return an upper estimate of the count and the number of trial candidates visited. -/
def estimate (N k : ℕ) : ℕ × ℕ :=
  let result := probe N (k-1)
  let value := match result.1 with
    | some d => (2*d-1)*(2*(N/d)-1)
    | none => 4*N
  (value, result.2)

theorem visits_le (N k : ℕ) : (estimate N k).2 ≤ k-1 := (probe_spec N (k-1)).1

theorem missed_correction (k p q : ℕ) (hp : k < p) (hq : k < q) :
    (2*p-1)*(2*q-1) ≤ 4*(p*q) ∧
    k*(4*(p*q)-(2*p-1)*(2*q-1)) < (2*p-1)*(2*q-1) := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hq
  subst p q
  simp only [Nat.succ_eq_add_one]
  have h₁ : 2*(k+1+a)-1 = 2*k+2*a+1 := by omega
  have h₂ : 2*(k+1+b)-1 = 2*k+2*b+1 := by omega
  rw [h₁, h₂]
  have delta : (2*k+2*a+1)*(2*k+2*b+1)+(4*k+2*a+2*b+3) =
      4*((k+1+a)*(k+1+b)) := by ring
  have rem : 4*((k+1+a)*(k+1+b))-(2*k+2*a+1)*(2*k+2*b+1) =
      4*k+2*a+2*b+3 := by omega
  have gap : (2*k+2*a+1)*(2*k+2*b+1) =
      k*(4*k+2*a+2*b+3)+(1+k+2*(k+1)*(a+b)+4*a*b) := by ring
  rw [rem]
  constructor <;> omega

theorem relative_guarantee {p q : ℕ} [NeZero p] [NeZero q]
    (hp : p.Prime) (hq : q.Prime) (oddp : Odd p) (oddq : Odd q)
    (hne : p ≠ q) {k : ℕ} (hk : 0 < k) :
    let C := SquareCollisionCount.count (p*q)
    let A := (estimate (p*q) k).1
    C ≤ A ∧ k*(A-C) < C := by
  dsimp only
  rw [SquareCollisionCount.count_distinct_odd_primes hp hq oddp oddq hne]
  have spec := probe_spec (p*q) (k-1)
  cases h : (probe (p*q) (k-1)).1 with
  | none =>
    have miss := spec.2.2 h
    have hpN : p < p*q := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    have hqN : q < p*q := by simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
    have kp : k < p := by
      by_contra! hg
      exact miss p hp.two_le (by omega) hpN (Nat.dvd_mul_right p q)
    have kq : k < q := by
      by_contra! hg
      exact miss q hq.two_le (by omega) hqN (Nat.dvd_mul_left q p)
    simpa only [estimate, h] using missed_correction k p q kp kq
  | some d =>
    obtain ⟨hd₁, hd₂, hd⟩ := spec.2.1 d h
    have heq : p*q = d*((p*q)/d) := (Nat.mul_div_cancel' hd).symm
    have hits := BitRouteCore.factor_options (Nat.prime_def.mp hp)
      (Nat.prime_def.mp hq) heq
    have pos : 0 < (2*p-1)*(2*q-1) := Nat.mul_pos (by have := hp.pos; omega)
      (by have := hq.pos; omega)
    rcases hits with one | ep | eq | full
    · omega
    · subst d
      simpa [estimate, h, hp.pos] using pos
    · subst d
      simpa [estimate, h, hq.pos, Nat.mul_comm] using pos
    · omega

/-- An integer upper estimate with relative error below 1/k is exact once k ≥ C. -/
theorem exact_at_high_precision {A C k : ℕ} (h : C ≤ A ∧ k*(A-C) < C)
    (hC : C ≤ k) : A = C := by
  by_contra ha
  have one : 1 ≤ A-C := by omega
  have mult := Nat.mul_le_mul_left k one
  simp only [Nat.mul_one] at mult
  omega

example : estimate 15 2 = (60, 1) := by decide
example : estimate 15 3 = (45, 1) := by decide

end Research.SquareCollisionApprox
