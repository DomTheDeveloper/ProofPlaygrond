import HeightObstruction

/-! Height conservation and individual equality for arbitrary lists of
Mersenne squares and odd singleton primes. Dom the Developer. -/

namespace UnitaryGeneralBalance
open UnitaryPrimeHeight
open UnitaryHeightObstruction

def raised (xs : List ℕ) := xs.map (·+1)
def total (xs : List ℕ) := (xs.map weight).sum

theorem weight_product (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x) : weight xs.prod = total xs := by
  induction xs with
  | nil => simp [weight, total]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, 0 < y := fun y hy => hp y (by simp [hy])
    simp only [List.prod_cons, weight_mul (hp x (by simp)) (List.prod_pos ht),
      ih ht, total, List.map_cons, List.sum_cons]

/-- Exact height budget for the unitary divisor equation, with no assumptions
on the odd components except positivity. -/
theorem balance_identity {a : ℕ} (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x)
    (hb : (2^a+1)*(raised xs).prod = 2*2^a*xs.prod) :
    weight (2^a+1) + total (raised xs) = 1+a+total xs := by
  have ht : ∀ y ∈ raised xs, 0 < y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    omega
  have he := congrArg weight hb
  rw [weight_mul (by positivity) (List.prod_pos ht),
    weight_mul (by positivity) (List.prod_pos hp),
    weight_mul (by decide) (by positivity), weight_two, weight_product _ ht,
    weight_product _ hp] at he
  simpa only [show weight (2^a) = a from defantHeight.powTwo a] using he

theorem mersenne_square_lower {q t : ℕ} (hq : q.Prime) (hodd : q ≠ 2) (ht : q+1=2^t) :
    weight (q^2) = 2*t ∧ 2*t ≤ weight (q^2+1) := by
  have hqweight := weight_prime_succ hq hodd
  rw [ht, show weight (2^t)=t from defantHeight.powTwo t] at hqweight
  constructor
  · rw [pow_two, weight_mul hq.pos hq.pos, hqweight]
    omega
  · by_contra! hn
    have hx : weight (q^2+1)+1 ≤ t+t := by omega
    have hpow := Nat.pow_le_pow_right (n:=2) (by decide) hx
    rw [pow_succ, pow_add, ← ht] at hpow
    have hsmall := le_two_pow_weight (q^2+1)
    have hq2 := hq.two_le
    nlinarith [Nat.mul_le_mul_right q hq2]

private theorem total_mono (xs : List ℕ) (h : ∀ x ∈ xs, weight x ≤ weight (x+1)) :
    total xs ≤ total (raised xs) := by
  induction xs with
  | nil => simp [total, raised]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simpa [total, raised] using Nat.add_le_add hx ht

private theorem pointwise_eq (xs : List ℕ) (h : ∀ x ∈ xs, weight x ≤ weight (x+1))
    (ht : total xs = total (raised xs)) : ∀ x ∈ xs, weight x = weight (x+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs : ∀ y ∈ xs, weight y ≤ weight (y+1) := fun y hy => h y (by simp [hy])
    have htail := total_mono xs hs
    have hx := h x (by simp)
    change weight x + total xs = weight (x+1) + total (raised xs) at ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact ih hs (by omega) y hy

def admissible (x : ℕ) : Prop := (x.Prime ∧ x ≠ 2) ∨
    ∃ q t : ℕ, q.Prime ∧ q ≠ 2 ∧ q+1=2^t ∧ x=q^2

/-- Every odd component individually has zero height change, even with
arbitrarily many repeated Mersenne prime squares. -/
theorem simultaneous_zero {a : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, admissible x)
    (hb : (2^a+1)*(raised xs).prod = 2*2^a*xs.prod) :
    weight (2^a+1) = a+1 ∧ ∀ x ∈ xs, weight x = weight (x+1) := by
  have hp : ∀ x ∈ xs, 0 < x := by
    intro x hx
    rcases h x hx with ⟨hp, _⟩ | ⟨q,t,hq,_,_,rfl⟩
    · exact hp.pos
    · exact pow_pos hq.pos _
  have hm : ∀ x ∈ xs, weight x ≤ weight (x+1) := by
    intro x hx
    rcases h x hx with ⟨hp,ho⟩ | ⟨q,t,hq,ho,ht,rfl⟩
    · exact (weight_prime_succ hp ho).le
    · obtain ⟨h₁,h₂⟩ := mersenne_square_lower hq ho ht
      omega
  have htot := total_mono xs hm
  have hbalance := balance_identity xs hp hb
  have heven : a < weight (2^a+1) := defantHeight.even_succ a
  exact ⟨by omega, pointwise_eq xs hm (by omega)⟩

theorem each_square_exact {a q t : ℕ} (xs : List ℕ) (h : ∀ x ∈ xs, admissible x)
    (hb : (2^a+1)*(raised xs).prod = 2*2^a*xs.prod) (hq : q.Prime) (ho : q ≠ 2)
    (ht : q+1=2^t) (hm : q^2 ∈ xs) : weight (q^2+1) = 2*t := by
  rw [← (simultaneous_zero xs h hb).2 _ hm, (mersenne_square_lower hq ho ht).1]

end UnitaryGeneralBalance
