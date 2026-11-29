module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Sqrt

/-! Specialization to the hidden sum of two distinct primes. The predicate is expressed
    using the sum of the proper divisors, the definition of abundance. -/

public section

namespace Factoring.Convergence
open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

theorem semiprimeSum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    sigma 1 (p*q) = p*q + (p+q) + 1 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne),
      sigmaPrime hp, sigmaPrime hq]
  ring

theorem abundanceOfMultiple {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (co : m.Coprime (p*q)) :
    (m*(p*q) < ∑ d ∈ (m*(p*q)).properDivisors, d) ↔
      2*m*(p*q) < sigma 1 m * (p*q + (p+q) + 1) := by
  have s : sigma 1 (m*(p*q)) = sigma 1 m * (p*q+(p+q)+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime co, semiprimeSum hp hq hne]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at s
  rw [← s, mul_assoc]
  omega

/-- A public pair of inequalities on the multiplier calibrates a single exact
    threshold test. Constructing such a multiplier or deciding abundance is separate. -/
theorem calibratedDirection {p q m t : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (co : m.Coprime (p*q))
    (lo : sigma 1 m * (p*q+t+1) ≤ 2*m*(p*q))
    (hi : 2*m*(p*q) < sigma 1 m * (p*q+t+2)) :
    (m*(p*q) < ∑ d ∈ (m*(p*q)).properDivisors, d) ↔ t < p+q := by
  rw [abundanceOfMultiple hp hq hne co]
  constructor
  · intro abundant
    by_contra! small
    have order := Nat.mul_le_mul_left (sigma 1 m) (show p*q+(p+q)+1 ≤ p*q+t+1 by omega)
    omega
  · intro large
    exact hi.trans_le <| Nat.mul_le_mul_left _ (by omega)

/-- Fixed-length binary search. The second output counts threshold queries. -/
def recoverBits (test : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, low => (low, 0)
  | j+1, low =>
    let mid := low+2^j
    let child := recoverBits test j (if test mid then mid else low)
    (child.1, child.2+1)

theorem recoverBits_spec (test : ℕ → Bool) (s : ℕ) (spec : ∀ t, test t = true ↔ t ≤ s)
    (b low : ℕ) (lo : low ≤ s) (hi : s < low+2^b) : recoverBits test b low = (s,b) := by
  induction b generalizing low with
  | zero =>
    simp only [pow_zero] at hi
    have h : low = s := by omega
    simp [recoverBits,h]
  | succ j ih =>
    have split : 2^(j+1) = 2^j+2^j := by rw [pow_succ]; omega
    rw [split] at hi
    simp only [recoverBits]
    by_cases h : low+2^j ≤ s
    · rw [ite_eq_left ((spec _).mpr h), ih _ h (by omega)]
    · rw [ite_eq_right (fun ht => h ((spec _).mp ht)), ih _ lo (by omega)]

/-- One b-step search on sigma(N) recovers the sum of the two primes. Each comparison
    is at the same base integer N. -/
theorem semiprimeSearch {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (size : p*q < 2^b) (compare : ℕ → Bool)
    (spec : ∀ h, compare h = true ↔ h ≤ sigma 1 (p*q)) :
    recoverBits (fun t => compare (p*q+1+t)) b 0 = (p+q,b) := by
  have sp := semiprimeSum hp hq hne
  have bound : p+q ≤ p*q := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hp.two_le
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hq.two_le
    rw [hi,hj]
    nlinarith only [Nat.zero_le (i*j), Nat.zero_le i, Nat.zero_le j]
  apply recoverBits_spec
  · intro t
    rw [spec,sp]
    omega
  · omega
  · omega

/-- The discriminant of the recovered sum gives the exact gap. -/
theorem gapFromSum {p q : ℕ} (order : p ≤ q) :
    Nat.sqrt ((p+q)^2-4*(p*q)) = q-p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
  have ident : (p+(p+d))^2 = 4*(p*(p+d))+d^2 := by ring
  rw [ident, Nat.add_sub_cancel_left, Nat.sqrt_eq']
  omega

#print axioms Factoring.Convergence.semiprimeSearch
#print axioms Factoring.Convergence.gapFromSum

#print axioms Factoring.Convergence.calibratedDirection
end Factoring.Convergence
