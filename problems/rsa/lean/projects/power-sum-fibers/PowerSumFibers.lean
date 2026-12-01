module

public import Mathlib

public section

/-!
# Power-sum fibers: the integer polynomial identities behind degree saturation

This module machine-checks the symbolic backbone of *What Survives the Product?*
(`problems/rsa/papers/power-sum-fibers`).  For a semiprime `N = p*q` with factor sum
`s = p + q`, the degree-`k` power sum is

  `D_k = p^k + q^k`,

the quantity read off from the `k`-th forced power-sum congruence.  The paper's
"saturation" theorems rest on three identities, asserted there as "integer polynomial
identities".  We prove them over an arbitrary commutative ring in the faithful
two-root form (the roots are the actual prime factors), and then record the 2-adic
valuation-doubling consequence that drives *Saturation at two*.

Everything here is a `ring` identity plus one divisibility step; the file depends only
on the standard axioms.
-/

namespace RSA.PowerSumFibers

variable {R : Type*} [CommRing R]

/-- The degree-`k` power sum `p^k + q^k` of the two factors.  In the paper's notation
this is `D_k(s, N)` with `s = p + q` and `N = p*q`. -/
def powerSum (p q : R) (k : ℕ) : R := p ^ k + q ^ k

/-- The forced value `C_k = 1 + N^k` that `D_k` is tested against. -/
def forced (p q : R) (k : ℕ) : R := 1 + (p * q) ^ k

@[simp] theorem powerSum_zero (p q : R) : powerSum p q 0 = 2 := by
  simp [powerSum]; ring

@[simp] theorem powerSum_one (p q : R) : powerSum p q 1 = p + q := by
  simp [powerSum]

/-- **Newton's recurrence.** `D_{k+2} = s * D_{k+1} - N * D_k` with `s = p+q`, `N = p*q`.
This is the recurrence the power-sum test is evaluated by. -/
theorem powerSum_rec (p q : R) (k : ℕ) :
    powerSum p q (k + 2) = (p + q) * powerSum p q (k + 1) - (p * q) * powerSum p q k := by
  simp only [powerSum, pow_succ]
  ring

/-- **Doubling.** `D_{2k} = D_k^2 - 2 * N^k`.  Reading `D_k` and `N^k` recovers `D_{2k}`. -/
theorem powerSum_double (p q : R) (k : ℕ) :
    powerSum p q (2 * k) = powerSum p q k ^ 2 - 2 * (p * q) ^ k := by
  simp only [powerSum, two_mul, pow_add, mul_pow]
  ring

/-- **The fiber factorization.** With `C_k = 1 + N^k` and `F_k = D_k - C_k`,
`F_{2k} = F_k * (D_k + C_k)`.  This is the "integer polynomial identity" of the paper's
*Saturation at two*: the degree-`2k` deviation factors through the degree-`k` deviation. -/
theorem forced_double (p q : R) (k : ℕ) :
    powerSum p q (2 * k) - forced p q (2 * k)
      = (powerSum p q k - forced p q k) * (powerSum p q k + forced p q k) := by
  simp only [powerSum, forced, two_mul, pow_add, mul_pow]
  ring

/-- **Composition / multiplicativity.** `D_{u*v}(s, N) = D_v(D_u(s, N), N^u)`.
The degree-`u*v` power sum is the degree-`v` power sum of the pair `(p^u, q^u)`, whose
own sum and product are `D_u(s, N)` and `N^u`.  This is the engine of saturation at an
odd prime: every degree test is a lift of degrees `1` and `ℓ-1`. -/
theorem powerSum_comp (p q : R) (u v : ℕ) :
    powerSum p q (u * v) = powerSum (p ^ u) (q ^ u) v := by
  simp only [powerSum, ← pow_mul]

/-- The arguments of the composition really are `D_u` and `N^u`. -/
theorem powerSum_comp_args (p q : R) (u : ℕ) :
    powerSum (p ^ u) (q ^ u) 1 = powerSum p q u ∧ (p ^ u) * (q ^ u) = (p * q) ^ u := by
  refine ⟨by simp [powerSum], ?_⟩
  rw [mul_pow]

end RSA.PowerSumFibers

/-!
## The 2-adic consequence: doubling increases the guaranteed valuation by two

Over `ℤ`, the fiber factorization turns the paper's informal "doubling increases the
guaranteed valuation by two" into a checked divisibility statement.  When the degree-`k`
deviation `F_k` is divisible by `2^a` and the companion factor `D_k + C_k` is divisible
by `4` (the paper's `D_j + C_j ≡ 4 (mod 8)` for even `j`), the degree-`2k` deviation
`F_{2k}` is divisible by `2^{a+2}`.
-/

namespace RSA.PowerSumFibers

/-- **Valuation doubling.** If `2^a ∣ F_k` and `4 ∣ (D_k + C_k)`, then `2^{a+2} ∣ F_{2k}`. -/
theorem valuation_doubles (p q : ℤ) (k a : ℕ)
    (hF : (2 : ℤ) ^ a ∣ (powerSum p q k - forced p q k))
    (hC : (4 : ℤ) ∣ (powerSum p q k + forced p q k)) :
    (2 : ℤ) ^ (a + 2) ∣ (powerSum p q (2 * k) - forced p q (2 * k)) := by
  have hmul : (2 : ℤ) ^ a * 4 ∣
      (powerSum p q k - forced p q k) * (powerSum p q k + forced p q k) :=
    mul_dvd_mul hF hC
  rw [forced_double]
  have h4 : (2 : ℤ) ^ (a + 2) = 2 ^ a * 4 := by
    rw [pow_add]; norm_num
  rw [h4]
  exact hmul

/-- **Iterated valuation growth (Saturation at two).** If `2^a ∣ F_k` and the companion
factor `D_{2^i k} + C_{2^i k}` is divisible by `4` at every level `i < m`, then
`2^{a + 2m} ∣ F_{2^m k}`.  Each doubling adds two to the guaranteed valuation, so the whole
family of degree-`2^m k` tests at two is fixed by the tests up to level `m`. -/
theorem valuation_iterated (p q : ℤ) (k a : ℕ) :
    ∀ m : ℕ, (2 : ℤ) ^ a ∣ (powerSum p q k - forced p q k) →
      (∀ i, i < m → (4 : ℤ) ∣ (powerSum p q (2 ^ i * k) + forced p q (2 ^ i * k))) →
      (2 : ℤ) ^ (a + 2 * m) ∣ (powerSum p q (2 ^ m * k) - forced p q (2 ^ m * k)) := by
  intro m
  induction m with
  | zero => intro hF _; simpa using hF
  | succ n ih =>
    intro hF hC
    have hstep := ih hF (fun i hi => hC i (by omega))
    have hcomp : (4 : ℤ) ∣ (powerSum p q (2 ^ n * k) + forced p q (2 ^ n * k)) :=
      hC n (by omega)
    have key := valuation_doubles p q (2 ^ n * k) (a + 2 * n) hstep hcomp
    have he : 2 ^ (n + 1) * k = 2 * (2 ^ n * k) := by
      rw [pow_succ]; ring
    have ha : a + 2 * (n + 1) = a + 2 * n + 2 := by ring
    rw [he, ha]
    exact key

end RSA.PowerSumFibers

end
