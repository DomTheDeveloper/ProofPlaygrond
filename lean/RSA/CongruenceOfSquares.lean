import Std

/-!
# The congruence-of-squares extraction lemma

This is the single fact every method in the sieve family rests on -- quadratic
sieve, CFRAC, MPQS, SIQS, and the (General / Special) Number Field Sieve all end
the same way: they build `x`, `y` with `x^2 ≡ y^2 (mod N)` and `x ≢ ± y (mod N)`,
and then read off a proper factor as `gcd(x - y, N)`.

`RSA.ToothIdentities.gcd_certificate` already supplies the *algebraic identity*
side over `ℤ`:

    N ∣ x^2 - y^2   ⟺   N ∣ (x - y) * (x + y).

What was missing -- and what this file proves -- is the *extraction* side: that
`N ∤ (x - y)` and `N ∤ (x + y)` force `gcd(x - y, N)` to be a **proper,
nontrivial** divisor of `N` (`1 < gcd < N`). The content is Euclid's lemma: if
`gcd(x - y, N) = 1` then, from `N ∣ (x - y)(x + y)`, `N ∣ (x + y)` -- contradicting
`N ∤ (x + y)`; and `gcd = N` would give `N ∣ (x - y)`, contradicting `N ∤ (x - y)`.

Everything is over `ℕ` with the standard-library `Nat.gcd`, so the proof uses only
Lean core / `Std` (`Nat.gcd_dvd_left/right`, `Nat.le_of_dvd`, `Nat.Coprime` and
`Nat.Coprime.dvd_of_dvd_mul_left`) -- no `Mathlib`, no `sorry`, no `native_decide`,
no added axioms. Over `ℕ` the square-difference identity `(x - y)(x + y) = x·x -
y·y` holds unconditionally (both sides collapse to `0` when `y > x`), so the
product hypothesis below *is* the statement `x^2 ≡ y^2 (mod N)`.

Honest scope: this is the core congruence-of-squares lemma -- the step from a
nontrivial square congruence to a factor. It is NOT a correctness proof of any
particular sieve (that a given method actually *produces* such an `x, y`), and in
particular it is NOT a formalization of the number field sieve. It is the shared
final link those methods assume, made rigorous.
-/

namespace RSA.CongruenceOfSquares

/-- **Extraction engine.** If `N > 1` divides a product `a * b` but divides
neither factor, then `gcd(a, N)` is a proper nontrivial divisor of `N`:
it divides `N`, and `1 < gcd(a, N) < N`. This is exactly the step that turns a
congruence of squares into a factor (take `a = x - y`, `b = x + y`). -/
theorem nontrivial_factor_of_dvd_mul {N a b : Nat}
    (hN : 1 < N) (hdiv : N ∣ a * b) (hna : ¬ N ∣ a) (hnb : ¬ N ∣ b) :
    Nat.gcd a N ∣ N ∧ 1 < Nat.gcd a N ∧ Nat.gcd a N < N := by
  refine ⟨Nat.gcd_dvd_right a N, ?_, ?_⟩
  · -- 1 < gcd a N : rule out 0 and 1
    have hg0 : Nat.gcd a N ≠ 0 := by
      intro h0
      have hd : Nat.gcd a N ∣ N := Nat.gcd_dvd_right a N
      rw [h0] at hd                  -- hd : 0 ∣ N
      obtain ⟨_, hc⟩ := hd           -- hc : N = 0 * _
      rw [Nat.zero_mul] at hc        -- hc : N = 0
      omega
    have hg1 : Nat.gcd a N ≠ 1 := by
      intro h1
      -- gcd a N = 1 means Coprime N a; Euclid then forces N ∣ b
      have cop : Nat.Coprime N a := by
        show Nat.gcd N a = 1
        rw [Nat.gcd_comm]; exact h1
      exact hnb (cop.dvd_of_dvd_mul_left hdiv)
    omega
  · -- gcd a N < N : it is ≤ N (divides N > 0) and ≠ N (else N ∣ a)
    have hdN : Nat.gcd a N ∣ N := Nat.gcd_dvd_right a N
    have hle : Nat.gcd a N ≤ N := Nat.le_of_dvd (by omega) hdN
    have hne : Nat.gcd a N ≠ N := by
      intro heq
      have hda : Nat.gcd a N ∣ a := Nat.gcd_dvd_left a N
      rw [heq] at hda               -- N ∣ a
      exact hna hda
    omega

/-- **Congruence of squares ⇒ a proper factor.** Given `x^2 ≡ y^2 (mod N)` in the
form `N ∣ (x - y)(x + y)` (equivalently `N ∣ x·x - y·y`), with `N` dividing
neither `x - y` nor `x + y`, the value `gcd(x - y, N)` is a proper nontrivial
divisor of `N`. This is the factor every sieve returns. -/
theorem congruence_of_squares {N x y : Nat}
    (hN : 1 < N)
    (hdiv : N ∣ (x - y) * (x + y))
    (hne1 : ¬ N ∣ (x - y)) (hne2 : ¬ N ∣ (x + y)) :
    Nat.gcd (x - y) N ∣ N ∧ 1 < Nat.gcd (x - y) N ∧ Nat.gcd (x - y) N < N :=
  nontrivial_factor_of_dvd_mul hN hdiv hne1 hne2

end RSA.CongruenceOfSquares
