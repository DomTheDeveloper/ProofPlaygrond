import Budget.Checker
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Prime.Basic

namespace Budget.Checker

structure Direction where
  ell : ℕ
  exponent : ℕ
  u : ℤ
  v : ℤ
  e : ℤ
  r : ℤ
  z : ℤ

def modulus (d : Direction) : ℤ := (d.ell : ℤ)^d.exponent

/-- Two distinct roots modulo the prime, their prime-power sum and product,
and consistency with the CRT polynomial used to build the lattice. -/
def validDirection (N lin const : ℤ) (d : Direction) : Bool :=
  let m := modulus d
  decide (d.ell.Prime ∧ 2<d.ell ∧ 0<d.exponent ∧
    0<d.u ∧ d.u≤8191 ∧ 0<d.v ∧ d.v≤8191 ∧ d.e.natAbs≤8191 ∧
    d.u%2=1 ∧ d.v%2=1 ∧ 4∣d.e ∧
    d.u%d.ell≠0 ∧ d.v%d.ell≠0 ∧ d.r%d.ell≠0 ∧ d.z%d.ell≠0 ∧
    d.r%d.ell≠d.z%d.ell ∧ 0≤d.r ∧ d.r<d.z ∧ d.z<m ∧
    m∣d.u*(d.r+d.z)-d.e ∧ m∣d.u*d.r*d.z+d.v*N ∧
    m∣d.u*lin+d.e ∧ m∣d.u*const+d.v*N)

def fitsPrimePower (p q : ℤ) (d : Direction) := decide (modulus d∣d.u*p-d.v*q-d.e)
def missesPrime (p q : ℤ) (d : Direction) := decide (¬ (d.ell : ℤ)∣d.u*p-d.v*q-d.e)

end Budget.Checker

namespace Budget.Checker

/-- Simple roots distinct modulo the prime stay the only two classes at every depth. -/
theorem split_roots {ell r z x : ℤ} (pr : Prime ell) (h : ℕ) (diff : ¬ell∣r-z) :
    ell^h ∣ (x-r)*(x-z) ↔ ell^h∣x-r ∨ ell^h∣x-z := by
  constructor
  · intro hw
    by_cases a : ell∣x-r
    · have b : ¬ell∣x-z := fun hb => diff (by
        have he := dvd_sub hb a
        convert he using 1 <;> ring)
      exact Or.inl ((pr.irreducible.coprime_iff_not_dvd.mpr b).pow_left.dvd_of_dvd_mul_right hw)
    · exact Or.inr ((pr.irreducible.coprime_iff_not_dvd.mpr a).pow_left.dvd_of_dvd_mul_left hw)
  · intro h₀
    exact h₀.elim (fun a => dvd_mul_of_dvd_left a _) (fun a => dvd_mul_of_dvd_right a _)

end Budget.Checker
