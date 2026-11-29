import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Bridge

/-- A simple quadratic direction has exactly the two indicated linear branches.
    For a positive exponent and a leading coefficient that is a unit, each branch specifies
    one residue modulo the full prime power. -/
theorem simple_branches {ell p q u v e : ℤ} (hel : Prime ell) (j : ℕ)
    (ha : ell^j ∣ u*p-v*q-e) (hd : ¬ell ∣ 2*u*p-e) (x : ℤ) :
    ell^j ∣ u*x^2-e*x-v*(p*q) ↔ ell^j ∣ x-p ∨ ell^j ∣ u*x+u*p-e := by
  let f := u*x^2-e*x-v*(p*q)
  let a := x-p
  let b := u*x+u*p-e
  have hdiff : f-a*b = p*(u*p-v*q-e) := by dsimp [f,a,b]; ring
  have h0 : ell^j ∣ f-a*b := hdiff ▸ dvd_mul_of_dvd_right ha p
  change ell^j ∣ f ↔ ell^j ∣ a ∨ ell^j ∣ b
  constructor
  · intro hf
    have hab : ell^j ∣ a*b := by
      have he : a*b=f-(f-a*b) := by ring
      rw [he]; exact dvd_sub hf h0
    by_cases hA : ell ∣ a
    · have hB : ¬ell ∣ b := by
        intro hb
        apply hd
        have h₁ := dvd_sub hb (dvd_mul_of_dvd_right hA u)
        convert h₁ using 1
        dsimp [b,a]; ring
      have hcop : IsCoprime (ell^j) b := (hel.irreducible.coprime_iff_not_dvd.mpr hB).pow_left
      exact Or.inl (hcop.dvd_of_dvd_mul_right hab)
    · have hcop : IsCoprime (ell^j) a := (hel.irreducible.coprime_iff_not_dvd.mpr hA).pow_left
      exact Or.inr (hcop.dvd_of_dvd_mul_left hab)
  · intro hh
    have hab : ell^j ∣ a*b := hh.elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)
    have he : f=f-a*b+a*b := by ring
    rw [he]; exact dvd_add h0 hab

end Bridge
