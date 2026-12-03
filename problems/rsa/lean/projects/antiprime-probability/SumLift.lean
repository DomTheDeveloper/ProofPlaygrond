import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.LinearCombination

/-! Integral factor-sum projection, valid for even, odd, and composite moduli. -/
namespace Antiprime.ModularSieve

/-- An integer s is a permissible sum at modulus m precisely when its
discriminant is square modulo 4m. The lifted modulus retains the parity
information needed to divide the two quadratic roots by two. -/
theorem lifted_sum_sieve (m N s : ℤ) :
    (∃ x : ℤ, m ∣ x*(s-x)-N) ↔
      ∃ d : ℤ, 4*m ∣ d^2-(s^2-4*N) := by
  constructor
  · rintro ⟨x,t,ht⟩
    refine ⟨2*x-s,-t,?_⟩
    linear_combination -4*ht
  · rintro ⟨d,t,ht⟩
    have hpar : Even (d^2-s^2) := by
      refine ⟨2*(m*t-N),?_⟩
      linear_combination ht
    have eqParity := Int.even_sub'.mp hpar
    simp only [Int.odd_pow' (by decide : (2:ℕ) ≠ 0)] at eqParity
    obtain ⟨x,hx⟩ := Int.even_add'.mpr eqParity.symm
    have hd : d=2*x-s := by omega
    rw [hd] at ht
    refine ⟨x,-t,?_⟩
    have hscaled : 4*(x*(s-x)-N)=4*(m*(-t)) := by linear_combination -ht
    exact mul_left_cancel₀ (by decide : (4:ℤ)≠0) hscaled

end Antiprime.ModularSieve
