import ProperFactorPredecessors

/-! Two-step bridges for the proper-factor iteration of Kevin L. Schwartz
and Christian N. K. Anderson. Proof and formalization by Dom the Developer. -/
namespace A362684.DyadicBridges
open Finset

private theorem active_identity {a p e y : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hy : 0 < y) (hit : step (2^a*p^e) = y) :
    (y:ℤ) = 2 + ((p:ℤ)-4*(2:ℤ)^a) * ↑(∑ i ∈ range e, p^i) := by
  have hn : 2^a*p^e ≠ 0 := by have := hp.pos; positivity
  simp only [step, hn, ↓reduceIte] at hit
  have H := prime_power_identity a p e hp ho
  dsimp only at H
  rw [← H]
  omega

/-- Eliminating both prime variables except for the square on the left gives
    a necessary integral-square condition for an actual two-step bridge. -/
theorem bridge_square {a b p q z : ℕ} (hp : p.Prime) (hpo : p ≠ 2)
    (hq : q.Prime) (hqo : q ≠ 2) (hz : 0 < z)
    (first : step (2^a*p^2) = 2^b*q) (second : step (2^b*q) = z) :
    (2*(p:ℤ)+1-4*(2:ℤ)^a)^2 =
      (4*(2:ℤ)^a+1)^2 + 16*((2:ℤ)^b)^2 + 4*(2:ℤ)^b*(z-2) - 8 := by
  have h₁ := active_identity hp hpo (by have := hq.pos; positivity) first
  have h₂ := active_identity (a:=b) (e:=1) hq hqo hz (by simpa using second)
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at h₁ h₂
  push_cast at h₁ h₂
  linear_combination -4*h₁ - 4*(2:ℤ)^b*h₂

/-- When v is fixed, two integer factors have product independent of u. -/
theorem fixed_middle (u v z w : ℤ)
    (h : w^2 = (4*u+1)^2 + 16*v^2 + 4*v*(z-2)-8) :
    (w-(4*u+1))*(w+(4*u+1)) = 4*v*(4*v+z-2)-8 := by
  linear_combination h

/-- When u is fixed, the other factorization has odd product for odd z. -/
theorem fixed_outer (u v z w : ℤ)
    (h : w^2 = (4*u+1)^2 + 16*v^2 + 4*v*(z-2)-8) :
    (2*w-(8*v+z-2))*(2*w+(8*v+z-2)) = 4*(4*u+1)^2-32-(z-2)^2 := by
  linear_combination 4*h

theorem cofactor_square (A B p v z : ℤ)
    (h : v*(4*v+z-2) = A*p^2-B*(p+1)+1) :
    (2*A*p-B)^2 = 16*A*v^2 + 4*A*(z-2)*v + B^2 + 4*A*(B-1) := by
  linear_combination -4*A*h

theorem cofactor_discriminant (A B z : ℤ) :
    (4*A*(z-2))^2 - 4*(16*A)*(B^2+4*A*(B-1)) =
    16*A*(A*(z-2)^2 - 4*(B^2+4*A*(B-1))) := by ring

#print axioms cofactor_square
#print axioms cofactor_discriminant
#print axioms bridge_square
#print axioms fixed_middle
#print axioms fixed_outer
end A362684.DyadicBridges
