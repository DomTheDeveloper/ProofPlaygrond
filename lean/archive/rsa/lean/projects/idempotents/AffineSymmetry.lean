import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace IdempotentFactoring

/-- A CRT choice of roots acts by independent reflections on primary components. -/
theorem affine_identity {R : Type*} [CommRing R] (e x : R) (he : e*e=e) :
    ((1-2*e)*x+e)*((1-2*e)*x+e-1) = x*(x-1) := by
  calc
    _ = x*(x-1) + (e*e-e)*(2*x-1)^2 := by ring
    _ = x*(x-1) := by rw [he,sub_self,zero_mul,add_zero]

/-- Comparing the three coefficients in the polynomial identity f(uX+v)=f(X). -/
theorem affine_coefficients {R : Type*} [CommRing R] (u v : R) (h2 : u*u=1)
    (h1 : u*(2*v-1) = -1) (h0 : v*(v-1)=0) : u = 1-2*v ∧ v*v=v := by
  have e := congrArg (fun a : R => u*a) h1
  change u*(u*(2*v-1)) = u*(-1) at e
  rw [← mul_assoc,h2,one_mul,mul_neg_one] at e
  constructor
  · calc
      u = -(-u) := (neg_neg u).symm
      _ = -(2*v-1) := by rw [e]
      _ = 1-2*v := neg_sub _ _
  · simpa [mul_sub,sub_eq_zero] using h0

#print axioms affine_identity
#print axioms affine_coefficients

end IdempotentFactoring
