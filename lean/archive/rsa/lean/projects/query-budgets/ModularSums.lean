module

public import WeightedRows
public import Mathlib.Tactic.Ring

public section

namespace Factoring.Query

/-- The equation between two values of a*r+N/r after clearing both unit denominators. -/
theorem quadraticImageFiber {K : Type} [CommRing K] [IsDomain K] (a N r t : K) :
    (a*r^2+N)*t = (a*t^2+N)*r ↔ r=t ∨ a*r*t=N := by
  have h : (a*r^2+N)*t - (a*t^2+N)*r = (r-t)*(a*r*t-N) := by ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two complementary guessed roots require only the modular sum and product. -/
theorem complementaryProduct (M p q R T : ℤ) (s : M ∣ (p+q)-(R+T)) (n : M ∣ R*T-p*q) :
    M ∣ (p-R)*(p-T) := by
  have ident : (p-R)*(p-T) = p*((p+q)-(R+T))+(R*T-p*q) := by ring
  rw [ident]
  exact dvd_add (dvd_mul_of_dvd_right s p) n

/-- A factored quadratic value which is a multiple of M gives one of two gcd bounds. -/
theorem eitherAgreement {M x y T : ℕ} (pos : 0 < M) (wide : T*T ≤ M)
    (divides : M ∣ x*y) : T ≤ Nat.gcd M x ∨ T ≤ Nat.gcd M y := by
  have d := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr divides
  have gx := Nat.gcd_pos_of_pos_left x pos
  have gy := Nat.gcd_pos_of_pos_left y pos
  have large := Nat.le_of_dvd (Nat.mul_pos gx gy) d
  by_contra! bad
  have lt := Nat.mul_lt_mul_of_lt_of_le bad.1 bad.2.le (show 0 < T by omega)
  omega

#print axioms Factoring.Query.quadraticImageFiber
#print axioms Factoring.Query.complementaryProduct
#print axioms Factoring.Query.eitherAgreement
end Factoring.Query
