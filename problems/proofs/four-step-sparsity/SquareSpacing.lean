import Std

/-! Quadratic root spacing for the A362684 counting argument.
    Proof and formalization by Dom the Developer. -/
namespace SquareSpacing

/-- Choose the least root b.  For every other root r, the modulus divides
    (r-b)(r+b).  Splitting off its gcd with r-b gives two divisibilities. -/
theorem split_root {a b r : Nat} (ha : 0 < a)
    (h : a ∣ (r - b) * (r + b)) :
    a.gcd (r-b) ∣ r-b ∧ a / a.gcd (r-b) ∣ r+b := by
  let d := a.gcd (r-b)
  have hd : d ∣ a := Nat.gcd_dvd_left _ _
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  have hprod : a ∣ d * (r+b) := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  have heq : d * (a / d) = a := Nat.mul_div_cancel' hd
  exact ⟨Nat.gcd_dvd_right _ _, Nat.dvd_of_mul_dvd_mul_left hpos (by rw [heq]; exact hprod)⟩

private theorem difference {a B b r : Nat} (le : b ≤ r)
    (base : a ∣ b*b+B) (root : a ∣ r*r+B) : a ∣ (r-b)*(r+b) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le le
  have h := Nat.dvd_sub root base
  have id : (b+t)*(b+t)+B-(b*b+B) = (b+t-b)*(b+t+b) := by
    simp only [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm b t]
    omega
  rwa [id] at h

/-- Both factors of the modulus divide every gap in the same gcd class. -/
theorem gap_factors {a B b u v d : Nat} (ha : 0 < a) (hb : b ≤ u) (huv : u < v)
    (base : a ∣ b*b+B) (first : a ∣ u*u+B) (second : a ∣ v*v+B)
    (h₁ : a.gcd (u-b) = d) (h₂ : a.gcd (v-b) = d) : d ∣ v-u ∧ a/d ∣ v-u := by
  obtain ⟨du, eu⟩ := split_root ha (difference hb base first)
  obtain ⟨dv, ev⟩ := split_root ha (difference (by omega) base second)
  rw [h₁] at du eu
  rw [h₂] at dv ev
  constructor
  · simpa only [show v-b-(u-b) = v-u by omega] using Nat.dvd_sub dv du
  · simpa only [show v+b-(u+b) = v-u by omega] using Nat.dvd_sub ev eu

/-- If k+1 roots of one class are listed in increasing order up to R, the
    k gaps give the integer packing inequality k²*a ≤ R². -/
theorem affine_packing {a B b k R : Nat} (ha : 0 < a) (f : Nat → Nat)
    (base : a ∣ b*b+B) (start : b ≤ f 0) (last : f k ≤ R)
    (root : ∀ i, i ≤ k → a ∣ f i * f i+B)
    (step : ∀ i, i < k → f i < f (i+1))
    (class_eq : ∀ i, i ≤ k → a.gcd (f i-b) = a.gcd (f 0-b)) :
    (k*k)*a ≤ R*R := by
  let d := a.gcd (f 0-b)
  let e := a/d
  let w := max d e
  have factor : d*e = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have pack : ∀ i, i ≤ k → b + i*w ≤ f i := by
    intro i
    induction i with
    | zero => simp [start]
    | succ i ih =>
      intro hi
      have hi' : i < k := by omega
      have prev := ih (by omega)
      have inc := step i hi'
      have lo : b ≤ f i := by omega
      obtain ⟨dd, ed⟩ := gap_factors ha lo inc base (root i (by omega))
        (root (i+1) hi) (class_eq i (by omega)) (class_eq (i+1) hi)
      have wg : w ≤ f (i+1)-f i := Nat.max_le.mpr
        ⟨Nat.le_of_dvd (by omega) dd, Nat.le_of_dvd (by omega) ed⟩
      rw [Nat.succ_mul]
      omega
  have p := pack k (Nat.le_refl _)
  have bound : k*w ≤ R := by omega
  calc
    (k*k)*a = (k*k)*(d*e) := by rw [factor]
    _ ≤ (k*k)*(w*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    _ = (k*w)*(k*w) := by ac_rfl
    _ ≤ R*R := Nat.mul_le_mul bound bound

#print axioms affine_packing
end SquareSpacing
