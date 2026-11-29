module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace Factoring.Three.Tradeoff

open Finset

/-- For constant positive pointwise product D, the product of the two sums
is at least D times the square of the support size. All quantities are natural. -/
theorem supportBound {α : Type*} (s : Finset α) (D : ℕ) (hD : 0 < D)
    (u v : α → ℕ) (hp : ∀ i ∈ s, u i * v i = D) :
    D * s.card^2 ≤ (∑ i ∈ s, u i) * ∑ i ∈ s, v i := by
  have hpoint : ∀ i ∈ s, D^2 ≤ (D*u i)*v i := by
    intro i hi
    rw [mul_assoc,hp i hi,pow_two]
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun _ => D)
    (f := fun i => D*u i) (g := v) s (fun i _ => Nat.zero_le _) (fun i _ => Nat.zero_le _) hpoint
  rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum] at hc
  apply Nat.le_of_mul_le_mul_left _ hD
  calc D * (D * s.card^2) = (s.card*D)^2 := by ring
    _ ≤ (D*(∑ i ∈ s, u i)) * ∑ i ∈ s, v i := hc
    _ = _ := by ring

def rowDim (t w : ℕ) : ℕ := 8^t * 7^w
def colDim (t w : ℕ) : ℕ := 8^t * 7^(t-w)

theorem gradeProduct {t w : ℕ} (hw : w ≤ t) : rowDim t w * colDim t w = 448^t := by
  have hsum : w + (t-w) = t := by omega
  calc rowDim t w * colDim t w = (8*8)^t * (7^w * 7^(t-w)) := by
         unfold rowDim colDim
         rw [mul_pow]
         ring
    _ = 64^t * 7^t := by rw [← pow_add,hsum]
    _ = 448^t := by rw [← mul_pow]; norm_num

/-- Apply the bound to all grades present in one linear combination of crossing terms. -/
theorem rankProduct {α : Type*} (t : ℕ) (s : Finset α) (w : α → ℕ) (hw : ∀ i ∈ s, w i ≤ t) :
    448^t*s.card^2 ≤ (∑ i ∈ s, rowDim t (w i)) * ∑ i ∈ s, colDim t (w i) :=
  supportBound s (448^t) (Nat.pow_pos (by decide)) _ _ (fun i hi => gradeProduct (hw i hi))

/-- The identity supplying the sharp cubic prefactor when converting the three-quarter
exponential envelope to a family of kth-root bounds. Substitute a = 9k/4. -/
theorem quarticIdentity {R : Type*} [CommRing R] (x a : R) :
    3*x^4-4*a*x^3+a^4 = (x-a)^2*(3*x^2+2*a*x+a^2) := by ring

#print axioms supportBound
#print axioms rankProduct
#print axioms quarticIdentity

end Factoring.Three.Tradeoff
