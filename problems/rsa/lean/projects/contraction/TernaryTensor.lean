module

public import TernaryBlock
public import FactoringAux.Pieces
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An explicit coefficient factorization for every number of octonion blocks. -/

@[expose] public section

namespace Factoring.Three.Block

open Factoring.Aux Finset

abbrev Word (t : ℕ) := Fin t → Pair
def charge (z : Pair) : ℕ := if z.2 = zero then 0 else 1
def weight {t : ℕ} (z : Word t) : ℕ := ∑ s, charge (z s)
def amp {t : ℕ} (a z : Word t) : F := ∏ s, basis (a s) (z s)

theorem basisPolynomial {S : Type*} [CommRing S] (f : F →+* S) (X : S) (a b : Pair) :
    f (rowR a b) + f (rowC a b) * X =
      ∑ z : Pair, f (basis a z * basis b z) * X ^ charge z := by
  rw [← (modeParts a b).1, ← (modeParts a b).2, map_sum, map_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : z.2 = zero <;> simp [charge,h]

theorem tensorPolynomial {S : Type*} [CommRing S] (f : F →+* S) (X : S) {t : ℕ} (a b : Word t) :
    ∏ s, (f (rowR (a s) (b s)) + f (rowC (a s) (b s)) * X) =
      ∑ z : Word t, f (amp a z * amp b z) * X ^ weight z := by
  simp_rw [basisPolynomial f X]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [prod_mul_distrib, ← map_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
  rfl

/-- Full, unrestricted words have an invertible signed Walsh basis. The scalar 2^t is a unit. -/
theorem wordGram {t : ℕ} (a b : Word t) :
    ∑ z : Word t, amp a z * amp b z = if a=b then (2:F)^t else 0 := by
  calc ∑ z : Word t, amp a z * amp b z =
        ∏ s, ∑ h : Pair, basis (a s) h * basis (b s) h := by
          rw [Fintype.prod_sum]
          apply sum_congr rfl
          intro z _
          simp only [amp, prod_mul_distrib]
    _ = _ := by
      simp_rw [basisGram]
      rw [Fintype.prod_ite_zero]
      by_cases he : a=b
      · subst b; simp
      · have hne : ¬∀ s, a s=b s := fun hh => he (funext hh)
        simp [he,hne]

#print axioms tensorPolynomial
#print axioms wordGram

end Factoring.Three.Block
