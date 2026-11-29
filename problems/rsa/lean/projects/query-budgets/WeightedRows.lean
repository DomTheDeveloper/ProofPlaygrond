module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Factoring.Query

/-- Row j evaluated at the candidate point. The two multipliers are independent. -/
def rowValue (N M w : ℤ) (t v j : ℕ) : ℤ := N^(t-j)*M^(v-j)*w^j

private theorem oneDivides {D B w : ℤ} (base : D ∣ B) (atRoot : D ∣ w) (t j : ℕ) :
    D^t ∣ B^(t-j)*w^j := by
  have hd : D^((t-j)+j) ∣ B^(t-j)*w^j := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd base _) (pow_dvd_pow_of_dvd atRoot _)
  exact (pow_dvd_pow D (by omega : t ≤ (t-j)+j)).trans hd

theorem rowMultiple {N M p A w : ℤ} (co : IsCoprime p A)
    (pn : p ∣ N) (pw : p ∣ w) (am : A ∣ M) (aw : A ∣ w) (t v j : ℕ) :
    p^t*A^v ∣ rowValue N M w t v j := by
  apply co.pow.mul_dvd
  · have h := dvd_mul_of_dvd_left (oneDivides pn pw t j) (M^(v-j))
    simpa [rowValue,mul_assoc,mul_left_comm,mul_comm] using h
  · have h := dvd_mul_of_dvd_right (oneDivides am aw v j) (N^(t-j))
    simpa [rowValue,mul_assoc,mul_left_comm,mul_comm] using h

/-- The integer evaluation of any short enough linear combination must vanish. -/
theorem shortCombinationVanishes {N M p A w : ℤ} (co : IsCoprime p A)
    (pn : p ∣ N) (pw : p ∣ w) (am : A ∣ M) (aw : A ∣ w)
    (t v d : ℕ) (z : ℕ → ℤ)
    (short : (∑ j ∈ Finset.range d, z j*rowValue N M w t v j).natAbs < (p^t*A^v).natAbs) :
    ∑ j ∈ Finset.range d, z j*rowValue N M w t v j = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ short
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (rowMultiple co pn pw am aw t v j) _

/-- Twice the exponent contributed by one modulus to the triangular determinant. -/
theorem triangularWeight (d t : ℕ) (leDim : t ≤ d) :
    2*(∑ j ∈ Finset.range d, (t-j)) = t*(t+1) := by
  have base : ∀ n : ℕ, 2*(∑ j ∈ Finset.range n, (n-j)) = n*(n+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      nlinarith only [ih]
  induction d, leDim using Nat.le_induction with
  | base => exact base t
  | succ d h ih =>
    rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le h, Nat.add_zero, ih]

#print axioms Factoring.Query.rowMultiple
#print axioms Factoring.Query.shortCombinationVanishes
#print axioms Factoring.Query.triangularWeight
end Factoring.Query
