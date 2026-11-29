module

public import AbundanceDirection


public section

namespace Factoring.Query
open ArithmeticFunction
open Factoring.Convergence


/-- On the lower half of the hyperbola, each factor comparison is a sum threshold. -/
theorem lowerFactorCrossing {p q x : ℕ} (order : p < q) (lower : x*x < p*q) :
    p ≤ x ↔ p*q+x*x ≤ x*(p+q) := by
  have xq : x < q := by
    by_contra! h
    have h1 := Nat.mul_le_mul (le_trans order.le h) h
    omega
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le xq.le
    rw [hj,hi]
    nlinarith only [Nat.zero_le (i*j)]
  · intro rhs
    by_contra! hx
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ p by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ q by omega)
    rw [hi,hj] at rhs
    nlinarith only [rhs, Nat.zero_le (i*j), Nat.zero_le i, Nat.zero_le j]

/-- The at-most comparison uses only N, the test point, and a divisor-sum comparison. -/
def factorAtMost (N x : ℕ) (cmp : ℕ → Bool) : Bool :=
  if N ≤ x*x then true else if x=0 then false else cmp (N+1+((N+x*x-1)/x+1))

theorem factorAtMost_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p < q)
    (cmp : ℕ → Bool) (oracle : ∀ t, cmp t = true ↔ t ≤ sigma 1 (p*q)) (x : ℕ) :
    factorAtMost (p*q) x cmp = true ↔ p ≤ x := by
  unfold factorAtMost
  split
  next h =>
    simp only [true_iff]
    by_contra! hsmall
    have := Nat.mul_lt_mul_of_lt_of_le hsmall (le_trans hsmall.le ord.le) hq.pos
    omega
  next h =>
    split
    next zero => subst x; simp [hp.ne_zero]
    next nz =>
      rw [oracle, semiprimeSum hp hq ord.ne, lowerFactorCrossing ord (by omega)]
      have eq : (p*q+x*x-1)/x < p+q ↔ p*q+x*x-1 < (p+q)*x := Nat.div_lt_iff_lt_mul (by omega)
      have pos : 0 < p*q := Nat.mul_pos hp.pos hq.pos
      rw [Nat.mul_comm (p+q) x] at eq
      omega

/-- For a zero-based rank r, logarithmic queries recover the bucket holding it.
    A monotone, boundary-indexed endpoint test supplies the comparison at t*batch. -/
theorem locateBucket (rank batch Q : ℕ) (batchPos : 0 < batch) (valid : rank < 2^Q*batch)
    (cmp : ℕ → Bool) (spec : ∀ t, cmp t = true ↔ t*batch ≤ rank) :
    recoverBits cmp Q 0 = (rank/batch,Q) ∧
    (rank/batch)*batch ≤ rank ∧ rank < (rank/batch+1)*batch := by
  constructor
  · apply recoverBits_spec
    · intro t
      rw [spec, Nat.le_div_iff_mul_le batchPos]
    · exact Nat.zero_le _
    · simpa using (Nat.div_lt_iff_lt_mul batchPos).2 valid
  · exact ⟨Nat.div_mul_le_self _ _, by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ rank batchPos⟩

#print axioms Factoring.Query.factorAtMost_spec
#print axioms Factoring.Query.locateBucket
end Factoring.Query
