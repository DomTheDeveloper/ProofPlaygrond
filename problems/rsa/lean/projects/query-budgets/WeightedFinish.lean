module

public import WindowBudget
public import WeightedRows

public section

namespace Factoring.Query

/-- The deliberately conservative integral length estimate implied by the standard
    LLL first-vector inequality is already enough to force vanishing. -/
theorem shortEnough (b s u a h : ℕ) (hb : 0<b) (hs : 0<s) (hu : u≤b) (ha : a≤s)
    (dim : 2 < b+s) (cap : h+3 ≤ u^2/b+credit s a)
    (N M p A X norm : ℕ) (nb : N≤2^b) (ms : M≤2^s) (pl : 2^u≤p) (al : 2^a≤A) (xx : X≤2^h) :
    let d := b+s
    let t := d*u/b
    let v := d*a/s
    norm^(4*d) ≤ 2^(3*d^2)*N^(2*t*(t+1))*M^(2*v*(v+1))*X^(2*d^2) →
    norm < p^t*A^v := by
  let d := b+s
  let t := d*u/b
  let v := d*a/s
  change (norm^(4*d) ≤ 2^(3*d^2)*N^(2*t*(t+1))*M^(2*v*(v+1))*X^(2*d^2)) → norm < p^t*A^v
  intro bound
  let E := 3*d^2 + b*(2*t*(t+1)) + s*(2*v*(v+1)) + h*(2*d^2)
  have budget := latticeMargin b s u a h hb hs hu ha dim cap
  change 3*d^2+2*h*d^2+2*(b*t*(t+1)+s*v*(v+1)) < 4*d*(t*u+v*a) at budget
  have eb : E < 4*d*(t*u+v*a) := by dsimp [E]; nlinarith only [budget]
  have left : norm^(4*d) ≤ 2^E := by
    calc _ ≤ _ := bound
         _ ≤ 2^(3*d^2)*(2^b)^(2*t*(t+1))*(2^s)^(2*v*(v+1))*(2^h)^(2*d^2) :=
           Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nb _))
             (Nat.pow_le_pow_left ms _)) (Nat.pow_le_pow_left xx _)
         _ = _ := by dsimp [E]; simp only [pow_add, pow_mul]
  have right : 2^(4*d*(t*u+v*a)) ≤ (p^t*A^v)^(4*d) := by
    have key : 2^(4*d*(t*u+v*a)) = ((2^u)^t*(2^a)^v)^(4*d) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      ring
    rw [key]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left pl _) (Nat.pow_le_pow_left al _)) _
  have strict := lt_of_le_of_lt left (Nat.pow_lt_pow_right (by decide : 1 < 2) eb)
  by_contra! bad
  have reverse := Nat.pow_le_pow_left bad (4*d)
  omega

theorem evalBound (coeff : ℕ → ℤ) (d X : ℕ) (x : ℤ) (hx : x.natAbs ≤ X) :
    (∑ j ∈ Finset.range d, coeff j * x^j).natAbs ≤
      ∑ j ∈ Finset.range d, (coeff j).natAbs*X^j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add ih
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)

#print axioms Factoring.Query.shortEnough
#print axioms Factoring.Query.evalBound
end Factoring.Query
