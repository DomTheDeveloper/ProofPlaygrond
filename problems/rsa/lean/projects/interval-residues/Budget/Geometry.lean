import Budget.Boundary
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Group.Unbundled.Int

namespace Budget

/-- Compute the reflection factors for all h from 1 up to the input bit length. -/
def rangeMod (N start : ℕ) : ℕ → ℕ
  | 0 => 1 % N
  | k+1 => (rangeMod N start k * (start+k+1)) % N

theorem rangeMod_spec (N a k : ℕ) : rangeMod N a k=(a+1).ascFactorial k % N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMod,ih,Nat.ascFactorial_succ,Nat.mod_mul_mod]
    congr 1
    rw [Nat.mul_comm]
    congr 1
    omega

def reflectionBatch (N : ℕ) :=
  Nat.gcd N (rangeMod N (N.sqrt+(2*N).sqrt+1) (N.log2+1))

/-- A unimodular rational-approximation certificate excludes every small denominator at once.
    The certificate itself may be found by continued fractions or any other means. -/
theorem exclude_directions {p q a₀ b₀ B E : ℤ} (hp : 0<p) (large : B<b₀)
    (bez : IsCoprime b₀ a₀) (bound : b₀*E+B*|a₀*p-b₀*q|<p)
    (a b : ℤ) (bp : 0<b) (small : b≤B) :
    E < |a*p-b*q| := by
  by_contra! close
  have b₀p : 0<b₀ := by omega
  let d := a*b₀-b*a₀
  have eqn : d*p=b₀*(a*p-b*q)-b*(a₀*p-b₀*q) := by dsimp [d]; ring
  have norm : |d*p|<p := by
    rw [eqn]
    apply lt_of_le_of_lt (abs_sub ..)
    rw [abs_mul,abs_mul,abs_of_pos b₀p,abs_of_pos bp]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left close b₀p.le)
      (mul_le_mul_of_nonneg_right small (abs_nonneg _))) bound
  have zero := Int.eq_zero_of_abs_lt_dvd (dvd_mul_left p d) norm
  have dz : d=0 := (mul_eq_zero.mp zero).resolve_right hp.ne'
  have eqn₂ : b*a₀=a*b₀ := by dsimp [d] at dz; omega
  have bz : b₀∣b := bez.dvd_of_dvd_mul_right (eqn₂ ▸ dvd_mul_left b₀ a)
  exact (by omega : ¬b₀≤b) (Int.le_of_dvd bp bz)

end Budget
