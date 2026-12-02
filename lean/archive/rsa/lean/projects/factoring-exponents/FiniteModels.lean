import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace SemiprimeModels
open Finset

/-- First-moment readout from digit marginals. Each row represents a divisor
by its weighted digits. The same identity underlies reverse-mode extraction. -/
theorem digitMoment (S I : Finset ℕ) (a : ℕ → ℕ → ℕ) :
    (∑ i ∈ I, 2^i*(∑ d ∈ S, a d i)) = ∑ d ∈ S, ∑ i ∈ I, 2^i*a d i := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem convolutionCap (I : Finset ℕ) (a b : ℕ → ℕ) (n : ℕ)
    (ha : ∀ j ∈ I, a j ≤ n) (hb : ∀ j ∈ I, b j ≤ n) :
    ∑ j ∈ I, a j*b j ≤ I.card*n^2 := by
  calc _ ≤ ∑ _j ∈ I, n*n := sum_le_sum (fun j hj => Nat.mul_le_mul (ha j hj) (hb j hj))
       _ = _ := by simp [pow_two]

theorem squareStep (x k n : ℤ) :
    (x+2)^2-4*k*n=(x^2-4*k*n)+4*x+4 := by ring

def prothCertificate (n k e a : ℕ) : Prop :=
  0<k ∧ k%2=1 ∧ k<2^e ∧ n=k*2^e+1 ∧ a^((n-1)/2)%n=n-1

/-- Lagrange evaluation on the distinct rational nodes from zero through m.
Composite modular arithmetic separately checks invertibility. -/
noncomputable def interpolation (m : ℕ) (x : ℚ) (sample : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (m+1), sample j * ∏ i ∈ (range (m+1)).erase j, (x-i)/(j-i : ℚ)

def layerRank (t i : ℕ) := t.choose i*8^t*7^i
def eigenvalue (t i j : ℕ) : ℤ := if j>i then 0 else
  (2:ℤ)^j*(Nat.choose (t-j) (i-j):ℤ)*8^(t-i)*(-6)^(i-j)

theorem layerProduct {t i : ℕ} (hi : i≤t) :
    layerRank t i*layerRank t (t-i)=448^t*(t.choose i)^2 := by
  have h : 7^i*7^(t-i)=(7:ℕ)^t := by rw [← pow_add]; congr 1; omega
  unfold layerRank
  rw [Nat.choose_symm hi]
  calc _ = (8^t*8^t)*(7^i*7^(t-i))*(t.choose i)^2 := by ring
       _ = _ := by rw [h, ← mul_pow, ← mul_pow]; norm_num

theorem grid2048 : 292+987=1279 ∧ 987*513=506331 ∧
    549*513=281637 ∧ 493*513=252909 ∧ 8*48^4*6=254803968 := by decide

theorem cubicEnvelope (z a : ℝ) (hz : 0 ≤ z) (ha : 0 ≤ a) :
    3*a^2*z-z^3 ≤ 2*a^3 := by
  nlinarith [mul_nonneg (sq_nonneg (z-a)) (show 0 ≤ z+2*a by linarith)]

/-- At a stationary point x of the expected bound f(x)-x/k, set y=log x.
The logarithmic derivative yields the hypothesis with v=f(x). -/
theorem stationaryValue {v x k y : ℝ} (hk : 0<k) (hy : 0<y)
    (stationary : k*v*(y+2)=3*x*y) :
    v-x/k=(x/k)*(2*(y-1)/(y+2)) := by
  field_simp [ne_of_gt hk, ne_of_gt (show 0<y+2 by linarith)]
  nlinarith

/-- Uniform interval sweep: after raising an interval-length covering bound
to the fourth power, N is at most a constant times J²H³. -/
theorem sweepBarrier {N c H J : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (covered : N ≤ c*J^2*H^3) : N ≤ c*(H*J)^3 := by
  apply le_trans covered
  have h := mul_nonneg (mul_nonneg (mul_nonneg hc (sq_nonneg J)) (pow_nonneg hH 3)) (sub_nonneg.mpr hJ)
  nlinarith only [h]

theorem straightBatchBarrier {R G m N L B : ℝ} (hG : 0≤G) (hm : 0≤m)
    (hL : 0≤L) (hB : 0≤B) (work : R*G^2*m^2=N)
    (h : R≤L ∨ R*G≤L^2) (l : L≤B) (g : G≤B) (m' : m≤B) : N≤B^5 := by
  have g2 := pow_le_pow_left₀ hG g 2
  have m2 := pow_le_pow_left₀ hm m' 2
  rcases h with a|a
  · have t := mul_le_mul (mul_le_mul (a.trans l) g2 (sq_nonneg G) hB) m2
        (sq_nonneg m) (mul_nonneg hB (sq_nonneg B))
    nlinarith only [t,work]
  · have t := mul_le_mul (mul_le_mul (a.trans (pow_le_pow_left₀ hL l 2)) g hG (sq_nonneg B)) m2
        (sq_nonneg m) (mul_nonneg (sq_nonneg B) hB)
    nlinarith only [t,work]

/-- All dyadic input budgets, for a stated positive scale. -/
noncomputable def mixedCells (U : ℝ) (s t : ℕ) := 1+U/(2:ℝ)^(s+t)
noncomputable def gridLeading (rho beta c : ℝ) := beta/12+c*(rho-beta/6)
theorem gridLeadingSlope (rho beta c : ℝ) :
    gridLeading rho beta c=c*rho+beta*(1-2*c)/12 := by unfold gridLeading; ring

end SemiprimeModels
