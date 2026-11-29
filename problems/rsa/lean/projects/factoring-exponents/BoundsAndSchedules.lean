import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace SemiprimeSchedules
open Finset

/-- The polynomial recovered by Lagrange interpolation at distinct nodes.
Over a nonfield, the executable checks node differences for invertibility. -/
theorem interpolateAt {F : Type*} [Field F] {s : Finset ℕ} {v : ℕ → F}
    {f : Polynomial F} (distinct : Set.InjOn v s) (deg : f.degree < s.card) (x : F) :
    f.eval x = (Lagrange.interpolate s v (fun i => f.eval (v i))).eval x :=
  congrArg (Polynomial.eval x) (Lagrange.eq_interpolate distinct deg)

/-- Piecewise rank selection reads row a in decreasing b. -/
def selectColumn (a Q preceding rank : ℕ) := min a Q - (rank-preceding-1)
def localRank (a b Q preceding : ℕ) := preceding+(min a Q-b)+1
theorem selectRank (a b Q preceding : ℕ) (hb : b≤min a Q) :
    selectColumn a Q preceding (localRank a b Q preceding)=b := by
  unfold selectColumn localRank
  omega

/-- Inputs with unequal hidden multiplicities are already separated after
whole copies of pq are removed. Express the remaining cofactor as p*r. -/
theorem valuationSplit {p q r : ℕ} (hr : q.Coprime r) :
    Nat.gcd (p*q) (p*r)=p := by rw [Nat.gcd_mul_left]; simp [hr.gcd_eq_one]

theorem directPowering (r : ℝ) (hr : 0<r) (theta : ℝ) :
    r*(1/(4*r))=1/4 ∧ r*(theta*(1-theta)/r)=theta*(1-theta) := by
  constructor <;> field_simp

/-- Fourth-power schedule in the read-k grouping argument. -/
def readGrid (K : ℕ) := 8*K^4*Nat.clog 2 K
noncomputable def gridGamma (base : ℝ) := Real.log (12/11)/Real.log base
noncomputable def crossingRho := Real.log 1792/(12*Real.log 2)
def labelUpdate (K i : ℕ) := i*(K-1-i)+K-1
def states (K i L : ℕ) := 2^(i*(K-i)*L)
theorem gridCounts : readGrid 48=254803968 ∧ states 48 24 1=2^576 := by decide +kernel

/-- The moment bound used for the extra paper-only coloring argument. -/
noncomputable def momentBound (mu P lambda : ℝ) :=
  Real.exp (mu*(Real.exp (lambda*P)-1)/P)
noncomputable def unionBound (K : ℝ) := (K+1)/(2*K)
theorem unionBelowOne {K : ℝ} (hk : 2≤K) : unionBound K<1 := by
  unfold unionBound
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- Finite wire counts for a dense cut under a supplied elimination order. -/
def cutWires (K : ℕ) (w : ℕ → ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, ∑ j ∈ (range K)\S, w i j
def insertWork (before after degree : ℕ) := (before+after+degree)/2
theorem insertCount (old new shared : ℕ) :
  insertWork (old+shared) (new+shared) (old+new)=old+new+shared := by
  unfold insertWork; omega

/-- A relaxed sweep may charge J probes for each of H integer multipliers.
The bound is on covering a continuous interval, independent of prime density. -/
noncomputable def slopeRadius (J N v : ℝ) := Real.sqrt J / (N^(1/4:ℝ)*Real.sqrt v)
noncomputable def widthCost (m p N : ℝ) := min (Real.sqrt p) (1+m^2/Real.sqrt N)
noncomputable def sufficientHint (r : ℝ) :=
  if r≤8 then (r-5)/(3*r) else 1/4-1/r
theorem ratioInverse {r : ℝ} (hr : 0<r) :
    (1-3*((r-5)/(3*r)))/5=1/r ∧ 1/4-(1/4-1/r)=1/r := by
  constructor <;> field_simp <;> ring

/-- Balanced equal-bit factors certify upper bounds on the ratio by division. -/
theorem publicInterval {p q B : ℝ} (hB : 0<B) (hq : B≤q) (hp : p≤2*B)
    (hp' : 0<p) : p/q ≤ min (p*q/B^2) (4*B^2/(p*q)) := by
  have hq' : 0<q := lt_of_lt_of_le hB hq
  apply le_min
  · rw [div_le_div_iff₀ hq' (sq_pos_of_pos hB)]
    nlinarith [mul_nonneg hp'.le (sub_nonneg.mpr (pow_le_pow_left₀ hB.le hq 2))]
  · rw [div_le_div_iff₀ hq' (mul_pos hp' hq')]
    nlinarith [mul_nonneg hq'.le (sub_nonneg.mpr (pow_le_pow_left₀ hp'.le hp 2))]

end SemiprimeSchedules
