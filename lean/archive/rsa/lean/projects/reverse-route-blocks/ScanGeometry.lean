import Std

/-!
# Exact behavior of quotient-envelope propagation on equal residue grids
Author: Dom the Developer

The result identifies the cost of a particular boundary update. It is not a
lower bound for arbitrary implicit graphs or factor-selection algorithms.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ReverseRoutes.ScanGeometry

def ceilDiv (x d : Int) : Int := -((-x) / d)

def upperGrid (N M a q : Int) : Int :=
  a + M * ceilDiv (N-a*q) (M*q)

def lowerGrid (M b z : Int) : Int := b + M * ((z-b) / M)

def envelopeNext (N M a b q : Int) : Int :=
  lowerGrid M b (N / upperGrid N M a q)

theorem ceilDiv_window (x d : Int) (hd : 0 < d) :
    x ≤ d * ceilDiv x d ∧ d * ceilDiv x d < x+d := by
  have he := Int.mul_ediv_add_emod (-x) d
  have h0 := Int.emod_nonneg (-x) (Int.ne_of_gt hd)
  have h1 := Int.emod_lt_of_pos (-x) hd
  unfold ceilDiv
  constructor <;> grind

theorem upperGrid_window (N M a q : Int) (hM : 0 < M) (hq : 0 < q) :
    N ≤ upperGrid N M a q * q ∧
    upperGrid N M a q * q < N+M*q := by
  have h := ceilDiv_window (N-a*q) (M*q) (Int.mul_pos hM hq)
  unfold upperGrid
  constructor <;> grind

theorem upperGrid_at_least_q (N M a q : Int)
    (hM : 0 < M) (hq : 0 < q) (hsmall : q*q ≤ N) :
    q ≤ upperGrid N M a q := by
  have hw := (upperGrid_window N M a q hM hq).1
  exact Int.le_of_mul_le_mul_right (Int.le_trans hsmall hw) hq

theorem upperGrid_on_grid (N M a q : Int) :
    (upperGrid N M a q-a) % M = 0 := by
  have he : upperGrid N M a q-a = M * ceilDiv (N-a*q) (M*q) := by
    unfold upperGrid
    grind
  rw [he]
  exact Int.mul_emod_right _ _

theorem lowerGrid_fixed (M b q : Int) (hgrid : (q-b) % M = 0) :
    lowerGrid M b q = q := by
  have h := Int.mul_ediv_cancel_of_emod_eq_zero hgrid
  unfold lowerGrid
  omega

/-- A nonterminal reciprocal step lands strictly between adjacent q-grid values. -/
theorem nonterminal_product_interval (N M p q : Int)
    (hM : 0 < M) (hpq : q ≤ p)
    (hpositive : 0 < p*q-N) (hround : p*q-N < M*q) :
    (q-M)*p < N ∧ N < q*p := by
  have hmul : M*q ≤ M*p := Int.mul_le_mul_of_nonneg_left hpq (Int.le_of_lt hM)
  constructor <;> grind

theorem nonterminal_quotient_interval (N M p q : Int)
    (hM : 0 < M) (hq : 0 < q) (hpq : q ≤ p)
    (hpositive : 0 < p*q-N) (hround : p*q-N < M*q) :
    q-M ≤ N/p ∧ N/p < q := by
  have hp : 0 < p := Int.lt_of_lt_of_le hq hpq
  have h := nonterminal_product_interval N M p q hM hpq hpositive hround
  exact ⟨Int.le_ediv_of_mul_le hp (Int.le_of_lt h.1),
    Int.ediv_lt_of_lt_mul hp h.2⟩

/-- There is exactly one grid predecessor in the half-open interval [q-M,q). -/
theorem lowerGrid_predecessor (M b q z : Int) (hM : 0 < M)
    (hgrid : (q-b) % M = 0) (hlo : q-M ≤ z) (hhi : z < q) :
    lowerGrid M b z = q-M := by
  have he := Int.mul_ediv_cancel_of_emod_eq_zero hgrid
  have hd : (z-b) / M = (q-b) / M - 1 := by
    apply (Int.ediv_eq_iff_of_pos hM).mpr
    constructor <;> grind
  unfold lowerGrid
  rw [hd]
  grind

/-- The complete executable equal-grid update discards exactly one candidate. -/
theorem envelopeNext_nonterminal (N M a b q : Int)
    (hM : 0 < M) (hq : 0 < q) (hsmall : q*q ≤ N)
    (hgrid : (q-b) % M = 0)
    (hneq : upperGrid N M a q * q ≠ N) :
    envelopeNext N M a b q = q-M := by
  have hw := upperGrid_window N M a q hM hq
  have hpq := upperGrid_at_least_q N M a q hM hq hsmall
  have hpos : 0 < upperGrid N M a q * q - N := by omega
  have hr : upperGrid N M a q * q - N < M*q := by omega
  have hi := nonterminal_quotient_interval N M (upperGrid N M a q) q
    hM hq hpq hpos hr
  exact lowerGrid_predecessor M b q (N / upperGrid N M a q)
    hM hgrid hi.1 hi.2

theorem envelopeNext_terminal (N M a b q : Int)
    (hM : 0 < M) (hq : 0 < q) (hsmall : q*q ≤ N)
    (hgrid : (q-b) % M = 0)
    (heq : upperGrid N M a q * q = N) :
    envelopeNext N M a b q = q := by
  have hpq := upperGrid_at_least_q N M a q hM hq hsmall
  have hp : 0 < upperGrid N M a q := Int.lt_of_lt_of_le hq hpq
  have hd : N / upperGrid N M a q = q := by
    calc
      N / upperGrid N M a q =
          (upperGrid N M a q * q) / upperGrid N M a q := by
        exact congrArg (fun x => x / upperGrid N M a q) heq.symm
      _ = q := Int.mul_ediv_cancel_left _ (Int.ne_of_gt hp)
  unfold envelopeNext
  rw [hd]
  exact lowerGrid_fixed M b q hgrid

/-- A nonempty stabilized boundary is already an exact product certificate. -/
theorem envelopeNext_fixed_iff (N M a b q : Int)
    (hM : 0 < M) (hq : 0 < q) (hsmall : q*q ≤ N)
    (hgrid : (q-b) % M = 0) :
    envelopeNext N M a b q = q ↔ upperGrid N M a q * q = N := by
  constructor
  · intro h
    by_cases heq : upperGrid N M a q * q = N
    · exact heq
    · have hs := envelopeNext_nonterminal N M a b q hM hq hsmall hgrid heq
      omega
  · exact envelopeNext_terminal N M a b q hM hq hsmall hgrid

end ReverseRoutes.ScanGeometry
