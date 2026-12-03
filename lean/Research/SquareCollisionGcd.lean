import Research.SquareCollisionCount
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # A factor-free evaluator for ordered square collisions at odd moduli -/

namespace Research.SquareCollisionCount

/-- Evaluate the row counts for the zero-product relation, using only the modulus. -/
def gcdSum (n : ℕ) : ℕ := ∑ a ∈ Finset.range n, Nat.gcd a n

private def zeroProductEquiv {R : Type*} [CommRing R] (c : R) (hc : 2 * c = 1) :
    Collision R ≃ {z : R × R // z.1 * z.2 = 0} where
  toFun z := ⟨(z.1.1 - z.1.2, z.1.1 + z.1.2), by
    change (z.1.1 - z.1.2) * (z.1.1 + z.1.2) = 0
    rw [mul_comm, ← sq_sub_sq, z.property, sub_self]⟩
  invFun z := ⟨(c * (z.1.2 + z.1.1), c * (z.1.2 - z.1.1)), by
    apply sub_eq_zero.mp
    change (c * (z.1.2 + z.1.1)) ^ 2 - (c * (z.1.2 - z.1.1)) ^ 2 = 0
    calc
      _ = (2 * c) ^ 2 * (z.1.1 * z.1.2) := by ring
      _ = 0 := by rw [z.property, mul_zero]⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change c * ((z.1.1 + z.1.2) + (z.1.1 - z.1.2)) = z.1.1
      calc
        _ = (2 * c) * z.1.1 := by ring
        _ = _ := by rw [hc, one_mul]
    · change c * ((z.1.1 + z.1.2) - (z.1.1 - z.1.2)) = z.1.2
      calc
        _ = (2 * c) * z.1.2 := by ring
        _ = _ := by rw [hc, one_mul]
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change c * (z.1.2 + z.1.1) - c * (z.1.2 - z.1.1) = z.1.1
      calc
        _ = (2 * c) * z.1.1 := by ring
        _ = _ := by rw [hc, one_mul]
    · change c * (z.1.2 + z.1.1) + c * (z.1.2 - z.1.1) = z.1.2
      calc
        _ = (2 * c) * z.1.2 := by ring
        _ = _ := by rw [hc, one_mul]

private theorem zeroProductRow (n : ℕ) [NeZero n] (a : ZMod n) :
    Fintype.card {b : ZMod n // a * b = 0} = Nat.gcd a.val n := by
  let f : ZMod n →+ ZMod n := nsmulAddMonoidHom a.val
  have e : {b : ZMod n // a * b = 0} ≃ f.ker := Equiv.subtypeEquivProp (by
    funext b
    apply propext
    simp [f, AddMonoidHom.mem_ker, nsmul_eq_mul])
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e,
    IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]

/-- Every positive odd modulus has exactly the gcd sum of ordered square collisions. -/
theorem count_eq_gcdSum (n : ℕ) [NeZero n] (hn : Odd n) : count n = gcdSum n := by
  let c := (2 : ZMod n)⁻¹
  have hc : 2 * c = 1 := ZMod.coe_mul_inv_eq_one 2 hn.coprime_two_left
  calc
    count n = Fintype.card ((a : ZMod n) × {b : ZMod n // a * b = 0}) :=
      Fintype.card_congr ((zeroProductEquiv c hc).trans
        (Equiv.subtypeProdEquivSigmaSubtype (fun (a b : ZMod n) => a * b = 0)))
    _ = ∑ a : ZMod n, Nat.gcd a.val n := by simp_rw [Fintype.card_sigma, zeroProductRow]
    _ = gcdSum n := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ k => exact Fin.sum_univ_eq_sum_range (fun a => Nat.gcd a (k+1)) (k+1)

/-- Sum only the positive rows up to the midpoint. -/
def gcdHalfSum (n : ℕ) : ℕ := n + 2 * ∑ i ∈ Finset.range (n / 2), Nat.gcd (i + 1) n

private theorem reflectGcd (k : ℕ) :
    (∑ i ∈ Finset.range k, Nat.gcd (k + i + 1) (2*k+1)) =
      ∑ i ∈ Finset.range k, Nat.gcd (i + 1) (2*k+1) := by
  rw [← Finset.sum_range_reflect (fun i => Nat.gcd (i + 1) (2*k+1)) k]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : k + i + 1 = (2*k+1) - (k - 1 - i + 1) := by omega
  rw [h, Nat.gcd_self_sub_left (by omega)]

/-- A direct evaluator performing one gcd for each of the first ⌊n / 2⌋ positive rows. -/
theorem count_eq_gcdHalfSum (n : ℕ) [NeZero n] (hn : Odd n) : count n = gcdHalfSum n := by
  rw [count_eq_gcdSum n hn]
  obtain ⟨k, rfl⟩ := hn
  unfold gcdSum gcdHalfSum
  rw [show (2*k+1)/2 = k by omega, Finset.sum_range_succ',
    show 2*k = k+k by omega, Finset.sum_range_add]
  have hrefl := reflectGcd k
  rw [show 2*k = k+k by omega] at hrefl
  rw [hrefl, Nat.gcd_zero_left]
  omega

end Research.SquareCollisionCount
