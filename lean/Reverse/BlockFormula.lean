import Reverse.BlockLifting
/-!
# Exact algebraic formula for precision-doubling partner blocks
Author: Dom the Developer
The first high block remains a free argument of the formula.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace ReverseRoutes.BlockLifting
open ReverseRoutes.Structure

def carry (N p : Int) (m : Nat) : Int :=
  (N-p*partner N m p) / modulus m

theorem carry_identity (N p : Int) (m : Nat) (hp : p % 2 = 1) :
    N = p*partner N m p + modulus m * carry N p m := by
  have hzero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    (partner_correct N m p hp).symm
  have h := Int.mul_ediv_cancel_of_emod_eq_zero hzero
  dsimp [carry]
  omega

/-- The cross term vanishes at doubled precision, giving an affine block law. -/
theorem doubling_linear_criterion (N p : Int) (m : Nat) (u v : Int)
    (hp : p % 2 = 1) :
    (appendBlock p m u * appendBlock (partner N m p) m v) % modulus (m+m)
      = N % modulus (m+m) ↔
    (p*v + partner N m p*u) % modulus m = carry N p m % modulus m := by
  have hc := carry_identity N p m hp
  have hf : appendBlock p m u * appendBlock (partner N m p) m v - N =
      modulus m * (p*v+partner N m p*u-carry N p m+modulus m*(u*v)) := by
    unfold appendBlock
    grind
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hf, modulus_add,
    Int.mul_emod_mul_of_pos _ _ (modulus_pos m), Int.mul_eq_zero]
  simp only [Int.ne_of_gt (modulus_pos m), false_or]
  have hr : (p*v+partner N m p*u-carry N p m+modulus m*(u*v)) % modulus m =
      (p*v+partner N m p*u-carry N p m) % modulus m := by
    simp [Int.add_emod, Int.mul_emod_right]
  rw [hr, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]

/-- v = p^{-1}(carry-q*u) modulo 2^m for every freely selected block u. -/
theorem doubling_block_formula (N p : Int) (m : Nat) (u : Int)
    (hm : 0 < m) (hp : p % 2 = 1) :
    partnerBlock N p m m u = partner (carry N p m-partner N m p*u) m p := by
  have hc := partnerBlock_correct N p m m u hm hp
  have hl := (doubling_linear_criterion N p m u (partnerBlock N p m m u) hp).mp hc
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hl
  have hf : p*partnerBlock N p m m u-(carry N p m-partner N m p*u) =
      p*partnerBlock N p m m u+partner N m p*u-carry N p m := by grind
  have hs : (p*partnerBlock N p m m u) % modulus m =
      (carry N p m-partner N m p*u) % modulus m := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [hf]
    exact hz
  have hu := (partner_unique (carry N p m-partner N m p*u) m p
    (partnerBlock N p m m u) hp).mp hs
  have hb := partnerBlock_bounds N p m m u
  simpa only [Int.emod_eq_of_lt hb.1 hb.2] using hu

end ReverseRoutes.BlockLifting
