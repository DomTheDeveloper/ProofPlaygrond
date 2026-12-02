import Reverse.BlockFormula
import Reverse.AffineMoments
import Reverse.ProductWindows
/-!
# Connecting compressed rectangle counts to actual multiplication blocks
Author: Dom the Developer
The low prefix is an argument. These theorems do not select it from N alone.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ReverseRoutes.CompressedCount
open ReverseRoutes.Structure ReverseRoutes.BlockLifting ReverseRoutes.Algebra

/-- Linearity in the target transfers multiplication to one affine residue map. -/
theorem partner_linear_target (N V p u : Int) (m : Nat) :
    partner (N+V*u) m p = (partner N m p+partner V m p*u)%modulus m := by
  have he : (N+V*u)*geometric (-2*(p/2)) m =
      N*geometric (-2*(p/2)) m + (V*geometric (-2*(p/2)) m)*u := by grind
  unfold partner
  rw [he]
  simp [Int.add_emod, Int.mul_emod]

/-- Canonical affine intercept of the precision-doubling second block. -/
def blockA (N p : Int) (m : Nat) : Int := partner (carry N p m) m p

/-- Canonical affine slope; negative slopes are represented by their residue. -/
def blockB (N p : Int) (m : Nat) : Int := partner (-partner N m p) m p

/-- The earlier high-block construction is exactly the affine map being counted. -/
theorem partnerBlock_affine (N p : Int) (m : Nat) (u : Int)
    (hm : 0 < m) (hp : p%2=1) :
    partnerBlock N p m m u = (blockA N p m+blockB N p m*u)%modulus m := by
  rw [doubling_block_formula N p m u hm hp]
  have h := partner_linear_target (carry N p m) (-partner N m p) p u m
  simpa only [Int.neg_mul, Int.sub_eq_add_neg, blockA, blockB] using h

/-- Every point on this affine graph is a genuine modular multiplication lift. -/
theorem affine_block_product (N p : Int) (m : Nat) (u : Int)
    (hm : 0 < m) (hp : p%2=1) :
    (appendBlock p m u *
      appendBlock (partner N m p) m ((blockA N p m+blockB N p m*u)%modulus m))
        %modulus (m+m) = N%modulus (m+m) := by
  rw [← partnerBlock_affine N p m u hm hp]
  exact partnerBlock_correct N p m m u hm hp

/-- Actual bounded second-block membership, without a redundant modulus test. -/
def doublingRectangleCount (n : Nat) (N p : Int) (m : Nat) (l s t : Int) : Nat :=
  ((List.range n).filter (fun (i : Nat) => decide
    (s ≤ partnerBlock N p m m (l+(i:Int)) ∧
      partnerBlock N p m m (l+(i:Int)) < t))).length

/-- Exact connection from actual compatible high blocks to the affine counter. -/
theorem doublingRectangleCount_eq (n : Nat) (N p : Int) (m : Nat) (l s t : Int)
    (hm : 0 < m) (hp : p%2=1) :
    doublingRectangleCount n N p m l s t =
      rectangleCount n (modulus m) (blockA N p m) (blockB N p m) l s t := by
  have h : ∀ u : Int, partnerBlock N p m m u =
      (blockA N p m+blockB N p m*u)%modulus m :=
    fun u => partnerBlock_affine N p m u hm hp
  simp only [doublingRectangleCount, rectangleCount, intervalCount, h]

/-- The floor-difference counter counts the original multiplication lifts. -/
theorem doublingRectangleCount_floor_formula (n : Nat) (N p : Int) (m : Nat)
    (l s t : Int) (hm : 0 < m) (hp : p%2=1)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ modulus m) :
    (doublingRectangleCount n N p m l s t : Int) =
      floorSum n (modulus m) (blockB N p m)
        (blockA N p m+blockB N p m*l+modulus m-s) -
      floorSum n (modulus m) (blockB N p m)
        (blockA N p m+blockB N p m*l+modulus m-t) := by
  rw [doublingRectangleCount_eq n N p m l s t hm hp]
  exact rectangleCount_eq_floor_sums n (modulus m) (blockA N p m)
    (blockB N p m) l s t (modulus_pos m) hs0 hst htM

/-- First-coordinate moment of a supplied compatible-block rectangle. -/
def selectedBlock (n : Nat) (N p : Int) (m : Nat) (l s t : Int) : Int :=
  rectangleMoment n (modulus m) (blockA N p m) (blockB N p m) l s t

/-- A count-one block rectangle yields its actual unique compatible block
through the moment; this theorem does not construct the rectangle. -/
theorem selectedBlock_spec (n : Nat) (N p : Int) (m : Nat) (l s t : Int)
    (hm : 0 < m) (hp : p%2=1)
    (hone : doublingRectangleCount n N p m l s t = 1) :
    l ≤ selectedBlock n N p m l s t ∧
    selectedBlock n N p m l s t < l+(n:Int) ∧
    s ≤ partnerBlock N p m m (selectedBlock n N p m l s t) ∧
    partnerBlock N p m m (selectedBlock n N p m l s t) < t := by
  rw [doublingRectangleCount_eq n N p m l s t hm hp] at hone
  obtain ⟨i,hi,hv,hu,_⟩ := rectangleCount_one_extract n (modulus m)
    (blockA N p m) (blockB N p m) l s t hone
  unfold selectedBlock
  rw [hu, partnerBlock_affine N p m (l+(i:Int)) hm hp]
  exact ⟨by omega, by omega, hv⟩

/-- Appending a larger integer block increases the represented integer. -/
theorem append_block_mono (a b c : Int) (m : Nat) (hbc : b ≤ c) :
    appendBlock a m b ≤ appendBlock a m c := by
  have h := Int.mul_le_mul_of_nonneg_left hbc (Int.le_of_lt (modulus_pos m))
  unfold appendBlock
  omega

/-- A supplied singleton-compatible rectangle with a sufficiently narrow
product window yields an exact integer product via its first moment.
Construction of such a rectangle, and its total cost, remain separate tasks. -/
theorem singleton_doubling_box_exact (n : Nat) (N p : Int) (m : Nat)
    (l s t : Int) (hm : 0 < m) (hp : p%2=1)
    (hone : doublingRectangleCount n N p m l s t = 1)
    (hPl : 0 ≤ appendBlock p m l)
    (hQl : 0 ≤ appendBlock (partner N m p) m s)
    (hNlo : appendBlock p m l * appendBlock (partner N m p) m s ≤ N)
    (hNhi : N ≤ appendBlock p m (l+(n:Int)-1) *
      appendBlock (partner N m p) m (t-1))
    (hwidth : appendBlock p m (l+(n:Int)-1) * appendBlock (partner N m p) m (t-1) -
      appendBlock p m l * appendBlock (partner N m p) m s < modulus (m+m)) :
    let u := selectedBlock n N p m l s t
    let v := partnerBlock N p m m u
    appendBlock p m u * appendBlock (partner N m p) m v = N := by
  let u := selectedBlock n N p m l s t
  let v := partnerBlock N p m m u
  change appendBlock p m u * appendBlock (partner N m p) m v = N
  have hsp := selectedBlock_spec n N p m l s t hm hp hone
  change l ≤ u ∧ u < l+(n:Int) ∧ s ≤ v ∧ v < t at hsp
  apply product_box_forces_exact N (appendBlock p m u)
    (appendBlock (partner N m p) m v) (appendBlock p m l)
    (appendBlock p m (l+(n:Int)-1)) (appendBlock (partner N m p) m s)
    (appendBlock (partner N m p) m (t-1)) (modulus (m+m))
    (modulus_pos (m+m)) hPl hQl
  · exact append_block_mono p l u m hsp.1
  · exact append_block_mono p u (l+(n:Int)-1) m (by omega)
  · exact append_block_mono (partner N m p) s v m hsp.2.2.1
  · exact append_block_mono (partner N m p) v (t-1) m (by omega)
  · exact hNlo
  · exact hNhi
  · exact hwidth
  · exact partnerBlock_correct N p m m u hm hp

end ReverseRoutes.CompressedCount
