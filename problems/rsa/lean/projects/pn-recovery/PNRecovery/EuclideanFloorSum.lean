module

public import PNRecovery.FloorSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A proved Euclidean floor-sum implementation. By Dom the Developer. -/
namespace PNRecovery.FloorSum
open Finset

def unsignedSum (n m a b : ℕ) : ℕ := ∑ j ∈ range n, (a * j + b) / m

private theorem unsigned_shift (n m a b : ℕ) (hm : 0 < m) :
    unsignedSum n m a (b + m) = unsignedSum n m a b + n := by
  unfold unsignedSum
  simp only [← Nat.add_assoc, Nat.add_div_right _ hm]
  simp [Finset.sum_add_distrib]

/-- Exact coefficient normalization. -/
theorem unsigned_normalize (n m a b : ℕ) (hm : 0 < m) :
    unsignedSum n m a b =
      (a / m) * (n * (n - 1) / 2) + (b / m) * n +
        unsignedSum n m (a % m) (b % m) := by
  have term (j : ℕ) : (a * j + b) / m =
      ((a % m) * j + b % m) / m + ((a / m) * j + b / m) := by
    have ha := Nat.div_add_mod a m
    have hb := Nat.div_add_mod b m
    have eq : a * j + b = ((a % m) * j + b % m) + m * ((a / m) * j + b / m) := by
      nlinarith [congrArg (fun x : ℕ => x * j) ha]
    rw [eq, Nat.add_mul_div_left _ _ hm]
  unfold unsignedSum
  simp_rw [term, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_range_id]
  simp
  ring

/-- Denominator-swapping reciprocity, tracking each new column. -/
theorem unsigned_reciprocity (n m a b : ℕ) (ha : 0 < a) (ham : a < m) (hb : b < m) :
    unsignedSum n m a b =
      unsignedSum ((a * n + b) / m) a m ((a * n + b) % m) := by
  have hm : 0 < m := by omega
  induction n with
  | zero => simp [unsignedSum, Nat.div_eq_of_lt hb]
  | succ n ih =>
    let y := a * n + b
    let k := y / m
    let r := y % m
    have hr : r < m := Nat.mod_lt y hm
    have hy : y = r + m * k := (Nat.mod_add_div y m).symm
    have hy' : a * (n + 1) + b = (r + a) + m * k := by dsimp [y] at hy; nlinarith
    have lhs : unsignedSum (n + 1) m a b = unsignedSum n m a b + k := by
      simp [unsignedSum, Finset.sum_range_succ, k, y]
    change unsignedSum n m a b = unsignedSum k a m r at ih
    rw [lhs, ih, hy']
    by_cases hsmall : r + a < m
    · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hsmall,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall, Nat.zero_add]
      exact (unsigned_shift k a m r ha).symm
    · have hmra : m ≤ r + a := by omega
      let s := r + a - m
      have hs : s < a := by dsimp [s]; omega
      have hsm : s < m := hs.trans ham
      have hrs : r + a = s + m := by dsimp [s]; omega
      rw [hrs, Nat.add_mul_div_left _ _ hm, Nat.add_div_right _ hm,
        Nat.div_eq_of_lt hsm, Nat.zero_add, Nat.add_mul_mod_self_left,
        Nat.add_mod_right, Nat.mod_eq_of_lt hsm, Nat.add_comm 1 k]
      have rhs : unsignedSum (k + 1) a m s = unsignedSum k a m (r + a) := by
        unfold unsignedSum
        rw [Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.zero_add, Nat.div_eq_of_lt hs, Nat.add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have e : m * (j + 1) + s = m * j + (r + a) := by nlinarith
        rw [e]
      rw [rhs, unsigned_shift k a m r ha]

/-- Recursion with a strictly decreasing denominator. -/
def euclideanSum (n m a b : ℕ) : ℕ :=
  if hm : m = 0 then 0 else
    let A := a % m
    let B := b % m
    (a / m) * (n * (n - 1) / 2) + (b / m) * n +
      if hA : A = 0 then 0 else
        euclideanSum ((A * n + B) / m) A m ((A * n + B) % m)
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)

theorem euclidean_correct (n m a b : ℕ) :
    euclideanSum n m a b = unsignedSum n m a b := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | h m ih =>
    by_cases hm : m = 0
    · subst m; simp [euclideanSum, unsignedSum]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      rw [euclideanSum, dite_eq_right hm, unsigned_normalize n m a b hmpos]
      dsimp only
      by_cases hA : a % m = 0
      · rw [dite_eq_left hA]
        simp [unsignedSum, hA, Nat.div_eq_of_lt (Nat.mod_lt b hmpos)]
      · rw [dite_eq_right hA, ih (a % m) (Nat.mod_lt a hmpos)]
        rw [unsigned_reciprocity n m (a % m) (b % m)
          (Nat.pos_of_ne_zero hA) (Nat.mod_lt a hmpos) (Nat.mod_lt b hmpos)]

/-- Within two transitions the denominator scale halves.
This is arithmetic progress, not a full bit-machine cost model. -/
theorem euclidean_two_step_halves (m a : ℕ) (hm : 0 < m) :
    a % m ≤ m / 2 ∨ m % (a % m) ≤ m / 2 := by
  by_cases h : a % m ≤ m / 2
  · exact Or.inl h
  · right
    have hlt : a % m < m := Nat.mod_lt a hm
    have hsub : m - a % m < a % m := by omega
    rw [Nat.mod_eq_sub_mod hlt.le, Nat.mod_eq_of_lt hsub]
    omega

/-- Normalize arbitrary signed coefficients to nonnegative residues. -/
theorem signed_normalize (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    affineFloorSum n a b m =
      (a / m) * (n * (n - 1) / 2 : ℕ) + (b / m) * n +
        (unsignedSum n m (a % m).toNat (b % m).toNat : ℤ) := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have ha0 : 0 ≤ a % m := Int.emod_nonneg a hm0
  have hb0 : 0 ≤ b % m := Int.emod_nonneg b hm0
  have ea : ((a % m).toNat : ℤ) = a % m := Int.toNat_of_nonneg ha0
  have eb : ((b % m).toNat : ℤ) = b % m := Int.toNat_of_nonneg hb0
  have term (j : ℕ) : (a * (j : ℤ) + b) / m =
      ((a % m) * j + b % m) / m + ((a / m) * j + b / m) := by
    have ha := Int.emod_add_mul_ediv a m
    have hb := Int.emod_add_mul_ediv b m
    have eq : a * (j : ℤ) + b =
        ((a % m) * j + b % m) + ((a / m) * j + b / m) * m := by
      nlinarith [congrArg (fun x : ℤ => x * j) ha]
    rw [eq, Int.add_mul_ediv_right _ _ hm0]
  have er : (unsignedSum n m (a % m).toNat (b % m).toNat : ℤ) =
      ∑ j ∈ range n, ((a % m) * (j : ℤ) + b % m) / m := by
    unfold unsignedSum
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Int.natCast_ediv, Int.natCast_add, Int.natCast_mul, ea, eb]
  rw [er]
  unfold affineFloorSum
  simp_rw [term, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  have es : (∑ j ∈ range n, (j : ℤ)) = (n * (n - 1) / 2 : ℕ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
  rw [es]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

def signedEuclideanSum (n m : ℕ) (a b : ℤ) : ℤ :=
  (a / m) * (n * (n - 1) / 2 : ℕ) + (b / m) * n +
    (euclideanSum n m (a % m).toNat (b % m).toNat : ℤ)

theorem signed_euclidean_correct (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    signedEuclideanSum n m a b = affineFloorSum n a b m := by
  rw [signedEuclideanSum, euclidean_correct, signed_normalize n m a b hm]

theorem euclidean_example : euclideanSum 5 7 3 4 = 5 := by
  rw [euclidean_correct]
  norm_num [unsignedSum, Finset.sum_range_succ]

theorem signed_example : signedEuclideanSum 8 7 (-3) 11 = -3 := by
  rw [signed_euclidean_correct 8 7 (-3) 11 (by decide)]
  norm_num [affineFloorSum, Finset.sum_range_succ]

end PNRecovery.FloorSum
