import Reverse.BlockLifting
/-!
# Precision-doubling modular inversion and partner evaluation
Author: Dom the Developer
The operand to invert is supplied. No theorem here selects a prime factor.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace ReverseRoutes.NewtonPartner
open ReverseRoutes.Structure ReverseRoutes.BlockLifting

def newtonStep (a x : Int) : Int := x * (2-a*x)

theorem newton_error_square (a x : Int) :
    1-a*newtonStep a x = (1-a*x)*(1-a*x) := by
  unfold newtonStep
  grind

theorem newton_doubles (a x : Int) (m : Nat)
    (h : (a*x) % modulus m = 1 % modulus m) :
    (a*newtonStep a x) % modulus (m+m) = 1 % modulus (m+m) := by
  have hzero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero hzero
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-(t*t), ?_⟩
  rw [modulus_add]
  have he := newton_error_square a x
  grind

theorem newton_operand_reduce (a x : Int) (m : Nat) :
    newtonStep (a % modulus m) x % modulus m = newtonStep a x % modulus m := by
  simp [newtonStep, Int.mul_emod, Int.sub_emod]

def doubledInverse (a : Int) : Nat → Int
  | 0 => 1
  | k+1 => newtonStep (a % modulus (2^(k+1))) (doubledInverse a k) % modulus (2^(k+1))

theorem precision_doubles (k : Nat) : 2^(k+1) = 2^k+2^k := by
  rw [Nat.pow_succ]
  omega

theorem doubledInverse_correct (a : Int) (ha : a % 2 = 1) (k : Nat) :
    (a*doubledInverse a k) % modulus (2^k) = 1 % modulus (2^k) := by
  induction k with
  | zero => simpa [doubledInverse, modulus] using ha
  | succ k ih =>
    have h := newton_doubles a (doubledInverse a k) (2^k) ih
    rw [doubledInverse, newton_operand_reduce, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
      precision_doubles]
    exact h

theorem doubledInverse_bounds (a : Int) (k : Nat) :
    0 ≤ doubledInverse a k ∧ doubledInverse a k < modulus (2^k) := by
  cases k with
  | zero => simp [doubledInverse, modulus]
  | succ k =>
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt (modulus_pos _)),
      Int.emod_lt_of_pos _ (modulus_pos _)⟩

theorem doubledInverse_eq_partner (a : Int) (ha : a % 2 = 1) (k : Nat) :
    doubledInverse a k = partner 1 (2^k) a := by
  have h := (partner_unique 1 (2^k) a (doubledInverse a k) ha).mp
    (doubledInverse_correct a ha k)
  have hb := doubledInverse_bounds a k
  simpa only [Int.emod_eq_of_lt hb.1 hb.2] using h

def fastPartner (N a : Int) (k : Nat) : Int :=
  (N*doubledInverse a k) % modulus (2^k)

theorem fastPartner_eq_partner (N a : Int) (ha : a % 2 = 1) (k : Nat) :
    fastPartner N a k = partner N (2^k) a := by
  apply (partner_unique N (2^k) a (N*doubledInverse a k) ha).mp
  have he : a*(N*doubledInverse a k) = N*(a*doubledInverse a k) := by grind
  rw [he, Int.mul_emod, doubledInverse_correct a ha k, ← Int.mul_emod,
    Int.mul_one]

theorem fastPartner_correct (N a : Int) (ha : a % 2 = 1) (k : Nat) :
    (a*fastPartner N a k) % modulus (2^k) = N % modulus (2^k) := by
  rw [fastPartner_eq_partner N a ha k]
  exact partner_correct N (2^k) a ha

theorem fastPartner_involution (N a : Int) (hN : N % 2 = 1)
    (ha : a % 2 = 1) (k : Nat) :
    fastPartner N (fastPartner N a k) k = a % modulus (2^k) := by
  have hk : 0 < 2^k := Nat.two_pow_pos k
  have hf := fastPartner_eq_partner N a ha k
  rw [hf, fastPartner_eq_partner N _ (partner_odd N (2^k) a hk hN ha) k]
  exact partner_involution N (2^k) a hk hN ha

/-- Weighted work of one bounded-cost arithmetic stage per precision level. -/
def stageWork (M : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => c * M 1
  | k+1 => stageWork M c k + c * M (2^(k+1))

/-- A geometric multiplication-cost hypothesis bounds the total by a constant
factor of the final stage. The bit-operation cost model is a separate claim. -/
theorem stageWork_bound (M : Nat → Nat) (c : Nat)
    (hdouble : ∀ k, 2 * M (2^k) ≤ M (2^(k+1))) (k : Nat) :
    stageWork M c k ≤ 2 * (c * M (2^k)) := by
  induction k with
  | zero =>
    simp only [stageWork, Nat.pow_zero]
    omega
  | succ k ih =>
    have hmul := Nat.mul_le_mul_left c (hdouble k)
    have hbound : 2 * (c * M (2^k)) ≤ c * M (2^(k+1)) := by
      simpa only [Nat.mul_left_comm c 2] using hmul
    have hs := Nat.le_trans ih hbound
    change stageWork M c k + c * M (2^(k+1)) ≤ 2 * (c * M (2^(k+1)))
    omega

end ReverseRoutes.NewtonPartner
