import Reverse.Algebra
/-!
# Principal-unit partner involution
Author: Dom the Developer

These theorems concern the modular fractional map
G_a(x) = (a-x)/(1+4x).  They do not themselves establish an ANF degree bound.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace ReverseRoutes.Principal

open ReverseRoutes.Algebra

def modTwo (k : Nat) : Int := 2^k

def principal (a : Int) (k : Nat) (x : Int) : Int :=
  ((a-x)*geometric (-4*x) k) % modTwo k

def Compatible (a : Int) (k : Nat) (x y : Int) : Prop :=
  (x+y+4*x*y) % modTwo k = a % modTwo k

theorem compatible_iff_linear (a x y : Int) (k : Nat) :
    Compatible a k x y ↔ ((1+4*x)*y) % modTwo k = (a-x) % modTwo k := by
  unfold Compatible
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hf : x+y+4*x*y-a = (1+4*x)*y-(a-x) := by grind
  rw [hf]

theorem compatible_iff_principal (a x y : Int) (k : Nat) :
    Compatible a k x y ↔ y % modTwo k = principal a k x := by
  rw [compatible_iff_linear]
  have h := geometric_partner_iff (a-x) (2*x) y k
  have hf : -2*(2*x) = -4*x := by grind
  have hd : 1+2*(2*x) = 1+4*x := by grind
  simpa only [hf,hd,principal,modTwo] using h

theorem principal_reduced (a x : Int) (k : Nat) :
    principal a k x % modTwo k = principal a k x := Int.emod_emod _ _

theorem principal_compatible (a x : Int) (k : Nat) :
    Compatible a k x (principal a k x) :=
  (compatible_iff_principal a x (principal a k x) k).mpr (principal_reduced a x k)

theorem compatible_symmetric (a x y : Int) (k : Nat) :
    Compatible a k x y ↔ Compatible a k y x := by
  have hf : x+y+4*x*y = y+x+4*y*x := by grind
  unfold Compatible
  rw [hf]

/-- The principal-unit map is an involution at every precision. -/
theorem principal_involution (a x : Int) (k : Nat) :
    principal a k (principal a k x) = x % modTwo k := by
  have h := (compatible_symmetric a x (principal a k x) k).mp
    (principal_compatible a x k)
  exact ((compatible_iff_principal a (principal a k x) x k).mp h).symm

theorem principal_bounds (a x : Int) (k : Nat) :
    0 ≤ principal a k x ∧ principal a k x < modTwo k := by
  have hm : 0 < modTwo k := Int.pow_pos (by decide)
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hm),Int.emod_lt_of_pos _ hm⟩

/-- Translating an input by s negates the same translation at the output
whenever 4s vanishes modulo the working power of two. -/
theorem principal_translation (a x s : Int) (k : Nat)
    (hs : (4*s) % modTwo k = 0) :
    principal a k (x+s) = (principal a k x-s) % modTwo k := by
  let y := principal a k x
  have h := principal_compatible a x k
  have hf : (x+s)+(y-s)+4*(x+s)*(y-s) =
      x+y+4*x*y+(4*s)*(y-x-s) := by grind
  have hshift : Compatible a k (x+s) (y-s) := by
    unfold Compatible
    rw [hf,Int.add_emod,Int.mul_emod (4*s),hs,Int.zero_mul,
      Int.zero_emod,Int.add_zero,Int.emod_emod]
    exact h
  exact ((compatible_iff_principal a (x+s) (y-s) k).mp hshift).symm

/-- Exact second-highest-bit translation rule, for all m >= 2. -/
theorem principal_quarter_translation (a x : Int) (m : Nat) (hm : 2 ≤ m) :
    principal a m (x+2^(m-2)) = (principal a m x-2^(m-2)) % modTwo m := by
  apply principal_translation
  have hf : (4:Int)*2^(m-2) = modTwo m := by
    change (2:Int)^2*2^(m-2) = 2^m
    rw [← Int.pow_add, Nat.add_sub_of_le hm]
  rw [hf,Int.emod_self]

/-- Exact highest-bit translation rule, for all positive precisions. -/
theorem principal_half_translation (a x : Int) (m : Nat) (hm : 0 < m) :
    principal a m (x+2^(m-1)) = (principal a m x+2^(m-1)) % modTwo m := by
  have hf : (2:Int)*2^(m-1) = modTwo m := by
    change (2:Int)^1*2^(m-1) = 2^m
    rw [← Int.pow_add, Nat.add_sub_of_le hm]
  have hs : ((4:Int)*2^(m-1)) % modTwo m = 0 := by
    have he : (4:Int)*2^(m-1) = 2*modTwo m := by rw [← hf]; grind
    rw [he,Int.mul_emod_left]
  rw [principal_translation a x (2^(m-1)) m hs]
  have he : principal a m x-2^(m-1) = principal a m x+2^(m-1)-modTwo m := by
    rw [← hf]
    grind
  rw [he,Int.sub_emod_right]

/-- Denominator-cleared exact difference identity for the rational map.
Both displayed denominators are odd, hence invertible modulo 2^m. -/
theorem principal_difference_identity (a x s : Int) (m : Nat) :
    ((1+4*x)*(1+4*(x+s))*(principal a m (x+s)-principal a m x)) % modTwo m =
      (-(4*a+1)*s) % modTwo m := by
  let y := principal a m x
  let z := principal a m (x+s)
  have h0 : (x+y+4*x*y-a) % modTwo m = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (principal_compatible a x m)
  have h1 : ((x+s)+z+4*(x+s)*z-a) % modTwo m = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (principal_compatible a (x+s) m)
  have hf : (1+4*x)*(1+4*(x+s))*(z-y)+(4*a+1)*s =
      (1+4*x)*((x+s)+z+4*(x+s)*z-a) -
      (1+4*(x+s))*(x+y+4*x*y-a) := by grind
  have hz : ((1+4*x)*(1+4*(x+s))*(z-y)+(4*a+1)*s) % modTwo m = 0 := by
    rw [hf,Int.sub_emod,Int.mul_emod (1+4*x),Int.mul_emod (1+4*(x+s)),h0,h1]
    simp
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  change ((1+4*x)*(1+4*(x+s))*(z-y)-(-(4*a+1)*s)) % modTwo m = 0
  have he : (1+4*x)*(1+4*(x+s))*(z-y)-(-(4*a+1)*s) =
      (1+4*x)*(1+4*(x+s))*(z-y)+(4*a+1)*s := by grind
  rw [he]
  exact hz

theorem modTwo_dvd (j k : Nat) (hjk : j ≤ k) : modTwo j ∣ modTwo k := by
  refine ⟨2^(k-j),?_⟩
  dsimp [modTwo]
  rw [← Int.pow_add,Nat.add_sub_of_le hjk]

theorem reduce_modTwo (x : Int) (j k : Nat) (hjk : j ≤ k) :
    (x % modTwo k) % modTwo j = x % modTwo j :=
  Int.emod_emod_of_dvd x (modTwo_dvd j k hjk)

/-- The finite maps form one compatible family as the precision changes. -/
theorem principal_prefix (a x : Int) (j k : Nat) (hjk : j ≤ k) :
    principal a k x % modTwo j = principal a j x := by
  have h := principal_compatible a x k
  unfold Compatible at h
  have hr := congrArg (fun t => t % modTwo j) h
  rw [reduce_modTwo _ j k hjk,reduce_modTwo _ j k hjk] at hr
  exact (compatible_iff_principal a x (principal a k x) j).mp hr

theorem compatible_congr_input (a x r y : Int) (k : Nat)
    (hxr : x % modTwo k = r % modTwo k) :
    Compatible a k x y ↔ Compatible a k r y := by
  have hsum : (x+y) % modTwo k = (r+y) % modTwo k := by
    rw [Int.add_emod,Int.add_emod r y,hxr]
  have hfour : (4*x) % modTwo k = (4*r) % modTwo k := by
    rw [Int.mul_emod,Int.mul_emod 4 r,hxr]
  have hprod : (4*x*y) % modTwo k = (4*r*y) % modTwo k := by
    rw [Int.mul_emod,Int.mul_emod (4*r) y,hfour]
  have heq : (x+y+4*x*y) % modTwo k = (r+y+4*r*y) % modTwo k := by
    rw [Int.add_emod,Int.add_emod (r+y),hsum,hprod]
  unfold Compatible
  rw [heq]

theorem principal_congr_input (a x r : Int) (k : Nat)
    (hxr : x % modTwo k = r % modTwo k) : principal a k x = principal a k r := by
  have h := (compatible_congr_input a x r (principal a k x) k hxr).mp
    (principal_compatible a x k)
  have heq := (compatible_iff_principal a r (principal a k x) k).mp h
  simpa only [principal_reduced] using heq

/-- Odd a makes every positive-width principal map swap input parity. -/
theorem odd_parameter_swaps_parity (a x : Int) (k : Nat)
    (hk : 0 < k) (ha : a % 2 = 1) :
    principal a k x % 2 ≠ x % 2 := by
  have h := (compatible_iff_linear a x (principal a k x) k).mp
    (principal_compatible a x k)
  have hr := congrArg (fun t => t % modTwo 1) h
  rw [reduce_modTwo _ 1 k hk,reduce_modTwo _ 1 k hk] at hr
  change ((1+4*x)*principal a k x) % 2 = (a-x) % 2 at hr
  rw [Int.mul_emod,show (1+4*x) % 2 = 1 by omega,
    Int.one_mul,Int.emod_emod] at hr
  omega

theorem odd_parameter_no_fixed_point (a x : Int) (k : Nat)
    (hk : 0 < k) (ha : a % 2 = 1) : principal a k x ≠ x % modTwo k := by
  intro hfix
  have h := odd_parameter_swaps_parity a x k hk ha
  rw [hfix] at h
  have heq := reduce_modTwo x 1 k hk
  exact h heq

end ReverseRoutes.Principal
