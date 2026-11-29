module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite arithmetic behind the two separately weighted constraints in the decoding lattice. -/
public section

namespace Factoring.Query
open Finset

def credit (s a : ℕ) := a^2/s
def windowBits (b s a u : ℕ) := u^2/b + credit s a - 3
def abundanceBudget (b s a : ℕ) := (b+3)/4 - credit s a
def bandBlocks (b s a u : ℕ) := 2^(u-windowBits b s a u)

/-- Cost of rounding one optimal lattice multiplicity down to an integer. -/
theorem roundedWeight (B d u : ℕ) (hB : 0 < B) :
    let t := d*u/B
    d^2*(u^2/B) + B*t*(t+1) ≤ 2*d*t*u+B+d*u := by
  let t := d*u/B
  let r := d*u%B
  have split : B*t+r = d*u := by dsimp [t,r]; exact Nat.div_add_mod (d*u) B
  have rm : r ≤ B := (Nat.mod_lt _ hB).le
  have rr := Nat.pow_le_pow_left rm 2
  have bt : B*t ≤ d*u := by omega
  have bbt := Nat.mul_le_mul_left B bt
  have low : B*(u^2/B) ≤ u^2 := Nat.mul_div_le _ _
  have dl := Nat.mul_le_mul_left (d^2) low
  have ident : (d*u)^2 + (B*t)^2 = 2*(d*u)*(B*t)+r^2 := by rw [← split]; ring
  change d^2*(u^2/B)+B*t*(t+1) ≤ 2*d*t*u+B+d*u
  apply Nat.le_of_mul_le_mul_left _ hB
  nlinarith only [ident,rr,bbt,dl]

/-- Integer inequality implying the strict LLL/vanishing margin even after using
    log_2(d) ≤ d and d-1 ≤ d. The case h=0 can be checked by division directly. -/
theorem latticeMargin (b s u a h : ℕ) (hb : 0<b) (hs : 0<s) (hu : u≤b) (ha : a≤s)
    (dim : 2 < b+s) (cap : h+3 ≤ u^2/b+credit s a) :
    let d := b+s
    let t := d*u/b
    let v := d*a/s
    3*d^2 + 2*h*d^2 + 2*(b*t*(t+1)+s*v*(v+1)) < 4*d*(t*u+v*a) := by
  let d := b+s
  let t := d*u/b
  let v := d*a/s
  have left := roundedWeight b d u hb
  have right := roundedWeight s d a hs
  change d^2*(u^2/b)+b*t*(t+1) ≤ 2*d*t*u+b+d*u at left
  change d^2*(a^2/s)+s*v*(v+1) ≤ 2*d*v*a+s+d*a at right
  unfold credit at cap
  have floorCharge := Nat.mul_le_mul_left (d^2) cap
  have combined : u+a ≤ d := Nat.add_le_add hu ha
  have widthCharge := Nat.mul_le_mul_left d combined
  have positive : 2*d < d^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right dim (by dsimp [d]; omega)
  have hd : b+s = d := rfl
  change 3*d^2 + 2*h*d^2 + 2*(b*t*(t+1)+s*v*(v+1)) < 4*d*(t*u+v*a)
  nlinarith only [left,right,floorCharge,widthCharge,positive,hd]

theorem quarter (b u : ℕ) (hb : 0<b) : u ≤ u^2/b+(b+3)/4 := by
  by_contra! miss
  have hfloor := Nat.lt_mul_div_succ (u^2) hb
  have ceil4 : b ≤ 4*((b+3)/4) := by omega
  have side := Nat.mul_le_mul_right b ceil4
  have length := Nat.mul_le_mul_right b (show u^2/b+1+(b+3)/4 ≤ u by omega)
  have square : 4*b*u ≤ b^2+4*u^2 := by
    zify
    nlinarith only [sq_nonneg ((b:ℤ)-2*(u:ℤ))]
  nlinarith only [hfloor,side,length,square]

/-- The local window count in each dyadic band is at most eight buckets per oracle leaf. -/
theorem bandCap (b s a u : ℕ) (hb : 0<b) :
    bandBlocks b s a u ≤ 8*2^(abundanceBudget b s a) := by
  have hk := quarter b u hb
  unfold bandBlocks windowBits abundanceBudget
  let E := credit s a
  change 2^(u-(u^2/b+E-3)) ≤ 8*2^((b+3)/4-E)
  have e : u-(u^2/b+E-3) ≤ 3+((b+3)/4-E) := by omega
  simpa [pow_add] using Nat.pow_le_pow_right (by decide : 0 < 2) e

theorem totalCap (b s a : ℕ) (hb : 0<b) (bands : Finset ℕ) :
    ∑ u ∈ bands, bandBlocks b s a u ≤ (8*bands.card)*2^(abundanceBudget b s a) := by
  calc _ ≤ ∑ _u ∈ bands, 8*2^(abundanceBudget b s a) :=
         Finset.sum_le_sum fun u _ => bandCap b s a u hb
       _ = _ := by simp [Nat.mul_comm,Nat.mul_assoc]

/-- Multiplicity separation cannot worsen the ideal logarithmic radius. -/
theorem splitGain {b s u a : ℚ} (hb : 0<b) (hs : 0<s) :
    (u^2/b+a^2/s) - (u+a)^2/(b+s) = (s*u-b*a)^2/(b*s*(b+s)) := by
  have sum : b+s ≠ 0 := ne_of_gt (add_pos hb hs)
  field_simp [hb.ne',hs.ne',sum]
  ring

#print axioms Factoring.Query.latticeMargin
#print axioms Factoring.Query.totalCap
#print axioms Factoring.Query.splitGain
end Factoring.Query
