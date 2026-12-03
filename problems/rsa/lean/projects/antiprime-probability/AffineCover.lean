import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Product-only recovery for an untagged finite union of affine families. -/
namespace Antiprime.AffineCover

def affine (a u : ℕ) : ℕ := a^2*u+1

def product (a b u : ℕ) : ℕ := affine a u * affine b u

/-- The two consecutive multiples of a*b bracket the square root, even at u=0. -/
theorem decode (a b u : ℕ) (ha : 0<a) (hb : 0<b) (hab : 1<a*b) :
    (product a b u).sqrt / (a*b) = u := by
  have ha2 : 1 ≤ a^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hb2 : 1 ≤ b^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hab2 : 1 < (a*b)^2 := Nat.one_lt_pow (by decide) hab
  have hA : a^2 ≤ a^2*b^2 := by
    simpa using Nat.mul_le_mul_left (a^2) hb2
  have hB : b^2 ≤ a^2*b^2 := by
    simpa using Nat.mul_le_mul_right (b^2) ha2
  have linear := Nat.mul_le_mul_right u (Nat.add_le_add hA hB)
  have lo : u*(a*b) ≤ (product a b u).sqrt := by
    apply Nat.le_sqrt'.mpr
    unfold product affine
    nlinarith only [Nat.zero_le (a^2*u), Nat.zero_le (b^2*u)]
  have hi : (product a b u).sqrt < (u+1)*(a*b) := by
    apply Nat.sqrt_lt'.mpr
    unfold product affine
    nlinarith only [linear,hab2]
  exact Nat.le_antisymm (by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0<a*b)).mpr hi
    omega) ((Nat.le_div_iff_mul_le (by omega : 0<a*b)).mpr lo)

def candidate (n a b : ℕ) : ℕ := affine a (n.sqrt / (a*b))

def candidates (n : ℕ) : List ℕ :=
  (List.range 49).map fun i => candidate n (256^(i+1)) (257^(i+1))

theorem menu_length (n : ℕ) : (candidates n).length = 49 := by
  simp [candidates]

def accepted (n : ℕ) : List ℕ :=
  (candidates n).filter fun x => decide (1<x ∧ x<n ∧ x ∣ n)

def recover (n : ℕ) : Option ℕ := (accepted n).head?

/-- The candidate for the hidden index is always generated and validated. -/
theorem covers {d u : ℕ} (hd : 0<d) (hd49 : d≤49) (hu : 0<u) :
    affine (256^d) u ∈ accepted (product (256^d) (257^d) u) := by
  have ha : 1 < 256^d := Nat.one_lt_pow (by omega) (by decide)
  have hb : 1 < 257^d := Nat.one_lt_pow (by omega) (by decide)
  have hab : 1 < 256^d*257^d := by
    have h' := Nat.mul_le_mul (by omega : 2 ≤ 256^d) (by omega : 2 ≤ 257^d)
    omega
  have ha0 : 0 < 256^d := by omega
  have hb0 : 0 < 257^d := by omega
  have dec := decode (256^d) (257^d) u ha0 hb0 hab
  have affpos (a : ℕ) (h : 0<a) : 1<affine a u := by
    have h' := Nat.mul_pos (Nat.pow_pos h (n:=2)) hu
    unfold affine
    omega
  have h1 := affpos (256^d) ha0
  have h2 := affpos (257^d) hb0
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
    rw [show d-1+1=d by omega]
    exact congrArg (affine (256^d)) dec
  · apply decide_eq_true
    refine ⟨h1,?_,dvd_mul_right ..⟩
    simpa [product] using
      (Nat.mul_lt_mul_of_pos_left h2 (by omega : 0<affine (256^d) u))

theorem recover_sound {n x : ℕ} (hit : recover n = some x) :
    1<x ∧ x<n ∧ x ∣ n := by
  have mem : x ∈ accepted n := List.mem_of_mem_head? (show x ∈ (accepted n).head? from hit)
  exact of_decide_eq_true (List.mem_filter.mp mem).2

/-- Without the exponent as input, the search returns a verified proper divisor. -/
theorem recover_complete {d u : ℕ} (hd : 0<d) (hd49 : d≤49) (hu : 0<u) :
    let n := product (256^d) (257^d) u
    ∃ x, recover n = some x ∧ 1<x ∧ x<n ∧ x ∣ n := by
  let n := product (256^d) (257^d) u
  change ∃ x, recover n = some x ∧ 1<x ∧ x<n ∧ x ∣ n
  cases h : recover n with
  | none =>
    have emp : accepted n = [] := List.head?_eq_none_iff.mp h
    have mem : affine (256^d) u ∈ accepted n := covers hd hd49 hu
    simp [emp] at mem
  | some x => exact ⟨x,rfl,recover_sound h⟩

/-- Exact multiplication certifies the returned factor pair. -/
theorem recovers_pair {d u : ℕ} (hd : 0<d) (hd49 : d≤49) (hu : 0<u) :
    let n := product (256^d) (257^d) u
    ∃ x, recover n = some x ∧ 1<x ∧ 1<n/x ∧ x*(n/x)=n := by
  let n := product (256^d) (257^d) u
  change ∃ x, recover n = some x ∧ 1<x ∧ 1<n/x ∧ x*(n/x)=n
  obtain ⟨x,hx,h1,hn,hdiv⟩ := recover_complete hd hd49 hu
  have cert : x*(n/x)=n := (Nat.mul_comm ..).trans (Nat.div_mul_cancel hdiv)
  refine ⟨x,hx,h1,?_,cert⟩
  by_contra! hs
  have bound := Nat.mul_le_mul_left x hs
  rw [cert,Nat.mul_one] at bound
  exact (Nat.not_le_of_gt hn) bound

end Antiprime.AffineCover
