import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! A public search window for the half-sum and exact factor verification. -/
namespace Antiprime.FermatWindow

def ceilSqrt (n : ℕ) : ℕ :=
  if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1

theorem le_ceil_square (n : ℕ) : n ≤ (ceilSqrt n)^2 := by
  unfold ceilSqrt
  split_ifs with h
  · exact h.ge
  · have hlt := Nat.lt_succ_sqrt n
    nlinarith

theorem ceil_le {n x : ℕ} (h : n ≤ x^2) : ceilSqrt n ≤ x := by
  have hs : n.sqrt ≤ x := by
    have hp := Nat.sqrt_le n
    nlinarith
  unfold ceilSqrt
  split_ifs with he
  · exact hs
  · by_contra! hl
    have hEq : n.sqrt = x := by omega
    have low := Nat.sqrt_le n
    rw [hEq] at low he
    exact he (by nlinarith)

def step (n x : ℕ) : Option (ℕ × ℕ) :=
  let y := (x^2 - n).sqrt
  if n ≤ x^2 ∧ y^2 = x^2-n ∧ 1 < x-y then some (x-y,x+y) else none

theorem step_sound {n x a b : ℕ} (h : step n x = some (a,b)) :
    1 < a ∧ a ≤ b ∧ a*b=n := by
  unfold step at h
  dsimp only at h
  split_ifs at h with cond
  · rcases cond with ⟨hn,hy,hg⟩
    have yy := Nat.sub_add_cancel hn
    let y := (x^2-n).sqrt
    change y^2=x^2-n at hy
    change 1<x-y at hg
    have xy : y ≤ x := by omega
    have hs : x-y+y=x := Nat.sub_add_cancel xy
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨hg, by omega, ?_⟩
    change (x-y)*(x+y)=n
    nlinarith [hs, congrArg (fun z : ℕ => z*(x+y)) hs]

/-- Write p=q+2d and x=q+d. Then x is in the explicit interval
[r, r + floor(d²/(2r))], where r is computed from n=q*p alone. -/
theorem exact_window (q d : ℕ) (hq : 1 < q) :
    let n := q*(q+2*d)
    let x := q+d
    let r := ceilSqrt n
    r ≤ x ∧ (2*r)*(x-r) ≤ d^2 ∧ step n x = some (q,q+2*d) := by
  dsimp only
  let n := q*(q+2*d)
  let x := q+d
  let r := ceilSqrt n
  have hx : n+d^2=x^2 := by dsimp [n,x]; ring
  have lo : r ≤ x := ceil_le (by omega : n ≤ x^2)
  have hi : n ≤ r^2 := le_ceil_square n
  have delta : x-r+r=x := Nat.sub_add_cancel lo
  have win : (2*r)*(x-r) ≤ d^2 := by
    have rel := congrArg (fun z : ℕ => z^2) delta
    nlinarith [sq_nonneg (x-r)]
  refine ⟨lo,win,?_⟩
  have sub : x^2-n=d^2 := by omega
  change step n x = _
  unfold step
  rw [sub,Nat.sqrt_eq']
  simp [x,hq,show n≤x^2 by omega]
  omega

/-- There is an actual hit within the promised distance from the starting half-sum. -/
theorem hit_within (q d budget : ℕ) (hq : 1 < q)
    (bound : d^2 ≤ (2 * ceilSqrt (q*(q+2*d))) * budget) :
    ∃ j ≤ budget,
      step (q*(q+2*d)) (ceilSqrt (q*(q+2*d)) + j) = some (q,q+2*d) := by
  let n := q*(q+2*d)
  let r := ceilSqrt n
  obtain ⟨lo,w,hit⟩ := exact_window q d hq
  change r ≤ q+d at lo
  change (2*r)*(q+d-r) ≤ d^2 at w
  change d^2 ≤ (2*r)*budget at bound
  have npos : 0 < n := by dsimp [n]; positivity
  have hpos : 0 < r := by
    have hh : n ≤ r^2 := le_ceil_square n
    by_contra! hz
    have : r=0 := by omega
    simp [this] at hh
    omega
  have hb := Nat.le_of_mul_le_mul_left (w.trans bound) (by omega : 0 < 2*r)
  refine ⟨q+d-r, hb, ?_⟩
  change step n (r+(q+d-r)) = _
  rw [show r+(q+d-r)=q+d by omega]
  exact hit

end Antiprime.FermatWindow
