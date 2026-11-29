import Std
import Init.Data.Nat.Sqrt.Lemmas

/-! Decoding the quadratic high word from the product alone. -/
namespace UpperWord

def lowPower (s : Nat) : Nat :=
  if s = 0 then 0 else if s % 2 = 1 then 1 else 2 * lowPower (s/2)
termination_by s
decreasing_by omega

theorem lowPower_of_odd_multiple (h u : Nat) (odd : u%2 = 1) :
    lowPower (2^h * u) = 2^h := by
  have hu : 0 < u := by omega
  induction h with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    rw [lowPower]
    simp [odd, Nat.ne_of_gt hu]
  | succ h ih =>
    have pos : 0 < 2^h*u := Nat.mul_pos (Nat.two_pow_pos h) hu
    have doub : 2^(h+1)*u = 2*(2^h*u) := by rw [Nat.pow_succ]; grind
    rw [doub, lowPower]
    have nz : 2*(2^h*u) ≠ 0 := by omega
    have par : (2*(2^h*u))%2 = 0 := by omega
    have half : (2*(2^h*u))/2 = 2^h*u := by omega
    simp only [nz, ite_false, par, Nat.zero_ne_one, half, ih, Nat.pow_succ]
    omega

theorem product_identity (H x c q : Nat) (hq : q+1 = H*(x+c)) :
    (H*x+1)*q+1 = H*(c+H*(x*(x+c))) := by
  have eqn := congrArg (fun t => (H*x+1)*t) hq
  grind

theorem sqrt_square (z : Nat) : Nat.sqrt (z*z) = z := by
  have h := Nat.sqrt_le (z*z)
  have g := Nat.lt_succ_sqrt (z*z)
  apply Nat.le_antisymm
  · apply Classical.byContradiction; intro hn
    have hh : z < Nat.sqrt (z*z) := by omega
    exact (Nat.not_lt_of_ge h) (Nat.mul_self_lt_mul_self hh)
  · apply Classical.byContradiction; intro hn
    have hh : (Nat.sqrt (z*z)).succ ≤ z := by omega
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul hh hh)) g

def decode (n : Nat) : Nat × Nat :=
  let H := lowPower (n+1)
  let c := ((n+1)/H)%H
  let w := ((n+1)/H)/H
  let x := (Nat.sqrt (c*c+4*w)-c)/2
  (H*x+1, H*(x+c)-1)

theorem decode_family (n h x c q : Nat) (hh : 0 < h)
    (hc : c < 2^h) (odd : c%2 = 1)
    (hq : q+1 = 2^h*(x+c)) (hn : n = (2^h*x+1)*q) :
    decode n = (2^h*x+1,q) := by
  let H := 2^h
  have hpos : 0 < H := Nat.two_pow_pos _
  have even : H%2 = 0 := by
    cases h with
    | zero => omega
    | succ i => simp [H, Nat.pow_succ]
  let w := x*(x+c)
  have ident : n+1 = H*(c+H*w) := hn ▸ product_identity H x c q hq
  have oddPart : (c+H*w)%2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, odd, even]; simp
  have hr : lowPower (n+1) = H := by
    rw [ident]; exact lowPower_of_odd_multiple h _ oddPart
  have hdiv : (n+1)/H = c+H*w := by rw [ident, Nat.mul_div_cancel_left _ hpos]
  have hc' : (c+H*w)%H = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hw : (c+H*w)/H = w := by rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc]; omega
  have discr : c*c+4*w = (2*x+c)*(2*x+c) := by dsimp [w]; grind
  simp only [decode, hr, hdiv, hc', hw, discr, sqrt_square]
  have hx : (2*x+c-c)/2 = x := by omega
  rw [hx]
  have second : H*(x+c)-1 = q := calc
    H*(x+c)-1 = (q+1)-1 := congrArg (fun t : Nat => t-1) hq.symm
    _ = q := by omega
  exact congrArg (fun t : Nat => (H*x+1,t)) second

theorem multiplier_example :
    decode (27*77) = (33,63) ∧ Nat.gcd 33 77 = 11 ∧ Nat.gcd 63 77 = 7 ∧
      Nat.gcd 27 77 = 1 := by
  exact ⟨decode_family (27*77) 5 1 1 63 (by decide) (by decide) (by decide)
    (by decide) (by decide), by decide, by decide, by decide⟩

theorem diagonal_mod_four (s : Nat) :
    (decode (4*s+1)).1 = (decode (4*s+1)).2 := by
  have val : 4*s+1+1 = 2^1*(2*s+1) := by omega
  have hr : lowPower (4*s+1+1) = 2 := by
    rw [val]
    exact lowPower_of_odd_multiple 1 _ (by omega)
  have hc : ((4*s+1+1)/2)%2 = 1 := by omega
  simp only [decode, hr, hc]
  omega

end UpperWord
