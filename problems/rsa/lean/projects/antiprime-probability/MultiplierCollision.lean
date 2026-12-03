import WeightedFermat
import Mathlib.Data.Nat.Prime.Basic

/-! Every splitting square at one multiplier is accounted for by one of its
divisor pairs, including hits away from the original choice of a and b. -/
namespace Antiprime.WeightedFermat

/-- When a factor p divides U but the other prime q does not, the opposite
weighted root is divisible by q; the two residual coefficients multiply to m. -/
theorem classify_split {m p q U V : ℕ} (hp : 0<p) (hq : q.Prime)
    (prod : U*V=m*(p*q)) (split : U.gcd (p*q)=p) (distinct : ¬q∣p) :
    ∃ c d, c*d=m ∧ U=c*p ∧ V=d*q := by
  have hpU : p ∣ U := split ▸ Nat.gcd_dvd_left U (p*q)
  have hqU : ¬ q ∣ U := by
    intro h
    exact distinct (split ▸ Nat.dvd_gcd h (dvd_mul_left q p))
  have hqUV : q ∣ U*V := by rw [prod]; exact dvd_mul_of_dvd_right (dvd_mul_left q p) m
  have hqV := (hq.dvd_mul.mp hqUV).resolve_left hqU
  obtain ⟨c,hU⟩ := hpU
  obtain ⟨d,hV⟩ := hqV
  refine ⟨c,d,?_,by simpa [Nat.mul_comm] using hU,by simpa [Nat.mul_comm] using hV⟩
  have expr : (p*q)*(c*d)=(p*q)*m := by rw [hU,hV] at prod; nlinarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp hq.pos) expr

/-- The two integer roots divide the weighted product at any exact square.
Parity follows already from squareness modulo four. -/
theorem roots_of_square {m n x y : ℕ} (square : x^2=4*m*n+y^2) :
    let U := (x+y)/2
    let V := (x-y)/2
    U+V=x ∧ U*V=m*n := by
  have yx : y≤x := by
    by_contra! h
    have big := Nat.pow_le_pow_left (show x+1≤y by omega) 2
    nlinarith
  have rem : x%2=y%2 := by
    have mod4 := congrArg (fun z : ℕ => z%4) square
    have hx : x = 2*(x/2)+x%2 := by omega
    have hy : y = 2*(y/2)+y%2 := by omega
    have reduce (a b : ℕ) : (2*a+b)^2%4=b^2%4 := by
      rw [show (2*a+b)^2=4*(a^2+a*b)+b^2 by ring]
      simp
    change x^2%4=(4*m*n+y^2)%4 at mod4
    rw [show 4*m*n=4*(m*n) by ring,Nat.mul_add_mod_self_left] at mod4
    rw [hx,hy] at mod4
    rw [reduce,reduce] at mod4
    rcases Nat.mod_two_eq_zero_or_one x with hx' | hx' <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy' | hy' <;>
        rw [hx',hy'] at mod4 ⊢ <;> norm_num at mod4
  let U := (x+y)/2
  let V := (x-y)/2
  change U+V=x ∧ U*V=m*n
  have hs : U+V=x := by dsimp [U,V]; omega
  have hd : y+V=U := by dsimp [U,V]; omega
  refine ⟨hs,?_⟩
  rw [←hs, ←hd] at square
  nlinarith

end Antiprime.WeightedFermat
