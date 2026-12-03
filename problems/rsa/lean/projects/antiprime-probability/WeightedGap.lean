import WeightedFermat

/-! Gap-only acceptance bounds for a public weighted Fermat menu. -/
namespace Antiprime.WeightedFermat

open Antiprime.FermatWindow (ceilSqrt le_ceil_square)

/-- Discrete curvature gives a sufficient gap bound without the rounding excess.
For B=0 it reduces to d²≤2r, where r is computed from the product and slope. -/
theorem budget_from_gap (a b p q B : ℕ) :
    let t := 4*a*b*(p*q)
    let r := ceilSqrt t
    let x := a*p+b*q
    let d := gap (a*p) (b*q)
    d^2 < (B+1)*(2*r+B+1) → x-r ≤ B := by
  let t := 4*a*b*(p*q)
  let r := ceilSqrt t
  let x := a*p+b*q
  let d := gap (a*p) (b*q)
  change d^2 < (B+1)*(2*r+B+1) → x-r ≤ B
  intro bound
  have ident : x^2=t+d^2 := weighted_identity ..
  have hi : t≤r^2 := le_ceil_square t
  by_contra! h
  have lo : r+B+1 ≤ x := by omega
  have sq := Nat.pow_le_pow_left lo 2
  nlinarith

/-- A simple sufficient condition for the first weighted checkpoint to split.
The uniform numerical threshold is 2r; particular inputs can do better through
rounding, which the exact iff in WeightedFermat.exact_window retains. -/
theorem first_point {a b p q : ℕ} (hp : 1<p) (hq : 1<q)
    (ha : a.Coprime (p*q)) (hb : b.Coprime (p*q))
    (gap_bound : (gap (a*p) (b*q))^2 ≤ 2*ceilSqrt (4*a*b*(p*q))) :
    step (p*q) a b (ceilSqrt (4*a*b*(p*q))) = some (if a*p ≤ b*q then q else p) := by
  have hi := budget_from_gap a b p q 0 (by simpa using Nat.lt_succ_of_le gap_bound)
  obtain ⟨lo,_,_⟩ := exact_window a b p q 0
  have eq : ceilSqrt (4*a*b*(p*q)) = a*p+b*q := by omega
  rw [eq,step_recovers hp hq ha hb]

end Antiprime.WeightedFermat
