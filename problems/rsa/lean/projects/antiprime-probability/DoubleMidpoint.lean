import WeightedFermat
import Mathlib.Data.Nat.Prime.Basic

/-! The exact family for which the first doubled midpoint reaches the
designated weighted sum, with a signed difference on both sides of 2q. -/
namespace Antiprime.DoubleMidpoint

open Antiprime.FermatWindow (ceilSqrt ceil_le le_ceil_square)
open Antiprime.WeightedFermat (step step_recovers)

theorem ceil_eq_iff_previous_square {n x : ℕ} (hx : 0<x) (hi : n≤x^2) :
    ceilSqrt n=x ↔ (x-1)^2<n := by
  have le := ceil_le hi
  constructor
  · intro eq
    by_contra! h
    have hle := ceil_le h
    omega
  · intro bound
    by_contra! h
    have hle : ceilSqrt n≤x-1 := by omega
    have sq := Nat.pow_le_pow_left hle 2
    have hu := le_ceil_square n
    omega

theorem signed_identity (p q : ℤ) :
    (p+2*q-1)^2-8*p*q=(p-2*q-1)^2-8*q := by ring

theorem first_iff_gap {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    ceilSqrt (8*p*q)=p+2*q ↔ ((p:ℤ)-2*(q:ℤ)-1)^2<8*(q:ℤ) := by
  have xlo : 0<p+2*q := by omega
  have id := Antiprime.WeightedFermat.weighted_identity 1 2 p q
  have hi : 8*p*q ≤ (p+2*q)^2 := by
    simp only [one_mul] at id
    nlinarith [id]
  rw [ceil_eq_iff_previous_square xlo hi]
  have hc : ((p+2*q-1:ℕ):ℤ)=(p:ℤ)+2*q-1 := by
    push_cast [Nat.cast_sub (show 1≤p+2*q by omega)]
    rfl
  have alg := signed_identity (p:ℤ) (q:ℤ)
  constructor
  · intro h
    have hz : ((p+2*q-1:ℕ):ℤ)^2<8*(p:ℤ)*q := by exact_mod_cast h
    rw [hc] at hz
    omega
  · intro h
    have hz : ((p+2*q-1:ℕ):ℤ)^2<8*(p:ℤ)*q := by rw [hc]; omega
    exact_mod_cast hz

/-- Odd primes on the certified side of the threshold split at the first
checkpoint for multiplier 2. The formula also identifies which factor is returned. -/
theorem first_recovers {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (gap : ((p:ℤ)-2*(q:ℤ)-1)^2<8*q) :
    step (p*q) 1 2 (ceilSqrt (8*p*q)) = some (if p≤2*q then q else p) := by
  rw [(first_iff_gap hp.pos hq.pos).mpr gap]
  simpa using step_recovers hp.one_lt hq.one_lt (Nat.coprime_one_left (p*q))
    (Nat.coprime_two_left.mpr (hop.mul hoq))

end Antiprime.DoubleMidpoint
