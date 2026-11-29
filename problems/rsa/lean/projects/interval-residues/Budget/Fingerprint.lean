import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Init.Data.Nat.PowMod

namespace Budget

/-- Pollard's public threshold signature for the sum of distinct prime factors. -/
theorem sum_signature {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q)
    (unit : a.Coprime (p*q)) :
    Nat.powMod a (p*q+1) (p*q)=Nat.powMod a (p+q) (p*q) := by
  have id : (p*q).totient+(p+q)=p*q+1 := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr distinct),
      Nat.totient_prime hp,Nat.totient_prime hq]
    have h1 := Nat.sub_add_cancel (by have := hp.two_le; omega : 1≤p)
    have h2 := Nat.sub_add_cancel (by have := hq.two_le; omega : 1≤q)
    nlinarith only [congrArg₂ Nat.mul h1 h2,h1,h2]
  have h := (Nat.ModEq.pow_totient unit).mul_right (a^(p+q))
  simpa only [Nat.powMod_def,← id,pow_add,one_mul,Nat.ModEq] using h

/-- A group-valued signature is injective on every translate of a window
whose width is at most its order. The group may be a product of unit groups. -/
theorem signature_window {G : Type*} [Group G] (g : G) {L W s t : ℕ}
    (size : W ≤ orderOf g) (ls : L≤s) (lt : L≤t) (us : s<L+W) (ut : t<L+W)
    (same : g^s=g^t) : s=t := by
  have e : g^L*g^(s-L)=g^L*g^(t-L) := by
    simpa [← pow_add,Nat.add_sub_of_le ls,Nat.add_sub_of_le lt] using same
  have h := pow_injOn_Iio_orderOf (x:=g) (x₁:=s-L) (x₂:=t-L)
    (by change s-L<orderOf g; omega) (by change t-L<orderOf g; omega) (mul_left_cancel e)
  omega

/-- Split each dyadic sum bin into two equal integer windows of width B.
For primes separated by at least two, the true window has width at most q-1. -/
theorem half_dyadic {p q B : ℕ} (different : p+2≤q) (start : 2*B≤p+q) : B≤q-1 := by omega

/-- An exact interval query decomposes an unknown offset into a baby and a giant index.
The residual cutoff handles a partial final row and repeated powers. -/
theorem interval_giants {G : Type*} [Group G] (g y : G) (lo W step : ℕ) (positive : 0<step) :
    (∃ i<W, g^(lo+i)=y) ↔
    ∃ k j : ℕ, j<step ∧ k*step+j<W ∧ g^j=(g^(lo+k*step))⁻¹*y := by
  constructor
  · rintro ⟨i,hi,hy⟩
    have eu : i/step*step+i%step=i := by
      simpa [Nat.mul_comm] using Nat.div_add_mod i step
    refine ⟨i/step,i%step,Nat.mod_lt _ positive,lt_of_eq_of_lt eu hi,?_⟩
    apply (eq_inv_mul_iff_mul_eq).mpr
    rw [←pow_add,Nat.add_assoc,eu]
    exact hy
  · rintro ⟨k,j,_,hi,h⟩
    refine ⟨k*step+j,hi,?_⟩
    rw [←Nat.add_assoc,pow_add]
    exact (eq_inv_mul_iff_mul_eq).mp h

/-- A larger-prime row comparison is exactly a linear threshold on the sum.
Any integer B above the square root of a nonsquare semiprime exceeds its smaller prime. -/
theorem row_threshold {p q B : ℤ} (left : p<B) : B≤q ↔ B^2+p*q≤B*(p+q) := by
  constructor
  · intro h
    have pos := mul_nonneg (by omega : 0≤B-p) (by omega : 0≤q-B)
    nlinarith
  · contrapose!
    intro h
    have neg := mul_neg_of_pos_of_neg (by omega : 0<B-p) (by omega : q-B<0)
    nlinarith

end Budget
