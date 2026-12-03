import ModularSieve
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Every possible unit residue pair arises from arbitrarily large prime factors. -/
namespace Antiprime.ModularSieve

/-- The local congruence sieve on ordered factor residues is exact even when
the global inputs range only over products of distinct primes. The modulus
and its observed product residue stay fixed throughout. -/
theorem pair_realized_by_primes (m N : ℕ) [NeZero m] (hc : N.Coprime m)
    (x y : ZMod m) (hm : x*y=N) (cut : ℕ) :
    ∃ q p : ℕ, cut < q ∧ q < p ∧ q.Prime ∧ p.Prime ∧
      (q : ZMod m)=x ∧ (p : ZMod m)=y ∧ q*p ≡ N [MOD m] := by
  have hunit : IsUnit (x*y) := hm ▸ (ZMod.isUnit_iff_coprime N m).2 hc
  obtain ⟨hx,hy⟩ := IsUnit.mul_iff.mp hunit
  have primitive (u : ZMod m) (hu : IsUnit u) : u.val.Coprime m := by
    apply (ZMod.isUnit_iff_coprime u.val m).mp
    simpa using hu
  obtain ⟨q,hq,hqp,hqx⟩ := Nat.forall_exists_prime_gt_and_modEq cut
    (NeZero.ne m) (primitive x hx)
  obtain ⟨p,hp,hpp,hpy⟩ := Nat.forall_exists_prime_gt_and_modEq q
    (NeZero.ne m) (primitive y hy)
  have hqx' : (q : ZMod m)=x := by
    simpa using (ZMod.natCast_eq_natCast_iff q x.val m).mpr hqx
  have hpy' : (p : ZMod m)=y := by
    simpa using (ZMod.natCast_eq_natCast_iff p y.val m).mpr hpy
  refine ⟨q,p,hq,hp,hqp,hpp,hqx',hpy',?_⟩
  apply (ZMod.natCast_eq_natCast_iff (q*p) N m).mp
  simpa [Nat.cast_mul,hqx',hpy'] using hm

end Antiprime.ModularSieve
