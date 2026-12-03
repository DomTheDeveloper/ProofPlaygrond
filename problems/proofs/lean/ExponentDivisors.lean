import ProperFactorPredecessors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Square successors of inputs with one odd prime factor in A362684.
Source sequences: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization: Dom the Developer. -/
namespace A362684
open Finset

private def geometric (p k : ℕ) := ∑ i ∈ range k, p^i

private theorem split_geometric (p k d : ℕ) :
    geometric p (k*d) = geometric (p^k) d * geometric p k := by
  induction d with
  | zero => simp [geometric]
  | succ d ih =>
    rw [Nat.mul_succ, geometric, sum_range_add, ← geometric, ih]
    simp only [pow_add, ← mul_sum, pow_mul, geometric, sum_range_succ, add_mul]

private theorem square_mod_eight (p : ℕ) (ho : Odd p) : p^2 ≡ 1 [MOD 8] := by
  have h := Nat.odd_iff.mp ho
  have h' : (p%8)%2 = 1 := by omega
  have bound := Nat.mod_lt p (by decide : 0 < 8)
  have eq := (Nat.mod_modEq p 8).symm.pow 2
  apply eq.trans
  change (p%8)^2 % 8 = 1
  interval_cases p%8 <;> norm_num at *

private theorem sum_mod_eight (p d : ℕ) (hp : p ≡ 1 [MOD 8]) :
    geometric p d ≡ d [MOD 8] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih.add (hp.pow d)
    simpa only [geometric, sum_range_succ,one_pow] using h

/-- Any divisor of half the exponent that is 3 or 5 modulo 8 prevents a
positive square successor. The power of two is unrestricted. -/
theorem no_square_of_exponent_divisor (a p k d s : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hd : d%8=3 ∨ d%8=5) (hs : 0<s) : step (2^a*p^((2*k)*d)) ≠ s^2 := by
  intro hit
  let e := (2*k)*d
  let D := geometric (p^(2*k)) d
  have res : D ≡ d [MOD 8] := sum_mod_eight _ _ (by
    simpa only [pow_mul,one_pow] using (square_mod_eight p (hp.odd_of_ne_two ho)).pow k)
  have rem : D%8=3 ∨ D%8=5 := hd.imp (Eq.trans res ·) (Eq.trans res ·)
  have oddD : Odd D := Nat.odd_iff.mpr (by omega)
  have j : jacobiSym 2 D = -1 := by
    rw [jacobiSym.at_two oddD,ZMod.χ₈_nat_eq_if_mod_eight]
    rcases rem with h|h <;> simp [h,Nat.odd_iff.mp oddD]
  have no : ¬ IsSquare (2 : ZMod D) := by
    simpa only [Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one j
  have h := prime_power_identity a p e hp ho
  dsimp only at h
  change _ = 2+(_ : ℤ)*(geometric p e : ℕ) at h
  rw [show geometric p e = D * geometric p (2*k) from split_geometric p (2*k) d] at h
  change step (2^a*p^e) = s^2 at hit
  have nz : 2^a*p^e ≠ 0 := by have := hp.pos; positivity
  simp only [step,nz,↓reduceIte] at hit
  have pos : 0<s^2 := by positivity
  have he : 4*(↑(2^a*p^e : ℕ):ℤ)+1-((2*(2^a*p^e)).divisors.sum id:ℕ)=(s:ℤ)^2 := by
    rw [← Nat.cast_pow]; omega
  rw [he] at h
  have z := congrArg (fun n : ℤ => (n : ZMod D)) h
  push_cast at z
  rw [ZMod.natCast_self] at z
  exact no ⟨s,by linear_combination -z⟩

#print axioms no_square_of_exponent_divisor
end A362684
