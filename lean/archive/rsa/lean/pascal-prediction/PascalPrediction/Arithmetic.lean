import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace PascalPrediction.Arithmetic

/-- Arithmetic coordinate valid for any ordered odd factors. Its identification
with the half-row count has the additional strict balance hypothesis. -/
def word (p q : ℕ) := p-(q-1)/2
def halfCount (n : ℕ) := ((Finset.range ((n+1)/2)).filter
  (fun j ↦ ¬ n ∣ n.choose j)).card

theorem word_eqn {p q : ℕ} (order : q ≤ p) (odd : q%2=1) :
    2*word p q + q = 2*p+1 := by
  unfold word
  omega

theorem root_eqn {p q : ℕ} (order : q ≤ p) (odd : q%2=1) :
    (q:ℤ)^2+(2*(word p q : ℤ)-1)*q = 2*(p:ℤ)*q := by
  have h : 2*(word p q : ℤ)+(q:ℤ)=2*(p:ℤ)+1 := by
    exact_mod_cast word_eqn order odd
  linear_combination (q:ℤ)*h

theorem gap_mod_eight {p q : ℕ} (hn : (p*q)%8=5) :
    p%8=(q%8+4)%8 := by
  have H := hn
  rw [Nat.mul_mod] at H
  have hp := Nat.mod_lt p (by decide : 0 < 8)
  have hq := Nat.mod_lt q (by decide : 0 < 8)
  interval_cases a : p%8 <;> interval_cases b : q%8 <;> simp_all

theorem midpoint_identity {p q a h : ℤ} (hp : p=a+h) (hq : q=a-h) :
    a^2-p*q=h^2 := by rw [hp,hq]; ring

/-- If every square in a midpoint interval has been excluded, an actual
factorization with midpoint at least start has to lie beyond the interval. -/
theorem after_scan {n start length a h : ℤ} (ha : start ≤ a)
    (hsq : a^2-n=h^2)
    (scan : ∀ i : ℤ, 0 ≤ i → i < length → ∀ v : ℤ, (start+i)^2-n ≠ v^2) :
    start+length ≤ a := by
  by_contra! hb
  have hc := scan (a-start) (by omega) (by omega) h
  exact hc (by simpa using hsq)

theorem gap_bound {n a next h : ℤ} (hn : 0 ≤ next) (ha : next ≤ a)
    (hf : a^2-n=h^2) : next^2-n ≤ h^2 := by nlinarith [sq_nonneg (a-next), mul_nonneg hn (sub_nonneg.mpr ha)]

theorem modular_square_necessary {v u : ℤ} (m : ℤ) (h : v=u^2) :
    v%m=(u%m)^2%m := by rw [h, pow_two, pow_two, Int.mul_emod]

/-- The linear coefficient of the difference of the two root equations is odd
when both roots are odd. A power of two dividing the product then divides the
root difference. This proves uniqueness for every modulus and odd n or even n. -/
theorem root_difference {n c x y : ℤ} {k : ℕ}
    (hx : (2:ℤ)^k ∣ x^2+(2*c-1)*x-2*n)
    (hy : (2:ℤ)^k ∣ y^2+(2*c-1)*y-2*n)
    (hunit : IsCoprime ((2:ℤ)^k) (x+y+(2*c-1))) :
    (2:ℤ)^k ∣ x-y := by
  have hd := dvd_sub hx hy
  have factor : (2:ℤ)^k ∣ (x-y)*(x+y+(2*c-1)) := by
    convert hd using 1 <;> ring
  obtain ⟨u,v,huv⟩ := hunit
  obtain ⟨s,hs⟩ := factor
  refine ⟨u*(x-y)+v*s, ?_⟩
  linear_combination v*hs-(x-y)*huv

#print axioms word_eqn
#print axioms root_difference
#print axioms after_scan
end PascalPrediction.Arithmetic
