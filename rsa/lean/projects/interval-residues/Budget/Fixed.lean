import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial
namespace Budget

/-- Divisibility of every value survives repeated forward differences. -/
theorem diff_dvd (m : ℤ) (f : ℤ → ℤ) (h : ∀ x, m∣f x) (k : ℕ) (x : ℤ) :
    m ∣ (fwdDiff (1:ℤ))^[k] f x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (x+1)) (ih x)

/-- The fixed divisor of an integer polynomial divides its leading coefficient times d!. -/
theorem fixed_factorial (f : Polynomial ℤ) (m : ℤ) (h : ∀ x, m ∣ f.eval x) :
    m ∣ f.leadingCoeff * (f.natDegree.factorial:ℤ) := by
  have h₁ := diff_dvd m f.eval h f.natDegree 0
  rw [f.fwdDiff_iter_degree_eq_factorial] at h₁
  simpa using h₁

/-- The multiplier X^h handles nonunits, turning a unit-only condition into a fixed divisor. -/
theorem padded_factorial {f : Polynomial ℤ} (mon : f.Monic) (ell h : ℕ)
    (ok : ∀ x : ℤ, ¬(ell:ℤ)∣x → (ell:ℤ)^h∣f.eval x) :
    ell^h ∣ (f.natDegree+h).factorial := by
  let g : Polynomial ℤ := f*X^h
  have hg : g.Monic := mon.mul (monic_X_pow _)
  have hdeg : g.natDegree=f.natDegree+h := by
    simp [g,mon.natDegree_mul (monic_X_pow h)]
  have hd := fixed_factorial g ((ell:ℤ)^h) (fun x => by
    dsimp [g]
    simp only [eval_mul,eval_pow,eval_X]
    by_cases e : (ell:ℤ)∣x
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd e h) _
    · exact dvd_mul_of_dvd_left (ok x e) _)
  rw [hg.leadingCoeff,one_mul,hdeg] at hd
  exact_mod_cast hd

/-- A nonzero precision needs a prime at most one larger than the degree. -/
theorem prime_ceiling {f : Polynomial ℤ} (mon : f.Monic) {ell h : ℕ} (pr : ell.Prime)
    (pos : 0<h) (ok : ∀ x : ℤ, ¬(ell:ℤ)∣x → (ell:ℤ)^h∣f.eval x) :
    ell≤f.natDegree+1 := by
  have one : ∀ x : ℤ, ¬(ell:ℤ)∣x → (ell:ℤ)^1∣f.eval x := fun x hx =>
    (pow_dvd_pow _ pos).trans (ok x hx)
  have d := padded_factorial mon ell 1 one
  exact pr.dvd_factorial.mp (by simpa using d)

/-- At 2 the arithmetic progression of odd inputs gives a stronger bound than padding. -/
theorem odd_precision {f : Polynomial ℤ} (mon : f.Monic) (h : ℕ)
    (ok : ∀ x : ℤ, ¬(2:ℤ)∣x → (2:ℤ)^h∣f.eval x) :
    h≤2*f.natDegree := by
  let L : Polynomial ℤ := C 2*X+C 1
  have dl : L.natDegree=1 := natDegree_linear (by decide : (2:ℤ)≠0)
  have cl : L.leadingCoeff=2 := leadingCoeff_linear (by decide : (2:ℤ)≠0)
  have hd := fixed_factorial (f.comp L) (2^h) (fun x => by
    rw [eval_comp]
    apply ok
    simp [L])
  rw [leadingCoeff_comp (by omega : L.natDegree≠0),mon.leadingCoeff,cl,one_mul,natDegree_comp,dl,mul_one] at hd
  have hh : (2:ℕ)^h ∣ 2^f.natDegree*f.natDegree.factorial := by exact_mod_cast hd
  have bound := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hh
  rw [Nat.factorization_mul (by positivity) f.natDegree.factorial_ne_zero,
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two] at bound
  have le := Nat.factorization_factorial_le_div_pred Nat.prime_two f.natDegree
  simp at le
  omega

/-- Coarse bound uniform in both the prime and the polynomial. The notes give
    the sharper exact optimum via interpolation on successive units. -/
theorem unit_precision {f : Polynomial ℤ} (mon : f.Monic) {ell h : ℕ} (pr : ell.Prime)
    (ok : ∀ x : ℤ, ¬(ell:ℤ)∣x → (ell:ℤ)^h∣f.eval x) :
    ell*h≤4*f.natDegree := by
  by_cases two : ell=2
  · subst ell
    have := odd_precision mon h ok
    omega
  have hp := pr.two_le
  have hd := padded_factorial mon ell h ok
  have hl := (pr.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd
  have he := Nat.sub_one_mul_factorization_factorial (n:=f.natDegree+h) pr
  have hle := Nat.mul_le_mul_left (ell-1) hl
  have hh : (ell-1)*h≤f.natDegree+h := hle.trans (he ▸ Nat.sub_le ..)
  have hdiff : ell-1=(ell-2)+1 := by omega
  rw [hdiff,Nat.add_mul,one_mul] at hh
  have hk : (ell-2)*h≤f.natDegree := by omega
  have h₀ : ell≤3*(ell-2) := by omega
  calc ell*h ≤ (3*(ell-2))*h := Nat.mul_le_mul_right _ h₀
       _ = 3*((ell-2)*h) := by ring
       _ ≤ 3*f.natDegree := Nat.mul_le_mul_left 3 hk
       _ ≤ 4*f.natDegree := by omega

end Budget
