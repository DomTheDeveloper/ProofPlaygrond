import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Init.Data.Nat.PowMod

namespace FactorError

/-- A truthful answer at t means the hidden integer is strictly greater than t. -/
def bisect (answer : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let t := (lo+hi)/2
    if answer t then bisect answer k (t+1) hi else bisect answer k lo t

theorem bisect_correct (answer : ℕ → Bool) (p : ℕ) (oracle : ∀ t, answer t = true ↔ t < p)
    (k lo hi : ℕ) (l : lo ≤ p) (u : p ≤ hi) (width : hi-lo < 2^k) :
    bisect answer k lo hi = p := by
  induction k generalizing lo hi with
  | zero => simp at width; unfold bisect; omega
  | succ k ih =>
    rw [pow_succ] at width
    simp only [bisect]
    split
    · rename_i h; have := (oracle _).1 h
      exact ih _ _ (by omega) u (by omega)
    · rename_i h
      have hn : ¬ (lo+hi)/2 < p := fun t => h ((oracle _).2 t)
      exact ih _ _ l (by omega) (by omega)

/-- Family of open questions. Instantiate the cost class with the chosen binary-input
machine model. The predicate itself asserts neither a predictor nor a time bound. -/
def EfficientDirectionIn (PTime : (ℕ → ℕ → Bool) → Prop) : Prop :=
  ∃ f, PTime f ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p < q →
    ∀ t, f (p*q) t = true ↔ t < p

theorem threshold_from_exact (factor : ℕ → ℕ) {p q : ℕ} (h : factor (p*q)=p) (t : ℕ) :
    decide (t < factor (p*q)) = true ↔ t < p := by simp [h]

theorem pow_shift {r a H k : ℕ} (hp : r.Prime) (unit : a.Coprime r) :
    a^(H+(r-1)*k) ≡ a^H [MOD r] := by
  have h := ((Nat.ModEq.pow_card_sub_one_eq_one hp unit).pow k).mul_left (a^H)
  simpa only [pow_add,pow_mul,one_pow,mul_one] using h

theorem halfsum_fingerprint {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p ≠ q)
    (oddp : Odd p) (oddq : Odd q) (ap : a.Coprime p) (aq : a.Coprime q) :
    Nat.powMod a ((p*q+1)/2) (p*q) = Nat.powMod a ((p+q)/2) (p*q) := by
  obtain ⟨i,hi⟩ := oddp
  obtain ⟨j,hj⟩ := oddq
  have s : (p+q)/2 = i+j+1 := by omega
  have t : (p*q+1)/2 = i+j+1+2*i*j := by
    have product : p*q+1 = 2*(i+j+1+2*i*j) := by rw [hi,hj]; ring
    omega
  have eqp : (p*q+1)/2 = (p+q)/2+(p-1)*j := by rw [s,t,hi]; simp
  have eqq : (p*q+1)/2 = (p+q)/2+(q-1)*i := by rw [s,t,hj]; simp; ring
  have pmod : a^((p*q+1)/2) ≡ a^((p+q)/2) [MOD p] := by rw [eqp]; apply pow_shift hp ap
  have qmod : a^((p*q+1)/2) ≡ a^((p+q)/2) [MOD q] := by rw [eqq]; apply pow_shift hq aq
  simpa only [Nat.powMod_def,Nat.ModEq] using
    (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr neq)).mp ⟨pmod,qmod⟩

def tableWidth (K L U V : ℕ) := (K*L-1)*U*V
def tableCost (K L a b : ℕ) := K*a+L*b

/-- Unique quotient/remainder indexing of the copies in a rectangular table. -/
theorem copy_indices (K L t : ℕ) (hL : 0<L) (ht : t<K*L) :
    t/L<K ∧ t%L<L ∧ (t/L)*L+t%L=t := by
  exact ⟨(Nat.div_lt_iff_lt_mul hL).mpr ht,Nat.mod_lt _ hL,by
    simpa [Nat.mul_comm] using Nat.div_add_mod t L⟩

theorem odd_pair_gap (i j : ℕ) (order : i≤j) :
    (i+j+1)^2=(2*i+1)*(2*j+1)+(j-i)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  simp; ring

def oddPositions (lo hi : ℕ) := (hi+1)/2-lo/2
def yearsAtRate (checks rate : ℚ) := checks/(rate*31557600)

end FactorError
