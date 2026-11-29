import CarryFactor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CarryRecurrence
open Polynomial

/-- A filtered carry correction constructs the same product up to the public filter. -/
theorem filtered_lift (A : Polynomial ℤ) {a b ds ks : List ℕ}
    (h : CarryFactor.Columns 0 (CarryFactor.convolution a b) ds ks) :
    A * CarryFactor.pack X ds + (2-X) * (A * CarryFactor.pack X ks) =
      A * (CarryFactor.pack X a * CarryFactor.pack X b) := by
  rw [CarryFactor.integer_factor_polynomials h]
  ring

theorem lift_value (B : ℤ) (A F J : Polynomial ℤ) :
    (A*F+(C B-X)*J).eval B = A.eval B * F.eval B := by simp

/-- One factor in a complete product with prime absolute value evaluates to that prime. -/
theorem prime_evaluation {p : ℕ} (hp : p.Prime) (values : List ℕ)
    (h : values.prod = p) : p ∈ values := by
  induction values with
  | nil => simp at h; exact False.elim (hp.ne_one h.symm)
  | cons a as ih =>
    simp only [List.prod_cons] at h
    rcases (Nat.dvd_prime hp).mp (show a ∣ p from ⟨as.prod,h.symm⟩) with ha|ha
    · subst a
      exact List.mem_cons_of_mem _ (ih (by simpa using h))
    · simp [ha]

/-- The exact tooth branch as a comparison against the actual divisor sum. -/
theorem sigma_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ArithmeticFunction.sigma 1 (p*q) = p*q+p+q+1 := by
  have cp : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have one {r : ℕ} (hr : r.Prime) : ArithmeticFunction.sigma 1 r = 1+r := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hr)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cp,one hp,one hq]
  ring

theorem tooth_iff_sigma {q p t : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hne : q≠p) (ht : q<t) :
    t ≤ p ↔ t*(q*p+1)+t^2+q*p ≤ t*ArithmeticFunction.sigma 1 (q*p) := by
  rw [sigma_semiprime hq hp hne]
  have hq' : (0:ℤ)<(t:ℤ)-q := by omega
  constructor
  · intro h
    have hp' : (0:ℤ)≤(p:ℤ)-t := by omega
    have hh : (t:ℤ)*(q*p+1)+t^2+q*p ≤ t*(q*p+q+p+1) := by
      nlinarith [mul_nonneg hq'.le hp']
    exact_mod_cast hh
  · intro h
    by_contra! lt
    have hp' : (0:ℤ)<(t:ℤ)-p := by omega
    have hh : (t:ℤ)*(q*p+1)+t^2+q*p ≤ t*(q*p+q+p+1) := by exact_mod_cast h
    nlinarith [mul_pos hq' hp']

/-- Signed digits, least significant coefficient first. -/
def atRadix (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + B * atRadix B as

/-- Equal-length digit lists in one full residue interval give a unique representation.
Trailing zeroes can be used to match lengths for the centered interval. -/
theorem signed_digits_unique (B lower : ℤ) (hB : 0 < B) (a b : List ℤ)
    (hlen : a.length = b.length)
    (ha : ∀ x ∈ a, lower ≤ x ∧ x < lower+B)
    (hb : ∀ x ∈ b, lower ≤ x ∧ x < lower+B)
    (eq : atRadix B a = atRadix B b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      change x+B*atRadix B xs = y+B*atRadix B ys at eq
      have tails : atRadix B xs = atRadix B ys := by
        rcases lt_trichotomy (atRadix B xs) (atRadix B ys) with lt|same|gt
        · have gap : atRadix B xs + 1 ≤ atRadix B ys := by omega
          have bound := mul_le_mul_of_nonneg_left gap hB.le
          linarith only [hx.2,hy.1,eq,bound]
        · exact same
        · have gap : atRadix B ys + 1 ≤ atRadix B xs := by omega
          have bound := mul_le_mul_of_nonneg_left gap hB.le
          linarith only [hy.2,hx.1,eq,bound]
      have heads : x = y := by rw [tails] at eq; linarith
      have rest := ih ys (by simpa using hlen)
        (fun k hk => ha k (List.mem_cons_of_mem _ hk))
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) tails
      simp [heads,rest]

theorem example143 : CarryFactor.Columns 0
    (CarryFactor.convolution [1,1,0,1] [1,0,1,1])
    [1,1,1,1,0,0,0,1] [0,0,0,1,1,1,1,0] := by
  change CarryFactor.Columns 0 [1,1,1,3,1,1,1] _ _
  exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
    (.cons rfl (.flush rfl .nil)))))))

/-- A strict dual discrepancy rules out even half-unit errors on a whole support. -/
theorem band_certificate {I : Type*} (s : Finset I) (w y z : I → ℚ)
    (h : ∑ i ∈ s, w i * z i = 0)
    (gap : (∑ i ∈ s, |w i|) < |2 * ∑ i ∈ s, w i * y i|) :
    ∃ i ∈ s, 1 < |2 * (y i-z i)| := by
  by_contra! fit
  have identity : 2 * (∑ i ∈ s, w i * y i) = ∑ i ∈ s, w i * (2*(y i-z i)) := by
    calc
      _ = 2 * ((∑ i ∈ s, w i*y i) - (∑ i ∈ s, w i*z i)) := by rw [h,sub_zero]
      _ = _ := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  apply (not_lt_of_ge ?_) gap
  calc
    _ = |∑ i ∈ s, w i * (2*(y i-z i))| := congrArg abs identity
    _ ≤ ∑ i ∈ s, |w i * (2*(y i-z i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |w i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (fit i hi) (abs_nonneg (w i))

end CarryRecurrence
