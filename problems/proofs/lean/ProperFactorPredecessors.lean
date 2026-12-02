import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! # Prime-power predecessors of twice-prime targets plus two
Source sequence: Kevin L. Schwartz and Christian N. K. Anderson (see OEIS A362681,
A362684). Mathematical work and formalization: Dom the Developer, with Codex.
This file proves a classification of predecessors for all parameter values.
-/
namespace A362684
open Finset
open scoped BigOperators

/-- The proper-factor step, with negative results clipped at zero. -/
def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4 * x + 1 - (2 * x).divisors.sum id

/-- Over the integers the step on a power of two times an odd prime power
admits an exact factorization after subtracting two. -/
theorem prime_power_identity (a p e : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let n := 2^a * p^e
    4 * (n : ℤ) + 1 - ((2*n).divisors.sum id : ℕ) =
      2 + ((p : ℤ) - 4 * (2:ℤ)^a) * ↑(∑ i ∈ range e, p^i) := by
  dsimp only
  have hc : Nat.Coprime (2^(a+1)) (p^e) :=
    ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hodd)).pow_left _ |>.pow_right _
  have two : (∑ i ∈ range (a+1+1), (2:ℕ)^i) + 1 = 4*2^a := by
    clear hc
    induction a with
    | zero => decide
    | succ a ih =>
      rw [sum_range_succ (n := a+1+1)]
      rw [add_right_comm, ih]
      ring
  have geom : (p:ℤ)^e = 1 + ((p:ℤ)-1) * ↑(∑ i ∈ range e, p^i) := by
    clear hc
    induction e with
    | zero => simp
    | succ e ih => rw [sum_range_succ, Nat.cast_add, Nat.cast_pow, pow_succ]; linear_combination ih
  have hn : 2*(2^a*p^e) = 2^(a+1)*p^e := by ring
  rw [hn]
  change 4 * ((2^a*p^e : ℕ) : ℤ) + 1 - ↑(∑ d ∈ (2^(a+1)*p^e).divisors, d) = _
  rw [hc.sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.sigma_one_apply_prime_pow hp, sum_range_succ (n := e)]
  have tw : (↑(∑ i ∈ range (a+1+1), (2:ℕ)^i) : ℤ) + 1 = 4*(2:ℤ)^a := by exact_mod_cast two
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination geom - ((p:ℤ)^e+↑(∑ i ∈ range e, p^i))*tw

private def series (p e : ℕ) := ∑ i ∈ range e, p^i

private theorem series_pair (p k : ℕ) : p+1 ∣ series p (2*k) := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+p^(2*k), ?_⟩
    change (∑ i ∈ range (2*k+1+1), p^i) = _
    unfold series at hb
    rw [sum_range_succ, sum_range_succ, hb, pow_succ]
    ring

private theorem series_divisor_of_even {p e : ℕ} (hp : Odd p) (he : Even (series p e)) :
    p+1 ∣ series p e := by
  let k := e/2
  have hk : e = 2*k ∨ e = 2*k+1 := by dsimp [k]; omega
  rcases hk with h|h
  · rw [h]; exact series_pair p k
  · rw [h] at he
    obtain ⟨b,hb⟩ := series_pair p k
    have ho := hp.pow (n := 2*k)
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := ho
    obtain ⟨w,hw⟩ := he
    change (∑ i ∈ range (2*k+1), p^i) = _ at hw
    unfold series at hb
    rw [sum_range_succ, hb, hv, hu] at hw
    ring_nf at hw
    omega

private theorem series_ne_two {p e : ℕ} (hp : 2 ≤ p) : series p e ≠ 2 := by
  match e with
  | 0 => simp [series]
  | 1 => simp [series]
  | e+2 =>
    have h : series p 2 ≤ series p (e+2) :=
      sum_le_sum_of_subset (range_mono (by omega))
    have h2 : series p 2 = 1+p := by simp [series, sum_range_succ]
    omega

/-- Complete classification of predecessors with odd prime-power part
of any target two greater than twice an odd prime. -/
theorem twice_prime_predecessor (a p e q : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hq : q.Prime) (hqodd : q ≠ 2) :
    step (2^a*p^e) = 2+2*q ↔ a=0 ∧ p=5 ∧ e=2 ∧ q=3 := by
  constructor
  · intro hit
    let u := 2^a
    let s := series p e
    have hu : 0 < u := by dsimp [u]; positivity
    have hq2 := hq.two_le
    have hpo := hp.odd_of_ne_two hodd
    have hn : 2^a*p^e ≠ 0 := by have := hp.pos; positivity
    simp only [step, hn, ↓reduceIte] at hit
    have hf := prime_power_identity a p e hp hodd
    dsimp only at hf
    have signed : 4*((2^a*p^e : ℕ) : ℤ)+1-↑((2*(2^a*p^e)).divisors.sum id) =
        2+2*(q:ℤ) := by omega
    rw [signed] at hf
    change 2+2*(q:ℤ) = 2+((p:ℤ)-4*(u:ℕ))*(s:ℤ) at hf
    have hgt : 4*u < p := by
      by_contra! hc
      have hz : (p:ℤ)-4*(u:ℤ) ≤ 0 := by omega
      have := mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg s : (0:ℤ) ≤ s)
      omega
    let d := p-4*u
    have hd : 0 < d := by dsimp [d]; omega
    have hprod : 2*q = d*s := by
      have heq : (d:ℤ) = (p:ℤ)-4*u := by dsimp [d]; omega
      exact_mod_cast (show (2:ℤ)*q = (d:ℤ)*s by rw [heq]; omega)
    have hdo : Odd d := by obtain ⟨v,hv⟩ := hpo; exact ⟨v-2*u,by dsimp [d]; omega⟩
    have hdq : d ∣ q := (Nat.coprime_two_right.mpr hdo).dvd_of_dvd_mul_left
      (show d ∣ 2*q from ⟨s,hprod⟩)
    have hd1 : d=1 := by
      rcases (Nat.dvd_prime hq).mp hdq with h|h
      · exact h
      · rw [h, mul_comm 2 q] at hprod
        have := Nat.eq_of_mul_eq_mul_left hq.pos hprod
        exact False.elim (series_ne_two hp.two_le this.symm)
    have hpform : p = 4*u+1 := by dsimp [d] at hd1; omega
    rw [hd1,one_mul] at hprod
    have hseries := series_divisor_of_even hpo (show Even (series p e) from ⟨q,by change s=q+q; omega⟩)
    obtain ⟨v,hv⟩ := hseries
    change s = (p+1)*v at hv
    rw [hpform] at hv
    have hdiv : 2*u+1 ∣ q := ⟨v,by nlinarith [hprod,hv]⟩
    have hqform : q=2*u+1 := by
      rcases (Nat.dvd_prime hq).mp hdiv with h|h <;> omega
    have mod3 : u%3 ≠ 0 := by
      intro h
      have h' := (Nat.dvd_iff_mod_eq_zero).2 h
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h')
    have hu1 : u=1 := by
      by_cases h : u%3=1
      · have div : 3 ∣ q := (Nat.dvd_iff_mod_eq_zero).2 (by omega)
        rcases (Nat.dvd_prime hq).mp div with hh|hh <;> omega
      · have div : 3 ∣ p := (Nat.dvd_iff_mod_eq_zero).2 (by omega)
        rcases (Nat.dvd_prime hp).mp div with hh|hh <;> omega
    have ha : a=0 := by
      cases a with
      | zero => rfl
      | succ a => change 2^(a+1)=1 at hu1; rw [pow_succ] at hu1; omega
    have hp5 : p=5 := by omega
    have hq3 : q=3 := by omega
    have he2 : e=2 := by
      have hs : series 5 e=6 := by rw [← hp5]; change s=6; omega
      by_cases h : 3 ≤ e
      · have hm : series 5 3 ≤ series 5 e := sum_le_sum_of_subset (range_mono h)
        have h3 : series 5 3 = 31 := by decide
        omega
      · interval_cases e <;> norm_num [series, sum_range_succ] at *
    exact ⟨ha,hp5,he2,hq3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide
#print axioms prime_power_identity
#print axioms twice_prime_predecessor
end A362684
