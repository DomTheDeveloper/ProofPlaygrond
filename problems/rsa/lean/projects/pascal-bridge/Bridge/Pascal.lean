import Bridge.Cut
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic

namespace Bridge

/-- A positive integer below 2r divisible by r must be r itself. -/
private theorem only_multiple {r x : ℕ} (hx : 0<x) (hlt : x<2*r) (h : r∣x) : x=r := by
  obtain ⟨k,rfl⟩ := h
  have hk : k<2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left r hh
    omega
  have hz : k≠0 := by rintro rfl; simp at hx
  rw [show k=1 by omega, Nat.mul_one]

/-- Prime divisibility of a Pascal entry is an interval test when the length is below the prime. -/
theorem short_choose_test {r B U : ℕ} (prime : r.Prime) (hB : 0<B) (hBU : B≤U)
    (hsize : U-B+1<r) (hU : U<2*r) :
    r ∣ U.choose (U-B+1) ↔ B≤r ∧ r≤U := by
  let k := U-B+1
  have hr : ¬r ∣ k.factorial := fun d => (Nat.not_le.mpr hsize) (prime.dvd_factorial.mp d)
  have he : B+k-1=U := by dsimp [k]; omega
  have htest := prime.dvd_ascFactorial_iff (k:=B) (n:=k)
  rw [Nat.ascFactorial_eq_factorial_mul_choose',he,prime.dvd_mul,or_iff_right hr] at htest
  apply htest.trans
  constructor
  · rintro ⟨i,hi,di⟩
    have up : B+i≤U := by dsimp [k] at hi; omega
    have eq := only_multiple (by omega : 0<B+i) (lt_of_le_of_lt up hU) di
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨r-B,by dsimp [k]; omega,?_⟩
    rw [show B+(r-B)=r by omega]

/-- Under the displayed bounds the gcd of one Pascal entry with pq is exactly q or 1. -/
theorem pascal_cut {p q B U : ℕ} (pp : p.Prime) (pq : q.Prime) (hlt : p<q)
    (left : p<B) (nonempty : B≤U) (upper : q≤U) (narrow : U<2*p) :
    Nat.gcd (p*q) (U.choose (U-B+1)) = if B≤q then q else 1 := by
  have hB : 0<B := by omega
  have hsmall : U-B+1<p := by omega
  have hp := short_choose_test pp hB nonempty hsmall narrow
  have hq := short_choose_test pq hB nonempty (r:=q) (by omega) (by omega)
  have hpc := pp.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬B≤p) (hp.mp h).1)
  split
  next hb => exact Nat.gcd_mul_of_coprime_of_dvd hpc (hq.mpr ⟨hb,upper⟩)
  next hb =>
    have hqc := pq.coprime_iff_not_dvd.mpr (fun h => hb (hq.mp h).1)
    exact Nat.Coprime.mul_left hpc hqc

/-- A single explicitly specified Pascal entry has gcd exactly the larger prime for every
    pair of distinct primes within a factor of two of each other. -/
theorem balanced_pascal {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hpq : p<q) (bal : q<2*p) :
    let N := p*q
    let U := (2*N).sqrt
    Nat.gcd N (U.choose (U-(N.sqrt+1)+1)) = q := by
  have hp₂ := pp.two_le
  have h₁ : p<(p*q).sqrt+1 := by
    have := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p hpq.le)
    omega
  have h₂ : (p*q).sqrt+1≤q := by
    have := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right hpq (by omega : 0<q))
    omega
  have h₃ : q≤(2*(p*q)).sqrt := by
    apply Nat.le_sqrt.mpr
    have h := Nat.mul_le_mul_right q bal.le
    nlinarith
  have h₄ : (2*(p*q)).sqrt<2*p := by
    apply Nat.sqrt_lt.mpr
    have h := Nat.mul_lt_mul_of_pos_left bal (by omega : 0<2*p)
    nlinarith
  simpa [h₂] using pascal_cut pp pq hpq h₁ (h₂.trans h₃) h₃ h₄

/-- The equivalent symmetric Pascal entry has both indices given by public square roots. -/
theorem balanced_entry {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (h : p<q) (bal : q<2*p) :
    Nat.gcd (p*q) (((2*(p*q)).sqrt).choose ((p*q).sqrt)) = q := by
  let a := (p*q).sqrt
  let b := (2*(p*q)).sqrt
  have hab : a+1≤b := by
    have h₁ := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right h (by omega : 0<q))
    have h₂ : q≤b := by
      apply Nat.le_sqrt.mpr
      have := Nat.mul_le_mul_right q bal.le
      nlinarith
    dsimp [a]; omega
  have hc := balanced_pascal pp pq h bal
  change Nat.gcd (p*q) (b.choose (b-(a+1)+1))=q at hc
  rwa [show b-(a+1)+1=b-a by omega, Nat.choose_symm (by omega : a≤b)] at hc

/-- Whenever the folding degree r is at most U-q+1, every cyclic class already
    contains a coefficient coprime to the product, at its own least index j. -/
theorem initial_units {p q U r : ℕ} (pp : p.Prime) (pq : q.Prime) (hlt : p<q) (upper : q≤U)
    (narrow : U<2*p) (hr : r≤U-q+1) (j : ℕ) (hj : j<r) :
    Nat.gcd (p*q) (U.choose j)=1 := by
  by_cases zero : j=0
  · simp [zero]
  · let B := U-j+1
    have he : q<B := by dsimp [B]; omega
    have hb : B≤U := by dsimp [B]; omega
    have eq := pascal_cut pp pq hlt (lt_trans hlt he) hb upper narrow
    rw [if_neg (by omega : ¬B≤q),show U-B+1=j by dsimp [B]; omega] at eq
    exact eq

end Bridge
