module

public import LatticeSupport.RankOne
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The exact minimum in the integral coefficient model of the ramified
ideal. The paper identifies this polynomial model with the ideal itself. -/
@[expose] public section
namespace LatticeSupport.RationalBase

open Polynomial LatticeSupport.RankOne

def energy (f : Polynomial ℤ) : ℤ := ∑ k ∈ f.support, (f.coeff k)^2

noncomputable def red (f : Polynomial ℤ) : BinPoly := f.map (Int.castRingHom (ZMod 2))

def energies (n j : ℕ) : Set ℤ :=
  {e | ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree < 2*2^n ∧
    (X+1)^j ∣ red f ∧ energy f = e}

private theorem weight_le (f : Polynomial ℤ) : (f.support.card : ℤ) ≤ energy f := by
  calc
    _ = ∑ _k ∈ f.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun k hk => by
      have h := (mem_support_iff.mp hk)
      have := mul_self_pos.mpr h
      nlinarith)

private theorem zero_red (f : Polynomial ℤ) (hf : f ≠ 0) (hr : red f = 0) :
    4 ≤ energy f := by
  obtain ⟨k,hk⟩ := support_nonempty.mpr hf
  have eqc := congrArg (fun p : BinPoly => p.coeff k) hr
  have eqz : ((f.coeff k : ℤ) : ZMod 2) = 0 := by simpa [red,coeff_map] using eqc
  have hp : f.coeff k ≠ 1 := by intro h; simp [h] at eqz
  have hn : f.coeff k ≠ -1 := by intro h; simp [h] at eqz
  have nz := mem_support_iff.mp hk
  have wide : f.coeff k ≤ -2 ∨ 2 ≤ f.coeff k := by omega
  have four : 4 ≤ (f.coeff k)^2 := by
    rcases wide with h | h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show f.coeff k-2 ≤ 0 by omega) (show f.coeff k + 2 ≤ 0 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ f.coeff k-2 by omega) (show 0 ≤ f.coeff k+2 by omega)]
  exact four.trans (Finset.single_le_sum (f := fun t => (f.coeff t)^2)
    (fun i _ => sq_nonneg (f.coeff i)) hk)

private theorem const_energy (c : ℤ) (hc : c ≠ 0) : energy (C c) = c^2 := by
  rw [energy,support_C hc, Finset.sum_singleton]
  simp
private theorem one_energy : energy 1 = 1 := by simpa using const_energy 1 one_ne_zero
private theorem two_energy : energy (C 2) = 4 := by rw [const_energy 2 (by decide)]; decide
private theorem pair_energy (m : ℕ) (hm : 0 < m) :
    energy ((X : Polynomial ℤ)^m + 1) = 2 := by
  have h : ((X : Polynomial ℤ)^m+1).support = {m,0} := by
    ext k
    by_cases hk : k=m <;> by_cases h0 : k=0 <;>
      simp_all [mem_support_iff, coeff_X_pow,coeff_one,eq_comm]
  simp [energy,h,hm.ne',Ne.symm hm.ne',coeff_X_pow,coeff_one]

/-- For every power-of-two degree 2 * 2^n, all valuation regimes are attained.
The squared minima for j=0, 1 ≤ j ≤ 2^n and 2^n < j are 1, 2, and 4. -/
theorem exact_minimum (n j : ℕ) (_range : j < 2*2^n) :
    IsLeast (energies n j) (if j = 0 then 1 else if j ≤ 2^n then 2 else 4) := by
  have hm : 0 < 2^n := by positivity
  have deg_pair : ((X : Polynomial ℤ)^(2^n)+1).natDegree = 2^n := by
    simpa only [map_one] using (natDegree_X_pow_add_C (R := ℤ) (n := 2^n) (r := 1))
  have nz_pair : (X : Polynomial ℤ)^(2^n)+1 ≠ 0 := by
    intro h; simp [h] at deg_pair; omega
  by_cases j0 : j=0
  · simp only [ite_eq_left j0]
    constructor
    · exact ⟨1,one_ne_zero,by simp,by simp [j0],one_energy⟩
    · rintro _ ⟨f,hf,_,_,rfl⟩
      have pos := Finset.card_pos.mpr (support_nonempty.mpr hf)
      exact (show (1:ℤ) ≤ (f.support.card:ℤ) by exact_mod_cast pos).trans (weight_le f)
  · simp only [ite_eq_right j0]
    by_cases mid : j ≤ 2^n
    · rw [ite_eq_left mid]
      constructor
      · refine ⟨X^(2^n)+1,nz_pair,by omega,?_,pair_energy _ hm⟩
        simp only [red,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
        rw [← frobenius_half n]
        exact pow_dvd_pow _ mid
      · rintro _ ⟨f,hf,_,divides,rfl⟩
        by_cases hz : red f = 0
        · linarith [zero_red f hf hz]
        · have dv : (X : BinPoly)+1 ∣ (X+1)^j := dvd_pow_self _ j0
          have h := weight_at_least_two _ hz (dv.trans divides)
          have hc := Finset.card_le_card (support_map_subset (Int.castRingHom (ZMod 2)) f)
          change (red f).support.card ≤ f.support.card at hc
          exact (show (2:ℤ) ≤ (f.support.card:ℤ) by exact_mod_cast h.trans hc).trans (weight_le f)
    · rw [ite_eq_right mid]
      constructor
      · exact ⟨C 2,by norm_num,by simp,by
          have h : red (C 2) = 0 := by
            change (C (2 : ℤ)).map _ = 0
            rw [map_C]
            rw [show ((Int.castRingHom (ZMod 2)) 2) = 0 by decide, map_zero]
          rw [h]; exact dvd_zero _,two_energy⟩
      · rintro _ ⟨f,hf,deg,divides,rfl⟩
        by_cases hz : red f = 0
        · exact zero_red f hf hz
        · have dr : (red f).natDegree ≤ f.natDegree := natDegree_map_le
          have h := high_code_weight (red f) n j (by omega) (dr.trans_lt deg) hz divides
          have hc := Finset.card_le_card (support_map_subset (Int.castRingHom (ZMod 2)) f)
          change (red f).support.card ≤ f.support.card at hc
          exact (show (4:ℤ) ≤ (f.support.card:ℤ) by exact_mod_cast h.trans hc).trans (weight_le f)

end LatticeSupport.RationalBase
