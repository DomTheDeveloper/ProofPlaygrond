import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! # Values missing from the proper-factor iteration
Sequence sources: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization: Dom the Developer.
The initial parity argument follows the observation credited to @nijv
and the earlier SquareReturns formalization by Dom the Developer.
-/ 
namespace A362684.MissingValues
open Finset

def step (x : ℕ) : ℕ :=
  if x = 0 then 0 else 4*x+1-(2*x).divisors.sum id

/-- The two possible shapes of a predecessor of an active even state. -/
def SquareShape (n : ℕ) : Prop := ∃ t : ℕ, n=t^2 ∨ n=2*t^2

private theorem odd_sigma_square {m : ℕ} (hm : Odd m) (hs : Odd (m.divisors.sum id)) :
    IsSquare m := by
  have nz : m ≠ 0 := by obtain ⟨s,hs⟩ := hm; omega
  have eqn := Nat.ModEq.sum (n:=2) (s:=m.divisors) (f:=id) (g:=fun _ => 1) (by
    intro d hd
    have := hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
    simpa [Nat.ModEq, Nat.odd_iff] using this)
  simp only [sum_const,smul_eq_mul,mul_one] at eqn
  change m.divisors.sum id % 2 = m.divisors.card % 2 at eqn
  have cardodd : Odd m.divisors.card := Nat.odd_iff.mpr (eqn ▸ Nat.odd_iff.mp hs)
  rw [Nat.card_divisors nz] at cardodd
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  by_cases hd : p ∣ m
  · have h := cardodd.of_dvd_nat (Finset.dvd_prod_of_mem (fun i => m.factorization i+1)
        (Nat.mem_primeFactors.mpr ⟨hp,hd,nz⟩))
    rw [Nat.odd_iff] at h
    exact Nat.even_iff.mpr (by omega)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem square_of_even_successor {x : ℕ} (ha : 0 < step x) (he : Even (step x)) :
    SquareShape x := by
  have nz : x ≠ 0 := by rintro rfl; simp [step] at ha
  obtain ⟨v,m,hm,hx⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))
  have hp : Odd ((2*x).divisors.sum id) := by
    simp only [step,nz,↓reduceIte] at ha he
    rw [Nat.even_iff] at he
    apply Nat.odd_iff.mpr; omega
  change Odd (∑ d ∈ (2*x).divisors, d) at hp
  rw [show 2*x=2^(v+1)*m by rw [hx]; ring, (hc.pow_left _).sum_divisors_mul] at hp
  obtain ⟨r,hr⟩ := odd_sigma_square hm (hp.of_dvd_nat (dvd_mul_left _ _))
  use 2^(v/2)*r
  by_cases h : v=2*(v/2)
  · left; calc
      x = (2^(v/2))^2*(r*r) := by rw [← pow_mul,hx,hr]; congr 2; omega
      _ = _ := by ring
  · right; calc
      x = 2^(v/2*2+1)*(r*r) := by rw [hx,hr]; congr 2; omega
      _ = _ := by rw [pow_succ,pow_mul]; ring



/-- Each active step from a square odd part gives a square residue
modulo the Mersenne number associated with its power of two. -/
private theorem composite_square_residue (a m : ℕ) (hm : Odd m)
    (ha : 2 < step (2^a*m^2)) :
    m^2+1 = step (2^a*m^2) + (2^(a+2)-1)*((m^2).properDivisors.sum id) := by
  have nz : m ≠ 0 := by rintro rfl; simp at hm
  have hn : 2^a*m^2 ≠ 0 := by positivity
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))
  have eqn : 2*(2^a*m^2)=2^(a+1)*m^2 := by ring
  have geo : (∑ i ∈ range (a+2), (2:ℕ)^i)+1 = 2^(a+2) := by
    clear ha hn eqn
    induction a with
    | zero => decide
    | succ a ih => rw [show a+1+2=a+2+1 by omega, sum_range_succ, add_right_comm, ih]; ring
  have ds : (2*(2^a*m^2)).divisors.sum id =
      (2^(a+2)-1)*(m^2).divisors.sum id := by
    change (∑ d ∈ (2*(2^a*m^2)).divisors, d) = _
    rw [eqn, ((hc.pow_left _).pow_right _).sum_divisors_mul,
      ← ArithmeticFunction.sigma_one_apply (2^(a+1)), ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have h := Nat.eq_sub_of_add_eq geo
    exact congrArg (fun n => n*(m^2).divisors.sum id) h
  have le : m^2 ≤ (m^2).divisors.sum id := by
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, by positivity⟩)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have mul : 2^(a+2)=4*2^a := by ring
  have u : 2^(a+2)-1+1=4*2^a := by
    have pos : 0<2^a := by positivity
    omega
  have rel : (2^(a+2)-1)*m^2 + m^2 = 4*(2^a*m^2) := by
    calc
      _ = (2^(a+2)-1+1)*m^2 := by ring
      _ = _ := by rw [u]; ring
  have hd2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m^2)
  change (m^2).divisors.sum id = (m^2).properDivisors.sum id + m^2 at hd2
  have hd3 : (m^2).properDivisors.sum id = d := by omega
  rw [hd3]
  simp only [step, ite_eq_right hn, ds, hd, Nat.mul_add] at ha ⊢
  omega

private theorem active_coprime {m M y : ℕ} (hm : 0 < m) (hM : 0 < M) (hy : 2 < y)
    (h : m^2+1=y+M*(m^2).properDivisors.sum id) : m.Coprime M := by
  by_contra bad
  let g := m.gcd M
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have gt : 1 < g := by change m.gcd M ≠ 1 at bad; change m.gcd M > 1; dsimp [g] at gp; omega
  have gm : g ∣ m^2 := dvd_trans (Nat.gcd_dvd_left m M) (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨v,hv⟩ := gm
  have vp : 0 < v := by
    by_contra! H
    have zero : v=0 := by omega
    simp [zero] at hv
    omega
  have vlt : v < m^2 := by rw [hv]; nlinarith [Nat.mul_le_mul_right v gt]
  have mem := Nat.mem_properDivisors.mpr (show v ∣ m^2 ∧ v < m^2 from ⟨⟨g,by rw [hv,mul_comm]⟩,vlt⟩)
  have le := Finset.single_le_sum (f:=id) (fun x _ => Nat.zero_le x) mem
  change v ≤ (m^2).properDivisors.sum id at le
  have bound := Nat.mul_le_mul (Nat.le_of_dvd hM (Nat.gcd_dvd_right m M)) le
  change g*v ≤ _ at bound
  omega

private theorem forbids_three {a m s : ℕ} (hm : Odd m)
    (ht : step (2^a*m^2)=3*s^2+1) (ha : 2 < step (2^a*m^2)) : False := by
  let M := 2^(a+2)-1
  have H := composite_square_residue a m hm ha
  change m^2+1 = _+M*_ at H
  have pos : 0 < 2^a := by positivity
  have scale : M+1=4*2^a := by dsimp [M]; rw [show 2^(a+2)=4*2^a by ring]; omega
  have cp := active_coprime (m:=m) (M:=M) (by obtain ⟨k,hk⟩ := hm; omega) (by omega) ha H
  rw [ht] at H
  have hz : (m:ℤ)^2=3*(s:ℤ)^2+(M:ℤ)*((m^2).properDivisors.sum id:ℕ) := by exact_mod_cast (show m^2=3*s^2+M*(m^2).properDivisors.sum id by omega)
  have j := jacobiSym.mod_left' (b:=M) (a₁:=(m:ℤ)^2) (a₂:=3*(s:ℤ)^2) (by rw [hz]; simp)
  rw [jacobiSym.sq_one' (by exact cp : (m:ℤ).gcd M=1),jacobiSym.mul_left,jacobiSym.pow_left] at j
  have h4 : M%4=3 := by omega
  have qr := jacobiSym.quadratic_reciprocity_three_mod_four (a:=3) (by decide) h4
  have hpow : 2^a%3=1 ∨ 2^a%3=2 := by
    clear * - a
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> simp [h]
  have h3 : (M:ℤ)%3=0 ∨ (M:ℤ)%3=1 := by omega
  rw [jacobiSym.mod_left (M:ℤ) 3] at qr
  change jacobiSym 3 M = -jacobiSym ((M:ℤ)%3) 3 at qr
  rcases h3 with h|h <;> rw [h] at qr <;> norm_num [jacobiSym.zero_left] at qr <;> rw [qr] at j <;> nlinarith [sq_nonneg (jacobiSym (s:ℤ) M)]

/-- For every odd natural s, no input has successor 3s²+1. -/
theorem no_even_three_square_successor {x s : ℕ} (hs : Odd s) : step x ≠ 3*s^2+1 := by
  intro he
  have sp : 0 < s := by obtain ⟨t,ht⟩ := hs; omega
  have ha : 2 < step x := by rw [he]; nlinarith
  have ev : Even (step x) := by rw [he]; exact (show Odd (3*s^2) from (by decide : Odd 3).mul (hs.pow)).add_one
  obtain ⟨t, h | h⟩ := square_of_even_successor (by omega) ev <;>
    (have tn : t ≠ 0 := by rintro rfl; simp [h,step] at ha) <;>
    obtain ⟨k,m,hm,ht⟩ := Nat.exists_eq_two_pow_mul_odd tn
  · have hx : x=2^(k*2)*m^2 := by rw [h,ht,pow_mul]; ring
    exact forbids_three hm (hx ▸ he) (hx ▸ ha)
  · have hx : x=2^(k*2+1)*m^2 := by rw [h,ht,pow_succ 2 (k*2),pow_mul]; ring
    exact forbids_three hm (hx ▸ he) (hx ▸ ha)
#print axioms no_even_three_square_successor
end A362684.MissingValues
