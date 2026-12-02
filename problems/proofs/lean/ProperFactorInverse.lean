import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Exact inverse of the proper-factor step for a prescribed cofactor.
OEIS A362681 and A362684: Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer.
-/
namespace ProperFactorInverse
open Finset

def sigma (m : ℕ) := m.divisors.sum id
def step (n : ℕ) := if n = 0 then 0 else 4*n+1-sigma (2*n)
def indexNumber (c y : ℕ) := y-1+sigma (2*c)
def defect (c y p : ℕ) : ℤ := ((p:ℤ)-1)*((y:ℤ)-1)-sigma (2*c)
def coeff (c p : ℕ) : ℤ := 4*(c:ℤ)*((p:ℤ)-1)-(p:ℤ)*sigma (2*c)
def exponent (c y p : ℕ) := (defect c y p).natAbs.factorization p

private theorem geom (p k : ℕ) :
    ((p:ℤ)-1)*↑(∑ i ∈ range k, p^i) = (p:ℤ)^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_add, Nat.cast_pow, pow_succ]
    linear_combination ih

theorem clearing {c p e y : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hcop : ¬p ∣ 2*c) (hy : 0 < y) (hit : step (c*p^e) = y) :
    defect c y p = coeff c p * (p:ℤ)^e := by
  have h0 : c*p^e ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hp.ne_zero)
  simp only [step, h0, ↓reduceIte] at hit
  have signed : (y:ℤ) = 4*((c*p^e : ℕ):ℤ)+1-↑(sigma (2*(c*p^e))) := by omega
  have co := hp.coprime_pow_of_not_dvd (m := e) hcop
  have ds : sigma (2*(c*p^e)) = sigma (2*c)*(∑ i ∈ range (e+1), p^i) := by
    unfold sigma
    rw [← mul_assoc]
    change (∑ d ∈ ((2*c)*p^e).divisors, d) = _ * _
    rw [co.sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply (p^e),
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    rfl
  rw [ds] at signed
  simp only [Nat.cast_pow,Nat.cast_mul] at signed
  unfold defect coeff
  rw [signed]
  have h := geom p (e+1)
  rw [pow_succ] at h
  linear_combination -(sigma (2*c):ℤ)*h

private theorem coeff_unit {c p : ℕ} (hp : p.Prime) (hcop : ¬p ∣ 2*c) :
    ¬(p:ℤ) ∣ coeff c p := by
  intro h
  obtain ⟨k,hk⟩ := h
  have h4 : (p:ℤ) ∣ (4:ℤ)*c := by
    refine ⟨4*c-sigma (2*c)-k, ?_⟩
    unfold coeff at hk
    linear_combination -hk
  have hnat : p ∣ 4*c := by exact_mod_cast h4
  rw [show 4*c = 2*(2*c) by ring] at hnat
  rcases hp.dvd_mul.mp hnat with h2|hd
  · exact hcop (dvd_mul_of_dvd_left h2 c)
  · exact hcop hd

theorem recover {c p e y : ℕ} (hc : c ≠ 0) (hp : p.Prime) (hcop : ¬p ∣ 2*c)
    (he : 0 < e) (hy : 2 < y) (hit : step (c*p^e)=y) :
    p ∣ indexNumber c y ∧ exponent c y p = e := by
  have h := clearing hc hp hcop (by omega) hit
  have hu := coeff_unit hp hcop
  have hz : coeff c p ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
  have d : (p:ℤ) ∣ defect c y p := by
    rw [h]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  constructor
  · obtain ⟨k,hk⟩ := d
    have hi : ((indexNumber c y:ℕ):ℤ) = (y:ℤ)-1+sigma (2*c) := by
      unfold indexNumber; omega
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(y:ℤ)-1-k,?_⟩
    rw [hi]; unfold defect at hk
    linear_combination -hk
  · unfold exponent
    rw [h,Int.natAbs_mul,Int.natAbs_pow]
    change ((coeff c p).natAbs * p^e).factorization p = _
    rw [Nat.factorization_mul (by simpa using hz) (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply,Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd (fun h' => hu (Int.natCast_dvd.mpr h')),zero_add]

/-- Finite list of all (prime, exponent) descriptions over the fixed cofactor. -/
def inverse (c y : ℕ) : Finset (ℕ × ℕ) :=
  (((indexNumber c y).primeFactors.filter fun p =>
      ¬p ∣ 2*c ∧ 0 < exponent c y p ∧ step (c*p^(exponent c y p))=y)).image
      fun p => (p,exponent c y p)

theorem inverse_spec {c y p e : ℕ} (hc : 0 < c) (hy : 2 < y) :
    (p,e) ∈ inverse c y ↔
      p.Prime ∧ ¬p ∣ 2*c ∧ 0 < e ∧ step (c*p^e)=y := by
  constructor
  · intro h; obtain ⟨r,hr,eq⟩ := mem_image.mp h
    rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
    obtain ⟨hr,hcop,he,hit⟩ := mem_filter.mp hr
    exact ⟨(Nat.mem_primeFactors.mp hr).1,hcop,he,hit⟩
  · rintro ⟨hp,hcop,he,hit⟩
    obtain ⟨dvd,eq⟩ := recover hc.ne' hp hcop he hy hit
    have nonzero : indexNumber c y ≠ 0 := by unfold indexNumber; omega
    apply mem_image.mpr
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd,nonzero⟩,
      hcop,eq ▸ he,eq ▸ hit⟩,by simp [eq]⟩

#print axioms inverse_spec
end ProperFactorInverse
