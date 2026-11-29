module

public import SawtoothRegulator.Analytic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
namespace SawtoothRegulator.Infrastructure
noncomputable section

def stepDistance (z d : ℝ) := Real.log |(z+Real.sqrt d)/(z-Real.sqrt d)|/2
def principalDistance (x Q s : ℝ) := Real.log (x+Real.sqrt (x^2-s*Q))-Real.log Q/2
def primitiveContent (q v p u : ℤ) := Int.gcd q (Int.gcd v (p+u))
def correctionBudget (d : ℕ) := 2*(d.log2+1)+6
def genusDivisor (auxiliaryFactors : ℕ) := 2^(1+auxiliaryFactors)
def subexponential (N α c : ℝ) :=
  Real.exp (c*(Real.log N)^α*(Real.log (Real.log N))^(1-α))
def fejer (m : ℕ) (t : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*j*t)‖^2/m

theorem product_content (q v p u : ℤ) :
    (primitiveContent q v p u:ℤ) ∣ q*v ∧
    (primitiveContent q v p u:ℤ) ∣ q ∧
    (primitiveContent q v p u:ℤ) ∣ v ∧
    (primitiveContent q v p u:ℤ) ∣ p+u := by
  have a := Int.gcd_dvd_left q (Int.gcd v (p+u))
  have b := Int.gcd_dvd_right q (Int.gcd v (p+u))
  exact ⟨dvd_mul_of_dvd_left a _, a, b.trans (Int.gcd_dvd_left _ _), b.trans (Int.gcd_dvd_right _ _)⟩

theorem norm_after_primitive {g q v a b : ℤ} (hq : q=g*a) (hv : v=g*b) :
    q*v=g^2*(a*b) := by rw [hq,hv]; ring

theorem reduction_generator (z D : ℤ) : (D-z^2)+z*z=D := by ring

theorem order_exclusion {G : Type*} [Group G] (x : G) (E h : ℕ)
    (annihilate : x^h=1) (survives : x^E≠1) : ¬h∣E := by
  rintro ⟨k,rfl⟩
  apply survives
  rw [pow_mul,annihilate,one_pow]

theorem bezout_index {r s m n a b : ℤ} (bez : a*r+b*s=1) (rel : s*m=r*n) :
    m=r*(a*m+b*n) ∧ n=s*(a*m+b*n) := by
  constructor
  · calc m=(a*r+b*s)*m := by rw [bez,one_mul]
         _=a*r*m+b*(s*m) := by ring
         _=r*(a*m+b*n) := by rw [rel]; ring
  · calc n=(a*r+b*s)*n := by rw [bez,one_mul]
         _=a*(r*n)+b*s*n := by ring
         _=s*(a*m+b*n) := by rw [←rel]; ring

theorem grid_balance {B X : ℝ} (hb : B≠0) (grid : B^2=X) : X/B=B := by
  rw [←grid]; field_simp

theorem fejer_transfer {ι : Type*} (s : Finset ι) (C delta : ι → ℝ) (D X : ℝ)
    (mass : ∑ i∈s, delta i=2/X) (positive : ∀ i∈s, 0≤delta i)
    (bound : ∀ i∈s, |C i|≤Real.sqrt D/4) :
    |∑ i∈s, C i*delta i| ≤ Real.sqrt D/(2*X) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc ∑ i∈s, |C i*delta i| ≤ ∑ i∈s, (Real.sqrt D/4)*delta i := by
         apply Finset.sum_le_sum
         intro i hi; rw [abs_mul,abs_of_nonneg (positive i hi)]
         exact mul_le_mul_of_nonneg_right (bound i hi) (positive i hi)
       _=Real.sqrt D/(2*X) := by rw [←Finset.mul_sum,mass]; ring

theorem scaled_period {R T : ℝ} (h g k : ℕ) (hg : 0<g) (hk : h=g*k)
    (ht : T=(h:ℝ)*R) : T/g=(k:ℝ)*R := by
  rw [ht,hk]; push_cast; field_simp

end
end SawtoothRegulator.Infrastructure

