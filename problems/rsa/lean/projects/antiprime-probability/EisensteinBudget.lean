import AntiprimeProbability
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Sqrt

/-! # A common factor six for the discriminant −3

Quadratic reciprocity selects the sign of each local order r±1 from r modulo
three. Oddness supplies the independent factor two. The public budget
depends only on the product, and naturally handles every even bit width.
-/
namespace Antiprime.Eisenstein

private instance primeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The two reciprocity signs cancel at discriminant −3. -/
theorem sign_reciprocity (r : ℕ) [Fact r.Prime] (hr : r ≠ 2) :
    legendreSym r (-3) = legendreSym 3 r := by
  rw [legendreSym.at_neg hr, ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hr)]
  have h := legendreSym.quadratic_reciprocity' (p := r) (q := 3) hr (by decide)
  simpa using h.symm

/-- The local cyclic group order for D = −3 (as a natural number). -/
def order (r : ℕ) [Fact r.Prime] : ℕ := ((r:ℤ)-legendreSym r (-3)).natAbs

theorem sign_by_mod_three (r : ℕ) [Fact r.Prime] (ho : r ≠ 2) (hr : r ≠ 3) :
    (r%3=1 ∧ legendreSym r (-3)=1) ∨ (r%3=2 ∧ legendreSym r (-3)= -1) := by
  have h3 : ¬3 ∣ r := fun h => hr (by
    have hrp : Nat.Prime r := Fact.out
    have h13 := (Nat.dvd_prime hrp).mp h
    omega)
  rw [sign_reciprocity r ho]
  rw [legendreSym.mod 3 (r:ℤ)]
  have hm : r%3=1 ∨ r%3=2 := by omega
  rcases hm with hm | hm
  · left
    refine ⟨hm,?_⟩
    have h : (r:ℤ)%((3:ℕ):ℤ)=1 := by exact_mod_cast hm
    rw [h]
    norm_num
  · right
    refine ⟨hm,?_⟩
    have h : (r:ℤ)%((3:ℕ):ℤ)=2 := by exact_mod_cast hm
    rw [h]
    norm_num

theorem order_properties (r : ℕ) [Fact r.Prime] (ho : r ≠ 2) (hr : r ≠ 3) :
    0 < order r ∧ 6 ∣ order r ∧ order r ≤ r+1 := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : r.Prime)).mpr ho
  have hr2 := (Fact.out : r.Prime).two_le
  rcases sign_by_mod_three r ho hr with ⟨hm,hs⟩ | ⟨hm,hs⟩
  · have he : order r = r-1 := by
      unfold order
      rw [hs]
      omega
    rw [he]
    omega
  · have he : order r = r+1 := by
      unfold order
      rw [hs]
      omega
    rw [he]
    omega

theorem six_dvd_gcd (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    6 ∣ (order q).gcd (order p) :=
  Nat.dvd_gcd (order_properties q hq2 hq3).2.1 (order_properties p hp2 hp3).2.1

/-- Reducing the q-side local order by the shared gcd leaves at most
(q+1)/6. Integer division is exact floor division in the budget. -/
theorem residual_bound (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    6 ≤ (order q).gcd (order p) ∧ order q / (order q).gcd (order p) ≤ (q+1)/6 := by
  have hq := order_properties q hq2 hq3
  have hg := Nat.gcd_pos_of_pos_left (order p) hq.1
  have h6 := Nat.le_of_dvd hg (six_dvd_gcd p q hp2 hp3 hq2 hq3)
  exact ⟨h6,(Nat.div_le_div_left h6 (by decide)).trans (Nat.div_le_div_right hq.2.2)⟩

theorem sqrt_budget (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hpq : q < p) :
    let a := order q / (order q).gcd (order p)
    let L := (Nat.sqrt (p*q)+1)/6
    a ≤ L ∧ a ∣ Budget.coveredLcm L := by
  dsimp only
  have hq := order_properties q hq2 hq3
  have hpos := Nat.div_pos (Nat.gcd_le_left (order p) hq.1) (Nat.gcd_pos_of_pos_left (order p) hq.1)
  have sq : q ≤ Nat.sqrt (p*q) := Nat.le_sqrt.mpr (Nat.mul_le_mul_right q hpq.le)
  have hb := (residual_bound p q hp2 hp3 hq2 hq3).2.trans
    (Nat.div_le_div_right (Nat.add_le_add_right sq 1))
  exact ⟨hb,Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos,hb⟩)⟩

theorem even_width_budget (p q h : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hpq : q < p)
    (hw : p*q < 2^(2*h)) :
    let a := order q / (order q).gcd (order p)
    let L := 2^h/6
    a ≤ L ∧ a ∣ Budget.coveredLcm L := by
  dsimp only
  have hp : Nat.sqrt (p*q) < 2^h := Nat.sqrt_lt.mpr (by simpa [two_mul, pow_add] using hw)
  have hq := order_properties q hq2 hq3
  have hpos := Nat.div_pos (Nat.gcd_le_left (order p) hq.1) (Nat.gcd_pos_of_pos_left (order p) hq.1)
  have hb := (sqrt_budget p q hp2 hp3 hq2 hq3 hpq).1.trans (Nat.div_le_div_right hp)
  exact ⟨hb,Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos,hb⟩)⟩

/-- For D=−3, the square-precheck branch is exactly the equal-order case. -/
theorem equal_orders_iff_twins (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hpq : q < p) : order q = order p ↔ p = q+2 := by
  have hq := (Fact.out : q.Prime).two_le
  have hp := (Fact.out : p.Prime).two_le
  have odd := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq2
  rcases sign_by_mod_three p hp2 hp3 with ⟨pm,ps⟩ | ⟨pm,ps⟩ <;>
    rcases sign_by_mod_three q hq2 hq3 with ⟨qm,qs⟩ | ⟨qm,qs⟩ <;>
    simp only [order,ps,qs] <;> omega

/-- This 16-bit non-twin attains the covered uniform lower bound. -/
theorem sharp_example :
    Nat.Prime 139 ∧ Nat.Prime 277 ∧
    (139:ℕ)*277=38503 ∧ 2^15 ≤ (38503:ℕ) ∧ (38503:ℕ)<2^16 ∧
    (139:ℕ)%3=1 ∧ (277:ℕ)%3=1 ∧ (138:ℕ).gcd 276=138 ∧
    (138:ℕ)%4=2 ∧ (138:ℕ)/138=1 ∧ (276:ℕ)/138=2 ∧
    196^2<(38503:ℕ)+1 ∧ (38503:ℕ)+1<197^2 := by
  norm_num

end Antiprime.Eisenstein
