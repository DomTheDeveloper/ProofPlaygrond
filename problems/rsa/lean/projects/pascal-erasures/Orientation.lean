module
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public section
namespace PascalErasure

/-- With equally oriented factors, three low difference bits are forced by the product. -/
theorem orientedGap {x y : ℤ} (oy : Odd y) (same : (4:ℤ) ∣ x-y) :
    (8:ℤ) ∣ (x-y)-(1-x*y) := by
  obtain ⟨w,hw⟩ := same
  obtain ⟨t,ht⟩ := oy
  have hx : x=2*t+1+4*w := by omega
  have par : Even (t*(t+1)) := by
    rcases Int.even_or_odd t with h|h
    · exact h.mul_right _
    · apply Even.mul_left
      obtain ⟨j,hj⟩ := h
      exact ⟨j+1,by omega⟩
  obtain ⟨k,hk⟩ := par
  exact ⟨k+w*(t+1),by rw [hx,ht]; nlinarith only [hk]⟩

/-- The oriented modular difference increases dyadic agreement by exactly one on each class mod four. -/
theorem orientedDepth {x y n : ℤ} (xy : (4:ℤ)∣x*y-1) (nn : (4:ℤ)∣n-1) (k : ℕ) :
    (2:ℤ)^(k+1) ∣ (x^2-n)*y-(y^2-n)*x ↔ (2:ℤ)^k ∣ x-y := by
  obtain ⟨a,ha⟩ := xy
  obtain ⟨b,hb⟩ := nn
  let u : ℤ := 1+2*(a+b)
  have hu : IsCoprime (2:ℤ) u := ⟨-(a+b),1,by dsimp [u]; ring⟩
  have eq : (x^2-n)*y-(y^2-n)*x = 2*((x-y)*u) := by
    calc
      _ = (x-y)*(x*y+n) := by ring
      _ = _ := by dsimp [u]; linear_combination (x-y)*ha+(x-y)*hb
  rw [eq,pow_succ']
  constructor
  · intro h
    apply hu.pow_left.dvd_of_dvd_mul_right
    exact (mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp h
  · intro h
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left h _)

/-- An even quadratic coefficient and an odd linear coefficient allow a lift at every dyadic precision. -/
theorem normalizedRoot (a b : ℤ) (odd : Odd a) (k : ℕ) :
    ∃ z : ℤ, (2:ℤ)^k ∣ 2*z^2+a*z+b := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,w,hw⟩ := ih
    obtain ⟨u,hu⟩ := odd
    refine ⟨z+2^k*w,w*(1+2*z+u+2^k*w),?_⟩
    calc
      _ = (2*z^2+a*z+b)+(2:ℤ)^k*w*(4*z+a+2*2^k*w) := by ring
      _ = _ := by rw [hw,hu,pow_succ (2:ℤ) k]; ring

/-- For either eligible class modulo four, lift a feasible gap to arbitrary precision. -/
theorem liftGapClass {a D n : ℤ} (oa : Odd a) (evenGap : (4:ℤ) ∣ D)
    (base : (8:ℤ) ∣ a^2-a*D-n) (k : ℕ) :
    ∃ x : ℤ, (4:ℤ)∣x-a ∧ (2:ℤ)^(k+3)∣x^2-D*x-n := by
  obtain ⟨v,hv⟩ := evenGap
  obtain ⟨c,hc⟩ := base
  have oa' : Odd (a-2*v) := by
    obtain ⟨u,hu⟩ := oa
    exact ⟨u-v,by rw [hu]; ring⟩
  obtain ⟨z,w,hw⟩ := normalizedRoot (a-2*v) c oa' k
  refine ⟨a+4*z,⟨z,by ring⟩,w,?_⟩
  calc
    _ = 8*(2*z^2+(a-2*v)*z+c) := by rw [hv] at hc ⊢; nlinarith only [hc]
    _ = _ := by rw [hw,pow_add]; ring

#print axioms normalizedRoot
#print axioms liftGapClass
#print axioms orientedGap
#print axioms orientedDepth
end PascalErasure
