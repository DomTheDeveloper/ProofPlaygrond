module

public import SawtoothRegulator.Base

@[expose] public section

namespace SawtoothRegulator

def quad {R : Type*} [CommRing R] (a b c x : R) : R := a*x^2+b*x+c

theorem product_curve {R : Type*} [CommRing R] (P U Q V t : R) :
    (P+U*t)*(Q+V*t)=quad (U*V) (P*V+Q*U) (P*Q) t := by unfold quad; ring

theorem product_discriminant (P U Q V : ℤ) :
    (P*V+Q*U)^2-4*(U*V)*(P*Q)=(P*V-Q*U)^2 := by ring

theorem curve_difference {R : Type*} [CommRing R] (a b c x y : R) :
    (quad a b c x-c)*y-(quad a b c y-c)*x = a*x*y*(x-y) := by unfold quad; ring

theorem index_ratio {a b c x y d₁ d₂ s m : ℤ} (hs : s ≠ 0)
    (hx : quad a b c x-c=s*d₁) (hy : quad a b c y-c=s*d₂)
    (high : s*m ∣ a*x*y*(x-y)) : m ∣ d₁*y-d₂*x := by
  obtain ⟨t, ht⟩ := high
  have h := curve_difference a b c x y
  rw [hx,hy,ht] at h
  exact ⟨t, mul_left_cancel₀ hs (by linear_combination h)⟩

theorem unique_small_fraction {n a b c d H : ℤ} (hn : 2*H^2 < n)
    (small₁ : |a*d| ≤ H^2) (small₂ : |b*c| ≤ H^2)
    (same : n ∣ a*d-b*c) : a*d=b*c := by
  rw [abs_le] at small₁ small₂
  have z := zero_of_short_multiple (K:=n) (by nlinarith [sq_nonneg H]) same (by linarith) (by linarith)
  omega

theorem interpolate_coefficients {a b a' b' c x y : ℚ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x ≠ y)
    (h₁ : quad a b c x=quad a' b' c x) (h₂ : quad a b c y=quad a' b' c y) :
    a=a' ∧ b=b' := by
  unfold quad at h₁ h₂
  have h₃ : ((a-a')*x+(b-b'))*x=0 := by linear_combination h₁
  have h₄ : ((a-a')*y+(b-b'))*y=0 := by linear_combination h₂
  have e₁ := (mul_eq_zero.mp h₃).resolve_right hx
  have e₂ := (mul_eq_zero.mp h₄).resolve_right hy
  have e : (a-a')*(x-y)=0 := by linear_combination e₁-e₂
  have ha := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hxy)
  have aa := sub_eq_zero.mp ha
  exact ⟨aa,by rw [aa] at e₁; linarith⟩

theorem tangent_discriminant {R : Type*} [CommRing R] (a b c t : R) :
    (2*a*t+b)^2 - (b^2-4*a*c) = 4*a*quad a b c t := by unfold quad; ring

theorem rational_member_square {a b c N : ℤ} {t : ℚ}
    (h : quad (a:ℚ) b c t=N) :
    IsSquare (b^2+4*a*(N-c)) := by
  have heq : (((b^2+4*a*(N-c):ℤ):ℚ))=(2*(a:ℚ)*t+b)^2 := by
    push_cast
    have h' := tangent_discriminant (a:ℚ) b c t
    rw [h] at h'; linarith
  exact_mod_cast (show IsSquare (((b^2+4*a*(N-c):ℤ):ℚ)) from
    ⟨_,heq.trans (pow_two _)⟩)

theorem curve_factor_witness (P U Q V t : ℤ) :
    2*(U*V)*t+(P*V+Q*U)+(P*V-Q*U)=2*V*(P+U*t) ∧
    2*(U*V)*t+(P*V+Q*U)-(P*V-Q*U)=2*U*(Q+V*t) := by constructor <;> ring

end SawtoothRegulator
