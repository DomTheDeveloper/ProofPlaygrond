module

public import SawtoothRegulator.Base

@[expose] public section

namespace SawtoothRegulator

theorem lifted_product (a b K x y : ℤ) :
    (a+K*x)*(b+K*y)-a*b=K*(b*x+a*y)+K^2*x*y := by ring

theorem affine_constraint {a b K x y c : ℤ} (hK : K ≠ 0)
    (h : (a+K*x)*(b+K*y)=a*b+K*c) : K ∣ b*x+a*y-c := by
  refine ⟨-x*y, mul_left_cancel₀ hK ?_⟩
  linear_combination h

def det (x₀ y₀ x₁ y₁ x₂ y₂ : ℤ) : ℤ :=
  (x₁-x₀)*(y₂-y₀)-(x₂-x₀)*(y₁-y₀)

theorem determinant_divisible {a b K x₀ y₀ x₁ y₁ x₂ y₂ : ℤ}
    (unit : IsCoprime K a)
    (h₁ : K ∣ b*(x₁-x₀)+a*(y₁-y₀)) (h₂ : K ∣ b*(x₂-x₀)+a*(y₂-y₀)) :
    K ∣ det x₀ y₀ x₁ y₁ x₂ y₂ := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  apply unit.dvd_of_dvd_mul_left
  refine ⟨(x₁-x₀)*j-(x₂-x₀)*i, ?_⟩
  unfold det
  linear_combination (x₁-x₀)*hj - (x₂-x₀)*hi

/-- Sort the three points by x. The doubled triangle area is at most W*H. -/
theorem rectangle_area {x₀ y₀ x₁ y₁ x₂ y₂ W H : ℤ}
    (h01 : x₀≤x₁) (h12 : x₁≤x₂) (w : x₂-x₀≤W) (hH : 0≤H)
    (l₀ : 0≤y₀) (l₁ : 0≤y₁) (l₂ : 0≤y₂)
    (u₀ : y₀≤H) (u₁ : y₁≤H) (u₂ : y₂≤H) :
    |det x₀ y₀ x₁ y₁ x₂ y₂| ≤ W*H := by
  have a : 0≤x₁-x₀ := sub_nonneg.mpr h01
  have b : 0≤x₂-x₁ := sub_nonneg.mpr h12
  have h : det x₀ y₀ x₁ y₁ x₂ y₂=(x₁-x₀)*(y₂-y₁)+(x₂-x₁)*(y₀-y₁) := by
    unfold det; ring
  rw [h,abs_le]
  have top := mul_le_mul_of_nonneg_right w hH
  constructor
  · have A := mul_le_mul_of_nonneg_left (show -H≤y₂-y₁ by omega) a
    have B := mul_le_mul_of_nonneg_left (show -H≤y₀-y₁ by omega) b
    linarith
  · have A := mul_le_mul_of_nonneg_left (show y₂-y₁≤H by omega) a
    have B := mul_le_mul_of_nonneg_left (show y₀-y₁≤H by omega) b
    linarith

theorem collinear {a b K x₀ y₀ x₁ y₁ x₂ y₂ W H : ℤ}
    (unit : IsCoprime K a) (Kpos : 0<K)
    (h₁ : K ∣ b*(x₁-x₀)+a*(y₁-y₀)) (h₂ : K ∣ b*(x₂-x₀)+a*(y₂-y₀))
    (area : |det x₀ y₀ x₁ y₁ x₂ y₂| ≤ W*H) (small : W*H<K) :
    det x₀ y₀ x₁ y₁ x₂ y₂=0 := by
  rw [abs_le] at area
  exact zero_of_short_multiple Kpos (determinant_divisible unit h₁ h₂) (by omega) (by omega)

theorem line_quadratic (K dx dy p₀ q₀ t N : ℤ) :
    (p₀+K*dx*t)*(q₀+K*dy*t)-N =
      K^2*dx*dy*t^2 + K*(dx*q₀+dy*p₀)*t + (p₀*q₀-N) := by ring

def floorSum (n : ℕ) (m d s : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (s+d*(i:ℤ))/m

def prefixHits (n : ℕ) (m d s H : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, if (s+d*(i:ℤ))%m≤H then 1 else 0

theorem threshold_floor (z m H : ℤ) (hm : 0<m) (l : 0≤H) (h : H<m) :
    (if z%m≤H then (1:ℤ) else 0)=1+z/m-(z+m-1-H)/m := by
  let r := z%m
  have lo : 0≤r := Int.emod_nonneg z (by omega)
  have hi : r<m := Int.emod_lt_of_pos z hm
  have eq : z+m-1-H=r+m-1-H+(z/m)*m := by
    dsimp [r]; have := Int.emod_add_ediv_mul z m; linear_combination -this
  rw [eq, Int.add_mul_ediv_right _ _ (by omega : m ≠ 0)]
  change (if r≤H then _ else _) = _
  split_ifs with hr
  · have A : (r+m-1-H)/m=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [A]; ring
  · have e : r+m-1-H=(r-1-H)+1*m := by ring
    have A : (r-1-H)/m=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [e,Int.add_mul_ediv_right _ _ (by omega : m ≠ 0), A]; ring

theorem prefix_by_floors (n : ℕ) (m d s H : ℤ) (hm : 0<m) (l : 0≤H) (h : H<m) :
    prefixHits n m d s H=n+floorSum n m d s-floorSum n m d (s+m-1-H) := by
  induction n with
  | zero => simp [prefixHits,floorSum]
  | succ n ih =>
    have q := threshold_floor (s+d*(n:ℤ)) m H hm l h
    have rearr : s+d*(n:ℤ)+m-1-H=s+m-1-H+d*(n:ℤ) := by ring
    rw [rearr] at q
    simp only [prefixHits, floorSum, Finset.sum_range_succ] at ih ⊢
    push_cast
    omega

theorem prefix_step (n : ℕ) (m d s H : ℤ) :
    prefixHits (n+1) m d s H = prefixHits n m d s H+
      (if (s+d*(n:ℤ))%m ≤ H then 1 else 0) := by simp only [prefixHits,Finset.sum_range_succ]

/-- The inclusive integer intervals used by bisection partition the parent. -/
theorem bisect_partition {L U p : ℕ} (lo : L≤p) (hi : p≤U) :
    leftHalf L U p ∨ (L+U)/2+1≤p ∧ p≤U := by
  unfold leftHalf; omega

end SawtoothRegulator
