module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Integer lattice certificates for PN recovery. By Dom the Developer.
The enclosure itself is constructed in a separate module. -/
namespace PNRecovery.Lattice

/-- Twice the signed triangle area. -/
def det (x₀ y₀ x₁ y₁ x₂ y₂ : ℤ) : ℤ :=
  (x₁-x₀)*(y₂-y₀) - (x₂-x₀)*(y₁-y₀)

/-- An affine rectangular integer lattice. -/
def Grid (a b r s x y : ℤ) : Prop :=
  (∃ i : ℤ, x = r+a*i) ∧ (∃ j : ℤ, y = s+b*j)

theorem determinant_divisible {a b r s x₀ y₀ x₁ y₁ x₂ y₂ : ℤ}
    (h₀ : Grid a b r s x₀ y₀) (h₁ : Grid a b r s x₁ y₁)
    (h₂ : Grid a b r s x₂ y₂) : a*b ∣ det x₀ y₀ x₁ y₁ x₂ y₂ := by
  obtain ⟨⟨i₀, rfl⟩, ⟨j₀, rfl⟩⟩ := h₀
  obtain ⟨⟨i₁, rfl⟩, ⟨j₁, rfl⟩⟩ := h₁
  obtain ⟨⟨i₂, rfl⟩, ⟨j₂, rfl⟩⟩ := h₂
  refine ⟨(i₁-i₀)*(j₂-j₀)-(i₂-i₀)*(j₁-j₀), ?_⟩
  dsimp [det]
  ring

/-- A divisible determinant smaller than one cell vanishes. -/
theorem determinant_zero_of_small {D z : ℤ} (hD : 0 < D)
    (hdiv : D ∣ z) (hz : |z| < D) : z = 0 := by
  obtain ⟨k, rfl⟩ := hdiv
  have h : |D*k| = D*|k| := by rw [abs_mul, abs_of_pos hD]
  rw [h] at hz
  have hk : |k| < 1 := (Int.mul_lt_mul_left hD).mp (by simpa using hz)
  have hk0 : k = 0 := by
    have hb := abs_lt.mp hk
    omega
  simp [hk0]

theorem grid_collinear_of_small {a b r s x₀ y₀ x₁ y₁ x₂ y₂ : ℤ}
    (hD : 0 < a*b)
    (h₀ : Grid a b r s x₀ y₀) (h₁ : Grid a b r s x₁ y₁)
    (h₂ : Grid a b r s x₂ y₂)
    (hsmall : |det x₀ y₀ x₁ y₁ x₂ y₂| < a*b) :
    det x₀ y₀ x₁ y₁ x₂ y₂ = 0 :=
  determinant_zero_of_small hD (determinant_divisible h₀ h₁ h₂) hsmall

private theorem abs_difference_le {x z u h : ℤ}
    (hx : u ≤ x ∧ x ≤ u+h) (hz : u ≤ z ∧ z ≤ u+h) : |x-z| ≤ h := by
  exact abs_le.mpr (by omega)

/-- Conservative twice-area bound for a sheared rectangle. -/
theorem scaled_determinant_bound
    {x₀ y₀ x₁ y₁ x₂ y₂ u h B r C J : ℤ}
    (hB : 0 < B)
    (hx₀ : u ≤ x₀ ∧ x₀ ≤ u+h)
    (hx₁ : u ≤ x₁ ∧ x₁ ≤ u+h)
    (hx₂ : u ≤ x₂ ∧ x₂ ≤ u+h)
    (hy₀ : C ≤ B*y₀-r*x₀ ∧ B*y₀-r*x₀ ≤ J)
    (hy₁ : C ≤ B*y₁-r*x₁ ∧ B*y₁-r*x₁ ≤ J)
    (hy₂ : C ≤ B*y₂-r*x₂ ∧ B*y₂-r*x₂ ≤ J) :
    B * |det x₀ y₀ x₁ y₁ x₂ y₂| ≤ 2*h*(J-C) := by
  have hh : 0 ≤ h := by omega
  have ax₁ := abs_difference_le hx₁ hx₀
  have ax₂ := abs_difference_le hx₂ hx₀
  have ay₁ : |(B*y₁-r*x₁)-(B*y₀-r*x₀)| ≤ J-C := abs_le.mpr (by omega)
  have ay₂ : |(B*y₂-r*x₂)-(B*y₀-r*x₀)| ≤ J-C := abs_le.mpr (by omega)
  have hs : B*det x₀ y₀ x₁ y₁ x₂ y₂ =
      (x₁-x₀)*((B*y₂-r*x₂)-(B*y₀-r*x₀)) -
      (x₂-x₀)*((B*y₁-r*x₁)-(B*y₀-r*x₀)) := by dsimp [det]; ring
  calc
    B*|det x₀ y₀ x₁ y₁ x₂ y₂| = |B*det x₀ y₀ x₁ y₁ x₂ y₂| := by
      rw [abs_mul, abs_of_pos hB]
    _ ≤ |x₁-x₀| * |(B*y₂-r*x₂)-(B*y₀-r*x₀)| +
        |x₂-x₀| * |(B*y₁-r*x₁)-(B*y₀-r*x₀)| := by
      rw [hs]
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using abs_sub_le
        ((x₁-x₀)*((B*y₂-r*x₂)-(B*y₀-r*x₀))) 0
        ((x₂-x₀)*((B*y₁-r*x₁)-(B*y₀-r*x₀)))
    _ ≤ h*(J-C)+h*(J-C) := add_le_add
      (Int.mul_le_mul ax₁ ay₂ (abs_nonneg _) hh)
      (Int.mul_le_mul ax₂ ay₁ (abs_nonneg _) hh)
    _ = 2*h*(J-C) := by ring

/-- Soundness of the exact parallel-strip certificate. -/
theorem parallel_strip_collinear
    {a b s t x₀ y₀ x₁ y₁ x₂ y₂ u h Q r C J : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hQ : 0 < Q)
    (g₀ : Grid a b s t x₀ y₀) (g₁ : Grid a b s t x₁ y₁)
    (g₂ : Grid a b s t x₂ y₂)
    (hx₀ : u ≤ x₀ ∧ x₀ ≤ u+h)
    (hx₁ : u ≤ x₁ ∧ x₁ ≤ u+h)
    (hx₂ : u ≤ x₂ ∧ x₂ ≤ u+h)
    (hy₀ : C ≤ (Q*h)*y₀-r*x₀ ∧ (Q*h)*y₀-r*x₀ ≤ J)
    (hy₁ : C ≤ (Q*h)*y₁-r*x₁ ∧ (Q*h)*y₁-r*x₁ ≤ J)
    (hy₂ : C ≤ (Q*h)*y₂-r*x₂ ∧ (Q*h)*y₂-r*x₂ ≤ J)
    (certificate : 2*(J-C) < (a*b)*Q) :
    det x₀ y₀ x₁ y₁ x₂ y₂ = 0 := by
  have hB : 0 < Q*h := mul_pos hQ hh
  have bound := scaled_determinant_bound hB hx₀ hx₁ hx₂ hy₀ hy₁ hy₂
  apply grid_collinear_of_small (mul_pos ha hb) g₀ g₁ g₂
  have hc := Int.mul_lt_mul_of_pos_right certificate hh
  have hstrict : (Q*h)*|det x₀ y₀ x₁ y₁ x₂ y₂| < (Q*h)*(a*b) := by
    calc
      _ ≤ 2*h*(J-C) := bound
      _ = (2*(J-C))*h := by ring
      _ < ((a*b)*Q)*h := hc
      _ = _ := by ring
  exact (Int.mul_lt_mul_left hB).mp hstrict

theorem line_hyperbola_identity (N t₀ y₀ α β k : ℤ) :
    (y₀+k*β)^2-(t₀+k*α)^2-N =
      (β^2-α^2)*k^2+2*(y₀*β-t₀*α)*k+(y₀^2-t₀^2-N) := by ring

theorem line_hyperbola_iff (N t₀ y₀ α β k : ℤ) :
    (y₀+k*β)^2-(t₀+k*α)^2=N ↔
      (β^2-α^2)*k^2+2*(y₀*β-t₀*α)*k+(y₀^2-t₀^2-N)=0 := by
  have h := line_hyperbola_identity N t₀ y₀ α β k
  omega

theorem factors_of_hyperbola {N t y : ℤ}
    (h : y^2-t^2=N) (ht : 0 ≤ t) (hproper : 1 < y-t) :
    (y+t)*(y-t)=N ∧ 1 < y-t ∧ y-t ≤ y+t := by
  constructor
  · nlinarith
  · omega

/-- A nonzero direction cannot give the zero hyperbola polynomial. -/
theorem line_polynomial_nonzero {N t₀ y₀ α β : ℤ}
    (hN : 0 < N) (hdir : α ≠ 0 ∨ β ≠ 0) :
    β^2-α^2 ≠ 0 ∨ 2*(y₀*β-t₀*α) ≠ 0 ∨ y₀^2-t₀^2-N ≠ 0 := by
  by_contra! h
  have hsq : β=α ∨ β = -α := by
    have hmul : (β-α)*(β+α)=0 := by nlinarith [h.1]
    rcases mul_eq_zero.mp hmul with hb | hb
    · left; omega
    · right; omega
  rcases hsq with heq | hneg
  · rw [heq] at h hdir
    have hα : α ≠ 0 := by tauto
    have he : (y₀-t₀)*α=0 := by nlinarith [h.2.1]
    have he' : y₀=t₀ := by
      have := (mul_eq_zero.mp he).resolve_right hα
      omega
    subst y₀
    nlinarith [h.2.2]
  · have hα : α ≠ 0 := by intro hz; simp [hz] at hneg; tauto
    have he : (y₀+t₀)*α=0 := by rw [hneg] at h; nlinarith [h.2.1]
    have he' : y₀= -t₀ := by
      have := (mul_eq_zero.mp he).resolve_right hα
      omega
    subst y₀
    nlinarith [h.2.2]

theorem quadratic_three_roots {A B C k₀ k₁ k₂ : ℤ}
    (h₀ : A*k₀^2+B*k₀+C=0) (h₁ : A*k₁^2+B*k₁+C=0)
    (h₂ : A*k₂^2+B*k₂+C=0)
    (h₀₁ : k₀ ≠ k₁) (h₀₂ : k₀ ≠ k₂) (h₁₂ : k₁ ≠ k₂) :
    A=0 ∧ B=0 ∧ C=0 := by
  have p₁ : (k₁-k₀)*(A*(k₁+k₀)+B)=0 := by nlinarith only [h₀,h₁]
  have p₂ : (k₂-k₀)*(A*(k₂+k₀)+B)=0 := by nlinarith only [h₀,h₂]
  have e₁ : A*(k₁+k₀)+B=0 :=
    (mul_eq_zero.mp p₁).resolve_left (sub_ne_zero.mpr h₀₁.symm)
  have e₂ : A*(k₂+k₀)+B=0 :=
    (mul_eq_zero.mp p₂).resolve_left (sub_ne_zero.mpr h₀₂.symm)
  have ea : A*(k₁-k₂)=0 := by nlinarith only [e₁,e₂]
  have hA : A=0 := (mul_eq_zero.mp ea).resolve_right (sub_ne_zero.mpr h₁₂)
  simp_all

theorem line_at_most_two {N t₀ y₀ α β k₀ k₁ k₂ : ℤ}
    (hN : 0 < N) (hdir : α ≠ 0 ∨ β ≠ 0)
    (h₀ : (y₀+k₀*β)^2-(t₀+k₀*α)^2=N)
    (h₁ : (y₀+k₁*β)^2-(t₀+k₁*α)^2=N)
    (h₂ : (y₀+k₂*β)^2-(t₀+k₂*α)^2=N) :
    k₀=k₁ ∨ k₀=k₂ ∨ k₁=k₂ := by
  by_contra! hdistinct
  have z := quadratic_three_roots
    ((line_hyperbola_iff N t₀ y₀ α β k₀).mp h₀)
    ((line_hyperbola_iff N t₀ y₀ α β k₁).mp h₁)
    ((line_hyperbola_iff N t₀ y₀ α β k₂).mp h₂)
    hdistinct.1 hdistinct.2.1 hdistinct.2.2
  have nz := line_polynomial_nonzero (t₀ := t₀) (y₀ := y₀) hN hdir
  tauto

/-- Bézout supplies every integer parameter on a primitive line. -/
theorem primitive_line_complete {α β t₀ y₀ t y : ℤ}
    (hcop : Int.gcd α β=1)
    (hline : α*(y-y₀)-(t-t₀)*β=0) :
    ∃ k : ℤ, t=t₀+k*α ∧ y=y₀+k*β := by
  have hbez := Int.gcd_eq_gcd_ab α β
  rw [hcop] at hbez
  norm_num only [Int.natCast_one] at hbez
  let k := (t-t₀)*Int.gcdA α β+(y-y₀)*Int.gcdB α β
  refine ⟨k, ?_, ?_⟩
  · have hz := congrArg (fun z : ℤ => z*(t-t₀)) hbez
    have hc := congrArg (fun z : ℤ => z*Int.gcdB α β) hline
    dsimp [k]
    nlinarith only [hz,hc]
  · have hz := congrArg (fun z : ℤ => z*(y-y₀)) hbez
    have hc := congrArg (fun z : ℤ => z*Int.gcdA α β) hline
    dsimp [k]
    nlinarith only [hz,hc]

theorem primitive_line_through_two {t₀ y₀ t₁ y₁ : ℤ}
    (hdistinct : t₁≠t₀ ∨ y₁≠y₀) :
    ∃ α β : ℤ, Int.gcd α β=1 ∧ (α≠0 ∨ β≠0) ∧
      ∀ t y : ℤ, det t₀ y₀ t₁ y₁ t y=0 →
        ∃ k : ℤ, t=t₀+k*α ∧ y=y₀+k*β := by
  have hg : 0<Int.gcd (t₁-t₀) (y₁-y₀) :=
    Int.gcd_pos_iff.mpr (by simpa only [sub_ne_zero] using hdistinct)
  obtain ⟨α,β,hcop,ht,hy⟩ := Int.exists_gcd_one hg
  refine ⟨α,β,hcop,?_,?_⟩
  · by_contra! hz
    simp [hz.1,hz.2] at hcop
  · intro t y hd
    apply primitive_line_complete hcop
    have hg' : (Int.gcd (t₁-t₀) (y₁-y₀) : ℤ) ≠ 0 := by omega
    have he : (Int.gcd (t₁-t₀) (y₁-y₀) : ℤ)*
        (α*(y-y₀)-(t-t₀)*β)=0 := by
      calc
        _ = (α*(Int.gcd (t₁-t₀) (y₁-y₀) : ℤ))*(y-y₀) -
          (t-t₀)*(β*(Int.gcd (t₁-t₀) (y₁-y₀) : ℤ)) := by ring
        _ = (t₁-t₀)*(y-y₀)-(t-t₀)*(y₁-y₀) := by rw [← ht, ← hy]
        _ = 0 := hd
    exact (mul_eq_zero.mp he).resolve_left hg'

theorem hyperbola_collinear_at_most_two {N t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (hN : 0<N) (h₀ : y₀^2-t₀^2=N) (h₁ : y₁^2-t₁^2=N)
    (h₂ : y₂^2-t₂^2=N) (hdet : det t₀ y₀ t₁ y₁ t₂ y₂=0) :
    (t₀,y₀)=(t₁,y₁) ∨ (t₀,y₀)=(t₂,y₂) ∨ (t₁,y₁)=(t₂,y₂) := by
  by_cases hdist : t₁≠t₀ ∨ y₁≠y₀
  · obtain ⟨α,β,_,hdir,hcomplete⟩ := primitive_line_through_two hdist
    obtain ⟨k₁,ht₁,hy₁⟩ := hcomplete t₁ y₁ (by simp [det])
    obtain ⟨k₂,ht₂,hy₂⟩ := hcomplete t₂ y₂ hdet
    have e₀ : (y₀+(0:ℤ)*β)^2-(t₀+(0:ℤ)*α)^2=N := by simpa using h₀
    have e₁ : (y₀+k₁*β)^2-(t₀+k₁*α)^2=N := by rw [← ht₁, ← hy₁]; exact h₁
    have e₂ : (y₀+k₂*β)^2-(t₀+k₂*α)^2=N := by rw [← ht₂, ← hy₂]; exact h₂
    rcases line_at_most_two hN hdir e₀ e₁ e₂ with hk | hk | hk
    · left
      have ht : t₁=t₀ := by simpa only [← hk, zero_mul, add_zero] using ht₁
      have hy : y₁=y₀ := by simpa only [← hk, zero_mul, add_zero] using hy₁
      exact Prod.ext ht.symm hy.symm
    · right; left
      have ht : t₂=t₀ := by simpa only [← hk, zero_mul, add_zero] using ht₂
      have hy : y₂=y₀ := by simpa only [← hk, zero_mul, add_zero] using hy₂
      exact Prod.ext ht.symm hy.symm
    · right; right
      exact Prod.ext (by rw [ht₁,ht₂,hk]) (by rw [hy₁,hy₂,hk])
  · left
    push Not at hdist
    exact Prod.ext hdist.1.symm hdist.2.symm

/-- Membership in the exact parallel enclosure. -/
def InParallelStrip (u h Q r C J t y : ℤ) : Prop :=
  (u≤t ∧ t≤u+h) ∧ (C≤(Q*h)*y-r*t ∧ (Q*h)*y-r*t≤J)

theorem certified_strip_line
    {a b s t u h Q r C J x₀ y₀ x₁ y₁ : ℤ}
    (ha : 0<a) (hb : 0<b) (hh : 0<h) (hQ : 0<Q)
    (g₀ : Grid a b s t x₀ y₀) (g₁ : Grid a b s t x₁ y₁)
    (z₀ : InParallelStrip u h Q r C J x₀ y₀)
    (z₁ : InParallelStrip u h Q r C J x₁ y₁)
    (hdistinct : x₁≠x₀ ∨ y₁≠y₀)
    (certificate : 2*(J-C)<(a*b)*Q) :
    ∃ α β : ℤ, Int.gcd α β=1 ∧ (α≠0 ∨ β≠0) ∧
      ∀ x y : ℤ, Grid a b s t x y → InParallelStrip u h Q r C J x y →
        ∃ k : ℤ, x=x₀+k*α ∧ y=y₀+k*β := by
  obtain ⟨α,β,hcop,hdir,hcomplete⟩ := primitive_line_through_two hdistinct
  refine ⟨α,β,hcop,hdir,?_⟩
  intro x y hg hz
  apply hcomplete
  exact parallel_strip_collinear ha hb hh hQ g₀ g₁ hg
    z₀.1 z₁.1 hz.1 z₀.2 z₁.2 hz.2 certificate

theorem ordinate_unique {B b r x y₀ y₁ C J : ℤ}
    (hB : 0<B) (hb : 0<b) (hcong : b ∣ y₁-y₀)
    (hy₀ : C≤B*y₀-r*x ∧ B*y₀-r*x≤J)
    (hy₁ : C≤B*y₁-r*x ∧ B*y₁-r*x≤J)
    (hwidth : J-C<B*b) : y₁=y₀ := by
  have ha : |(B*y₁-r*x)-(B*y₀-r*x)|≤J-C := abs_le.mpr (by omega)
  have he : (B*y₁-r*x)-(B*y₀-r*x)=B*(y₁-y₀) := by ring
  rw [he,abs_mul,abs_of_pos hB] at ha
  have hsmall : |y₁-y₀|<b := (Int.mul_lt_mul_left hB).mp (lt_of_le_of_lt ha hwidth)
  exact sub_eq_zero.mp (determinant_zero_of_small hb hcong hsmall)

theorem certificate_vertical_width {a b h Q C J : ℤ}
    (ha : 0<a) (hb : 0<b) (hQ : 0<Q) (halign : a≤h)
    (certificate : 2*(J-C)<(a*b)*Q) : J-C<(Q*h)*b := by
  have hn : 0<(a*b)*Q := mul_pos (mul_pos ha hb) hQ
  have hp : (a*b)*Q≤(Q*h)*b := by
    have := Int.mul_le_mul_of_nonneg_right halign (le_of_lt (mul_pos hQ hb))
    nlinarith
  omega

end PNRecovery.Lattice
