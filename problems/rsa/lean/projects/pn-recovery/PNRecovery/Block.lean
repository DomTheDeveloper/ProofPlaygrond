module

public import PNRecovery.Enclosure
public import PNRecovery.Grid24

@[expose] public section

/-! # Certified enclosure and complete primitive-line reduction
By Dom the Developer. Certificates contain no factor labels. -/
namespace PNRecovery.Block
open PNRecovery.Enclosure PNRecovery.Lattice

structure Certificate (N : ℤ) where
  u : ℤ
  h : ℤ
  Q : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  N_pos : 0<N
  h_pos : 0<h
  Q_pos : 0<Q
  A_upper_nonneg : 0≤A+1
  B_upper_nonneg : 0≤B+1
  upper_left : Q^2*(N+u^2)≤(A+1)^2
  upper_right : Q^2*(N+(u+h)^2)≤(B+1)^2
  lower_square : C^2≤N*((Q*h)^2-(B-A)^2)
  area_test : 2*((A+1)*h-(B-A)*u-C)<24*Q

def Certificate.r {N : ℤ} (c : Certificate N) : ℤ := c.B-c.A
def Certificate.J {N : ℤ} (c : Certificate N) : ℤ := (c.A+1)*c.h-c.r*c.u

/-- Every nonnegative hyperbola point lies in the certified integer strip. -/
theorem covers {N : ℤ} (c : Certificate N) {t y : ℤ}
    (ht : c.u≤t ∧ t≤c.u+c.h) (hy : 0≤y) (he : y^2-t^2=N) :
    InParallelStrip c.u c.h c.Q c.r c.C c.J t y := by
  have hN : (0 : ℚ)<N := by exact_mod_cast c.N_pos
  have hQ : (0 : ℚ)<c.Q := by exact_mod_cast c.Q_pos
  have hh : (0 : ℚ)<c.h := by exact_mod_cast c.h_pos
  have hyR : (0 : ℚ)≤y := by exact_mod_cast hy
  have hy2 : (y : ℚ)^2=(N : ℚ)+(t : ℚ)^2 := by
    exact_mod_cast (show y^2=N+t^2 by omega)
  have hC : (c.C : ℚ)^2≤(N : ℚ)*(((c.Q : ℚ)*c.h)^2-((c.B : ℚ)-c.A)^2) := by
    exact_mod_cast c.lower_square
  have low := support_of_square_certificate hN (mul_pos hQ hh) hyR hy2 hC
  have lowI : c.r*t+c.C≤(c.Q*c.h)*y := by
    dsimp [Certificate.r]
    exact_mod_cast low
  have left : (c.Q : ℚ)^2*((N : ℚ)+(c.u : ℚ)^2)≤((c.A : ℚ)+1)^2 := by
    exact_mod_cast c.upper_left
  have right : (c.Q : ℚ)^2*((N : ℚ)+((c.u : ℚ)+c.h)^2)≤((c.B : ℚ)+1)^2 := by
    exact_mod_cast c.upper_right
  have upper := rounded_chord hN.le hQ hh
    (show (0 : ℚ)≤(t : ℚ)-c.u by exact_mod_cast (show 0≤t-c.u by omega))
    (show (t : ℚ)-c.u≤c.h by exact_mod_cast (show t-c.u≤c.h by omega))
    (show (0 : ℚ)≤(c.A : ℚ)+1 by exact_mod_cast c.A_upper_nonneg)
    (show (0 : ℚ)≤(c.B : ℚ)+1 by exact_mod_cast c.B_upper_nonneg)
    left right hyR (by convert hy2 using 1; ring)
  have upper' := (le_div_iff₀ (mul_pos hQ hh)).mp upper
  have upI : y*(c.Q*c.h)≤(c.A+1)*c.h+(c.B-c.A)*(t-c.u) := by exact_mod_cast upper'
  refine ⟨ht, ?_, ?_⟩
  · omega
  · dsimp [Certificate.J,Certificate.r] at *
    nlinarith

/-- A certified strip reduces every genuine point to an integer quadratic. -/
theorem complete_line_reduction {N : ℤ} (c : Certificate N)
    (hcop : Int.gcd N 6=1) :
    ∃ a b r s : ℤ, 0<a ∧ 0<b ∧ a*b=24 ∧
      ∀ t₀ y₀ t₁ y₁ : ℤ,
        Grid a b r s t₀ y₀ → Grid a b r s t₁ y₁ →
        InParallelStrip c.u c.h c.Q c.r c.C c.J t₀ y₀ →
        InParallelStrip c.u c.h c.Q c.r c.C c.J t₁ y₁ →
        (t₁≠t₀ ∨ y₁≠y₀) →
        ∃ α β : ℤ, Int.gcd α β=1 ∧ (α≠0 ∨ β≠0) ∧
          ∀ t y : ℤ, c.u≤t → t≤c.u+c.h → 0≤y → y^2-t^2=N →
            ∃ k : ℤ, t=t₀+k*α ∧ y=y₀+k*β ∧
              (β^2-α^2)*k^2+2*(y₀*β-t₀*α)*k+(y₀^2-t₀^2-N)=0 := by
  obtain ⟨a,b,r,s,ha,hb,hab,hgrid⟩ := Grid24.common_grid hcop
  refine ⟨a,b,r,s,ha,hb,hab,?_⟩
  intro t₀ y₀ t₁ y₁ g₀ g₁ z₀ z₁ hd
  have hc : 2*(c.J-c.C)<(a*b)*c.Q := by
    simpa [Certificate.J,Certificate.r,hab] using c.area_test
  obtain ⟨α,β,hg,hdir,hline⟩ := certified_strip_line ha hb c.h_pos c.Q_pos g₀ g₁ z₀ z₁ hd hc
  refine ⟨α,β,hg,hdir,?_⟩
  intro t y htu htv hy he
  obtain ⟨k,hkt,hky⟩ := hline t y (hgrid t y he) (covers c ⟨htu,htv⟩ hy he)
  refine ⟨k,hkt,hky,?_⟩
  apply (line_hyperbola_iff N t₀ y₀ α β k).mp
  simpa [← hkt,← hky] using he


/-- At most two genuine nonnegative hyperbola points occur in a certificate. -/
theorem at_most_two {N : ℤ} (c : Certificate N) (hcop : Int.gcd N 6=1)
    {t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (i₀ : c.u≤t₀ ∧ t₀≤c.u+c.h) (i₁ : c.u≤t₁ ∧ t₁≤c.u+c.h)
    (i₂ : c.u≤t₂ ∧ t₂≤c.u+c.h)
    (n₀ : 0≤y₀) (n₁ : 0≤y₁) (n₂ : 0≤y₂)
    (e₀ : y₀^2-t₀^2=N) (e₁ : y₁^2-t₁^2=N) (e₂ : y₂^2-t₂^2=N) :
    (t₀,y₀)=(t₁,y₁) ∨ (t₀,y₀)=(t₂,y₂) ∨ (t₁,y₁)=(t₂,y₂) := by
  exact Grid24.certified_block_at_most_two c.N_pos hcop c.h_pos c.Q_pos
    e₀ e₁ e₂ (covers c i₀ n₀ e₀) (covers c i₁ n₁ e₁) (covers c i₂ n₂ e₂)
    (by simpa [Certificate.J,Certificate.r] using c.area_test)

end PNRecovery.Block
