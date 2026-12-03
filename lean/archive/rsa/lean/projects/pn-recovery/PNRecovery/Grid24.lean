module
public import PNRecovery.Lattice
public import Mathlib.Data.Fintype.Basic
@[expose] public section
/-! Determinant-24 arithmetic grid. By Dom the Developer.
Finite residue proofs are lifted to all integer inputs. -/
namespace PNRecovery.Grid24
open PNRecovery.Lattice

def UnitResidue (N : ℤ) : Prop :=
  N%24=1 ∨ N%24=5 ∨ N%24=7 ∨ N%24=11 ∨
  N%24=13 ∨ N%24=17 ∨ N%24=19 ∨ N%24=23

def Specification (N t y : ℤ) : Prop :=
  (N%24=1 ∧ t%12=0 ∧ y%2=1) ∨
  (N%24=5 ∧ t%4=2 ∧ y%6=3) ∨
  (N%24=7 ∧ t%6=3 ∧ y%4=0) ∨
  (N%24=11 ∧ t%2=1 ∧ y%12=6) ∨
  (N%24=13 ∧ t%12=6 ∧ y%2=1) ∨
  (N%24=17 ∧ t%4=0 ∧ y%6=3) ∨
  (N%24=19 ∧ t%6=3 ∧ y%4=2) ∨
  (N%24=23 ∧ t%2=1 ∧ y%12=0)

instance (N : ℤ) : Decidable (UnitResidue N) := by
  unfold UnitResidue
  infer_instance

instance (N t y : ℤ) : Decidable (Specification N t y) := by
  unfold Specification
  infer_instance

set_option maxRecDepth 100000 in
private theorem unit_table : ∀ n : Fin 24,
    Int.gcd (n.val : ℤ) 6 = 1 → UnitResidue n.val := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem square_table : ∀ t y : Fin 24,
    let n : ℤ := ((y.val : ℤ)^2-(t.val : ℤ)^2)%24
    Int.gcd n 6 = 1 → Specification n t.val y.val := by decide

private theorem gcd_mod24 {N : ℤ} (h : Int.gcd N 6=1) :
    Int.gcd (N%24) 6=1 := by
  rw [← Int.gcd_emod (N%24) 6]
  have hm : (N%24)%6 = N%6 := by omega
  rw [hm, Int.gcd_emod, h]

theorem unit_residue {N : ℤ} (h : Int.gcd N 6=1) : UnitResidue N := by
  let n : Fin 24 := ⟨(N%24).toNat, by omega⟩
  have hn : (n.val : ℤ)=N%24 := by dsimp [n]; omega
  have ht := unit_table n
  rw [hn] at ht
  have hr := ht (gcd_mod24 h)
  simpa [UnitResidue] using hr

theorem modular_necessary {N t y : ℤ} (hN : Int.gcd N 6=1)
    (heq : (y^2-t^2)%24=N%24) : Specification N t y := by
  let tr : Fin 24 := ⟨(t%24).toNat, by omega⟩
  let yr : Fin 24 := ⟨(y%24).toNat, by omega⟩
  have ht : (tr.val : ℤ)=t%24 := by dsimp [tr]; omega
  have hy : (yr.val : ℤ)=y%24 := by dsimp [yr]; omega
  have hr : ((y%24)^2-(t%24)^2)%24=N%24 := by
    have hm := (Int.ModEq.pow 2 (Int.mod_modEq y 24)).sub
      (Int.ModEq.pow 2 (Int.mod_modEq t 24))
    exact hm.trans heq
  have htable := square_table tr yr
  dsimp only at htable
  rw [ht,hy,hr] at htable
  have hs := htable (gcd_mod24 hN)
  have t2 : (t%24)%2=t%2 := Int.emod_emod_of_dvd t (by decide)
  have t4 : (t%24)%4=t%4 := Int.emod_emod_of_dvd t (by decide)
  have t6 : (t%24)%6=t%6 := Int.emod_emod_of_dvd t (by decide)
  have t12 : (t%24)%12=t%12 := Int.emod_emod_of_dvd t (by decide)
  have y2 : (y%24)%2=y%2 := Int.emod_emod_of_dvd y (by decide)
  have y4 : (y%24)%4=y%4 := Int.emod_emod_of_dvd y (by decide)
  have y6 : (y%24)%6=y%6 := Int.emod_emod_of_dvd y (by decide)
  have y12 : (y%24)%12=y%12 := Int.emod_emod_of_dvd y (by decide)
  simpa only [Specification,Int.emod_emod,t2,t4,t6,t12,y2,y4,y6,y12] using hs

theorem necessary {N t y : ℤ} (hN : Int.gcd N 6=1)
    (heq : y^2-t^2=N) : Specification N t y :=
  modular_necessary hN (congrArg (fun z : ℤ => z%24) heq)

private theorem grid_of_remainders {a b r s t y : ℤ}
    (ht : t%a=r) (hy : y%b=s) : Grid a b r s t y := by
  constructor
  · refine ⟨t/a, ?_⟩
    have := Int.emod_add_mul_ediv t a
    omega
  · refine ⟨y/b, ?_⟩
    have := Int.emod_add_mul_ediv y b
    omega

/-- The grid is chosen once for N and contains every modular solution. -/
theorem modular_common_grid {N : ℤ} (hN : Int.gcd N 6=1) :
    ∃ a b r s : ℤ, 0<a ∧ 0<b ∧ a*b=24 ∧
      ∀ t y : ℤ, (y^2-t^2)%24=N%24 → Grid a b r s t y := by
  have hn := unit_residue hN
  dsimp [UnitResidue] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn
  · refine ⟨12, 2, 0, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨4, 6, 2, 3, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨6, 4, 3, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨2, 12, 1, 6, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨12, 2, 6, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨4, 6, 0, 3, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨6, 4, 3, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega
  · refine ⟨2, 12, 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    intro t y heq
    have hs := modular_necessary hN heq
    dsimp [Specification] at hs
    apply grid_of_remainders <;> omega

theorem common_grid {N : ℤ} (hN : Int.gcd N 6=1) :
    ∃ a b r s : ℤ, 0<a ∧ 0<b ∧ a*b=24 ∧
      ∀ t y : ℤ, y^2-t^2=N → Grid a b r s t y := by
  obtain ⟨a,b,r,s,ha,hb,hab,hgrid⟩ := modular_common_grid hN
  exact ⟨a,b,r,s,ha,hb,hab,fun t y heq =>
    hgrid t y (congrArg (fun z : ℤ => z%24) heq)⟩

theorem determinant_multiple_24 {N t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (hN : Int.gcd N 6=1)
    (h₀ : y₀^2-t₀^2=N) (h₁ : y₁^2-t₁^2=N) (h₂ : y₂^2-t₂^2=N) :
    24 ∣ det t₀ y₀ t₁ y₁ t₂ y₂ := by
  obtain ⟨a,b,r,s,ha,hb,hab,hgrid⟩ := common_grid hN
  rw [← hab]
  exact determinant_divisible (hgrid _ _ h₀) (hgrid _ _ h₁) (hgrid _ _ h₂)

theorem collinear_of_det_lt_24 {N t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (hN : Int.gcd N 6=1)
    (h₀ : y₀^2-t₀^2=N) (h₁ : y₁^2-t₁^2=N) (h₂ : y₂^2-t₂^2=N)
    (hsmall : |det t₀ y₀ t₁ y₁ t₂ y₂|<24) :
    det t₀ y₀ t₁ y₁ t₂ y₂=0 :=
  determinant_zero_of_small (by norm_num) (determinant_multiple_24 hN h₀ h₁ h₂) hsmall

/-- A certified block contains at most two integer hyperbola points. -/
theorem certified_block_at_most_two
    {N u h Q r C J t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (hN : 0<N) (hcop : Int.gcd N 6=1) (hh : 0<h) (hQ : 0<Q)
    (h₀ : y₀^2-t₀^2=N) (h₁ : y₁^2-t₁^2=N) (h₂ : y₂^2-t₂^2=N)
    (z₀ : InParallelStrip u h Q r C J t₀ y₀)
    (z₁ : InParallelStrip u h Q r C J t₁ y₁)
    (z₂ : InParallelStrip u h Q r C J t₂ y₂)
    (certificate : 2*(J-C)<24*Q) :
    (t₀,y₀)=(t₁,y₁) ∨ (t₀,y₀)=(t₂,y₂) ∨ (t₁,y₁)=(t₂,y₂) := by
  obtain ⟨a,b,s,t,ha,hb,hab,hgrid⟩ := common_grid hcop
  have hcert : 2*(J-C)<(a*b)*Q := by rwa [hab]
  have hd := parallel_strip_collinear ha hb hh hQ
    (hgrid _ _ h₀) (hgrid _ _ h₁) (hgrid _ _ h₂)
    z₀.1 z₁.1 z₂.1 z₀.2 z₁.2 z₂.2 hcert
  exact hyperbola_collinear_at_most_two hN h₀ h₁ h₂ hd

def AffineLattice (a b c d r s x y : ℤ) : Prop :=
  ∃ i j : ℤ, x=r+a*i+b*j ∧ y=s+c*i+d*j

theorem affine_determinant_divisible
    {a b c d r s t₀ y₀ t₁ y₁ t₂ y₂ : ℤ}
    (h₀ : AffineLattice a b c d r s t₀ y₀)
    (h₁ : AffineLattice a b c d r s t₁ y₁)
    (h₂ : AffineLattice a b c d r s t₂ y₂) :
    a*d-b*c ∣ det t₀ y₀ t₁ y₁ t₂ y₂ := by
  obtain ⟨i₀,j₀,rfl,rfl⟩ := h₀
  obtain ⟨i₁,j₁,rfl,rfl⟩ := h₁
  obtain ⟨i₂,j₂,rfl,rfl⟩ := h₂
  refine ⟨(i₁-i₀)*(j₂-j₀)-(i₂-i₀)*(j₁-j₀), ?_⟩
  dsimp [det]
  ring

/-- Sharpness for modulus 24, not the arbitrary-modulus prime-power formula. -/
theorem maximal_affine_determinant_mod24
    {N a b c d r s : ℤ} (hN : Int.gcd N 6=1)
    (contains : ∀ t y : ℤ, (y^2-t^2)%24=N%24 →
      AffineLattice a b c d r s t y) : a*d-b*c ∣ 24 := by
  have hn := unit_residue hN
  dsimp [UnitResidue] at hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn
  · have hd := affine_determinant_divisible
      (contains 0 1 (by norm_num [hn]))
      (contains 12 5 (by norm_num [hn]))
      (contains 12 7 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 2 3 (by norm_num [hn]))
      (contains 10 9 (by norm_num [hn]))
      (contains 14 15 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 3 4 (by norm_num [hn]))
      (contains 9 4 (by norm_num [hn]))
      (contains 9 8 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 1 18 (by norm_num [hn]))
      (contains 5 6 (by norm_num [hn]))
      (contains 7 6 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 6 1 (by norm_num [hn]))
      (contains 18 5 (by norm_num [hn]))
      (contains 18 7 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 4 3 (by norm_num [hn]))
      (contains 8 3 (by norm_num [hn]))
      (contains 8 9 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 3 2 (by norm_num [hn]))
      (contains 9 10 (by norm_num [hn]))
      (contains 9 14 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd
  · have hd := affine_determinant_divisible
      (contains 1 12 (by norm_num [hn]))
      (contains 5 0 (by norm_num [hn]))
      (contains 7 0 (by norm_num [hn]))
    norm_num [det] at hd
    exact hd

end PNRecovery.Grid24
