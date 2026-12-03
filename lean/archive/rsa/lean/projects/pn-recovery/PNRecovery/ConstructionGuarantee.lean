module
public import PNRecovery.Construction
public import PNRecovery.ParallelWidth

@[expose] public section

/-! # Guaranteed acceptance of the executable block constructor
By Dom the Developer.
The input hypotheses are the computed width rule, scale and domain.
Neither the radicand check nor the area check is an assumed input. -/
namespace PNRecovery.ConstructionGuarantee
open PNRecovery.Construction

/-- Integer-scaled square roots along the hyperbola are monotone and
1-Lipschitz in the scaled horizontal coordinate. -/
theorem scaledRoot_bounds (N Q u h : ℕ) :
    scaledRoot N Q u≤scaledRoot N Q (u+h) ∧
    scaledRoot N Q (u+h)≤scaledRoot N Q u+Q*h := by
  have hAu : Q*u≤scaledRoot N Q u := by
    apply Nat.le_sqrt'.2
    calc
      (Q*u)^2=Q^2*u^2 := by ring
      _≤Q^2*(N+u^2) := Nat.mul_le_mul_left _ (by omega)
  have hmono : scaledRoot N Q u≤scaledRoot N Q (u+h) := by
    apply Nat.sqrt_le_sqrt
    apply Nat.mul_le_mul_left
    exact add_le_add (le_refl N) (pow_le_pow_left₀ (Nat.zero_le u) (Nat.le_add_right u h) 2)
  have hlt := Nat.lt_succ_sqrt' (Q^2*(N+u^2))
  change Q^2*(N+u^2)<(scaledRoot N Q u+1)^2 at hlt
  have hcross := Nat.mul_le_mul_right (2*Q*h) hAu
  have hupper : scaledRoot N Q (u+h)<scaledRoot N Q u+Q*h+1 := by
    apply Nat.sqrt_lt'.2
    nlinarith only [hlt,hcross,Nat.zero_le (2*Q*h)]
  exact ⟨hmono,by omega⟩

/-- The support radicand is nonnegative for all natural block inputs;
this fact does not need the adaptive rule or a trial certificate check. -/
theorem unscaled_radicand_nonneg (N Q u h : ℕ) :
    0≤((Q:ℤ)*h)^2-(slopeNumerator N Q u h)^2 := by
  have H := scaledRoot_bounds N Q u h
  have hrl : 0≤slopeNumerator N Q u h := by
    unfold slopeNumerator
    exact sub_nonneg.mpr (by exact_mod_cast H.1)
  have hru : slopeNumerator N Q u h≤(Q:ℤ)*h := by
    have Hz : (scaledRoot N Q (u+h):ℤ)≤(scaledRoot N Q u:ℤ)+(Q:ℤ)*h := by
      exact_mod_cast H.2
    unfold slopeNumerator
    linarith only [Hz]
  have Hsq := pow_le_pow_left₀ hrl hru 2
  linarith only [Hsq]

theorem radicand_nonneg (N Q u h : ℕ) : 0≤radicand N Q u h := by
  unfold radicand
  exact mul_nonneg (by positivity) (unscaled_radicand_nonneg N Q u h)

/-- Match the constructor's `toNat` placement with the universal width
statement's natural product before applying `Nat.sqrt`. -/
theorem lowerRoot_eq_nat_product (N Q u h : ℕ) :
    lowerRoot N Q u h=
      (Nat.sqrt (N*(((Q:ℤ)*h)^2-(slopeNumerator N Q u h)^2).toNat):ℤ) := by
  unfold lowerRoot radicand
  rw [Int.toNat_mul (by positivity) (unscaled_radicand_nonneg N Q u h)]
  simp

/-- The computed 63/40 rule implies both exact area checks used by
`buildBlock`, specialized to the determinant-24 grid. -/
theorem adaptive_area_test {N k u h : ℕ}
    (hN : 64≤N) (hk : 1≤k) (hscale : N≤k^3*24) (hh : 1≤h)
    (hfull : 2*(u+h)≤N-1)
    (hstep : 40*k*(32*N)*h≤63*scaledRoot N (32*N) u) :
    0≤2*(upperIntercept N (32*N) u h-lowerRoot N (32*N) u h) ∧
    2*(upperIntercept N (32*N) u h-lowerRoot N (32*N) u h)<24*((32*N:ℕ):ℤ) := by
  have H := ParallelWidth.adaptive_parallel_width N 24 k u h hN (by decide) hk hscale hh hfull hstep
  simpa only [upperIntercept,lowerRoot_eq_nat_product,slopeNumerator,scaledRoot,Nat.cast_ofNat] using H

/-- Under the original scale/domain hypotheses and the computed width
rule, the executable constructor returns a proof-carrying certificate. -/
theorem buildBlock_some {N k u h : ℕ}
    (hN : 64≤N) (hk : 1≤k) (hscale : N≤k^3*24) (hh : 1≤h)
    (hfull : 2*(u+h)≤N-1)
    (hstep : 40*k*(32*N)*h≤63*scaledRoot N (32*N) u) :
    ∃ c, buildBlock N u h=some c := by
  have hNp : 0<N := by omega
  have hhp : 0<h := by omega
  have hr := radicand_nonneg N (32*N) u h
  have ha := adaptive_area_test hN hk hscale hh hfull hstep
  refine ⟨fromSquareRoots N (32*N) u h hNp (by omega) hhp hr ha.2,?_⟩
  simp [buildBlock,hNp,hhp,hr,ha]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ha.2

theorem buildBlock_isSome {N k u h : ℕ}
    (hN : 64≤N) (hk : 1≤k) (hscale : N≤k^3*24) (hh : 1≤h)
    (hfull : 2*(u+h)≤N-1)
    (hstep : 40*k*(32*N)*h≤63*scaledRoot N (32*N) u) :
    (buildBlock N u h).isSome=true := by
  obtain ⟨c,hc⟩ := buildBlock_some hN hk hscale hh hfull hstep
  rw [hc]
  rfl

end PNRecovery.ConstructionGuarantee
