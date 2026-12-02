import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import KnownNReversibility
import TranslatedIsometry

/-!
# The translated modular partner is a dyadic congruence isometry

By Dom the Developer.

This file defines the actual map `x ↦ 2 + N/x` on the units modulo `2^k`,
proves that it is a permutation, and proves preservation and reflection of
every lower-precision congruence, for every finite iterate. It does not
identify a seed's orbit or prove the stronger index-to-state valuation law.
-/

namespace KnownNReversibility.Dyadic

section Ring

variable {R : Type*} [CommRing R]

/-- The value of the translated partner on an invertible state. -/
abbrev stepValue (N x : Rˣ) : R := translatedUnitPartner N x

/-- This congruence fact is also preserved by every ring-homomorphic reduction. -/
theorem map_stepValue_eq_iff {S : Type*} [CommRing S]
    (f : R →+* S) (N x y : Rˣ) :
    f (stepValue N x) = f (stepValue N y) ↔ f (x : R) = f (y : R) := by
  have ht := congrArg f (translatedUnitPartner_difference N x y)
  simp only [map_mul] at ht
  have hx : IsUnit (f (x : R)) := f.isUnit_map x.isUnit
  have hy : IsUnit (f (y : R)) := f.isUnit_map y.isUnit
  have hN : IsUnit (f (-(N : R))) := f.isUnit_map N.isUnit.neg
  rw [← sub_eq_zero, ← map_sub]
  calc
    f (stepValue N x - stepValue N y) = 0 ↔
      f (stepValue N x - stepValue N y) * f (x : R) * f (y : R) = 0 :=
        (hy.mul_left_eq_zero.trans hx.mul_left_eq_zero).symm
    _ ↔ f (-(N : R)) * f ((x : R) - (y : R)) = 0 := by rw [ht]
    _ ↔ f (x : R) = f (y : R) := by rw [hN.mul_right_eq_zero, map_sub, sub_eq_zero]

/-- The orbit-signature polynomial controls the displacement with a unit denominator. -/
theorem stepValue_displacement (N x : Rˣ) :
    (stepValue N x - (x : R)) * (x : R) = orbitPolynomial (N : R) (x : R) := by
  rw [orbitPolynomial_expansion]
  have hx : (x : R) * ↑(x⁻¹) = 1 := x.val_inv
  calc
    (stepValue N x - (x : R)) * (x : R) =
        2 * (x : R) + (N : R) * ((x : R) * ↑(x⁻¹)) - (x : R) ^ 2 := by
      unfold stepValue translatedUnitPartner
      ring
    _ = _ := by rw [hx]; ring

/-- The signature has the same vanishing precision before and after a step. -/
theorem map_orbitPolynomial_step_eq_zero_iff {S : Type*} [CommRing S]
    (f : R →+* S) (N x : Rˣ) :
    f (orbitPolynomial (N : R) (stepValue N x)) = 0 ↔
      f (orbitPolynomial (N : R) (x : R)) = 0 := by
  have ht := congrArg f
    (orbitPolynomial_transform (N : R) (x : R) ↑(x⁻¹) x.val_inv)
  have hx : IsUnit (f ((x : R) ^ 2)) := f.isUnit_map (x.isUnit.pow 2)
  have hN : IsUnit (f (-(N : R))) := f.isUnit_map N.isUnit.neg
  change f (orbitPolynomial (N : R) (stepValue N x) * (x : R) ^ 2) =
    f (-(N : R) * orbitPolynomial (N : R) (x : R)) at ht
  simp only [map_mul] at ht
  calc
    f (orbitPolynomial (N : R) (stepValue N x)) = 0 ↔
      f (orbitPolynomial (N : R) (stepValue N x)) * f ((x : R) ^ 2) = 0 :=
        hx.mul_left_eq_zero.symm
    _ ↔ f (-(N : R)) * f (orbitPolynomial (N : R) (x : R)) = 0 := by rw [ht]
    _ ↔ f (orbitPolynomial (N : R) (x : R)) = 0 := hN.mul_right_eq_zero

end Ring

abbrev DyadicRing (k : ℕ) := ZMod (2 ^ k)
abbrev DyadicState (k : ℕ) := (DyadicRing k)ˣ

/-- Two is nilpotent modulo every power of two, including the trivial ring. -/
theorem two_isNilpotent (k : ℕ) : IsNilpotent (2 : DyadicRing k) := by
  refine ⟨k, ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ k)

/-- Thus the actual translated partner remains a valid invertible state. -/
theorem stepValue_isUnit {k : ℕ} (N x : DyadicState k) :
    IsUnit (stepValue N x) := by
  exact (two_isNilpotent k).isUnit_add_right_of_commute
    (N.isUnit.mul (x⁻¹).isUnit) (Commute.all _ _)

/-- The actual modular walk; its value is exactly `2 + N*x⁻¹`. -/
noncomputable def step {k : ℕ} (N x : DyadicState k) : DyadicState k :=
  (stepValue_isUnit N x).unit

theorem coe_step {k : ℕ} (N x : DyadicState k) :
    (step N x : DyadicRing k) = stepValue N x :=
  (stepValue_isUnit N x).unit_spec

theorem step_injective {k : ℕ} (N : DyadicState k) :
    Function.Injective (step N) := by
  intro x y h
  apply translatedUnitPartner_injective N
  simpa only [coe_step] using congrArg (fun z : DyadicState k => (z : DyadicRing k)) h

theorem step_bijective {k : ℕ} (N : DyadicState k) :
    Function.Bijective (step N) :=
  ⟨step_injective N, Finite.surjective_of_injective (step_injective N)⟩

theorem sub_two_isUnit {k : ℕ} (y : DyadicState k) :
    IsUnit ((y : DyadicRing k) - 2) := by
  simpa only [sub_eq_add_neg] using
    (two_isNilpotent k).neg.isUnit_add_left_of_commute y.isUnit (Commute.all _ _)

noncomputable def subtractTwo {k : ℕ} (y : DyadicState k) : DyadicState k :=
  (sub_two_isUnit y).unit

theorem coe_subtractTwo {k : ℕ} (y : DyadicState k) :
    (subtractTwo y : DyadicRing k) = (y : DyadicRing k) - 2 :=
  (sub_two_isUnit y).unit_spec

/-- The explicit reverse map is `N * (y-2)⁻¹`. -/
noncomputable def previous {k : ℕ} (N y : DyadicState k) : DyadicState k :=
  N * (subtractTwo y)⁻¹

theorem previous_step {k : ℕ} (N x : DyadicState k) :
    previous N (step N x) = x := by
  have hs : subtractTwo (step N x) = N * x⁻¹ := by
    apply Units.ext
    simp only [coe_subtractTwo, coe_step, stepValue, translatedUnitPartner, Units.val_mul]
    ring
  simp only [previous, hs, mul_inv_rev, inv_inv]
  simp

theorem step_previous {k : ℕ} (N y : DyadicState k) :
    step N (previous N y) = y := by
  have hu : N * (previous N y)⁻¹ = subtractTwo y := by
    simp [previous, mul_comm]
  apply Units.ext
  rw [coe_step]
  change 2 + (N : DyadicRing k) * ↑((previous N y)⁻¹) = (y : DyadicRing k)
  rw [← Units.val_mul, hu, coe_subtractTwo]
  ring

/-- The walk is a permutation of all odd residues modulo `2^k`. -/
noncomputable def stepEquiv {k : ℕ} (N : DyadicState k) :
    Equiv.Perm (DyadicState k) where
  toFun := step N
  invFun := previous N
  left_inv := previous_step N
  right_inv := step_previous N

/-- Forget high bits by the canonical reduction map. -/
def lowerProjection {j k : ℕ} (hjk : j ≤ k) : DyadicRing k →+* DyadicRing j :=
  ZMod.castHom (pow_dvd_pow 2 hjk) _

/-- A single walk step preserves and reflects equality of all lower bits. -/
theorem step_lower_eq_iff {j k : ℕ} (hjk : j ≤ k) (N x y : DyadicState k) :
    lowerProjection hjk (step N x : DyadicRing k) =
      lowerProjection hjk (step N y : DyadicRing k) ↔
    lowerProjection hjk (x : DyadicRing k) = lowerProjection hjk (y : DyadicRing k) := by
  simp only [coe_step]
  exact map_stepValue_eq_iff (lowerProjection hjk) N x y

/-- The same exact low-bit equivalence holds after every number of steps. -/
theorem iterate_lower_eq_iff {j k : ℕ} (hjk : j ≤ k)
    (N x y : DyadicState k) (n : ℕ) :
    lowerProjection hjk ((step N)^[n] x : DyadicRing k) =
      lowerProjection hjk ((step N)^[n] y : DyadicRing k) ↔
    lowerProjection hjk (x : DyadicRing k) = lowerProjection hjk (y : DyadicRing k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_lower_eq_iff, ih]

/-- Injectivity survives arbitrary finite iteration. -/
theorem iterate_injective {k : ℕ} (N : DyadicState k) (n : ℕ) :
    Function.Injective ((step N)^[n]) := (step_injective N).iterate n

/-- Exact fixed-point criterion for the actual modular state transition. -/
theorem step_eq_self_iff {k : ℕ} (N x : DyadicState k) :
    step N x = x ↔ orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0 := by
  rw [← Units.val_inj, coe_step]
  calc
    stepValue N x = (x : DyadicRing k) ↔ stepValue N x - (x : DyadicRing k) = 0 :=
      sub_eq_zero.symm
    _ ↔ (stepValue N x - (x : DyadicRing k)) * (x : DyadicRing k) = 0 :=
      x.isUnit.mul_left_eq_zero.symm
    _ ↔ orbitPolynomial (N : DyadicRing k) (x : DyadicRing k) = 0 := by
      rw [stepValue_displacement]

/-- Every dyadic vanishing level of the orbit signature is invariant. -/
theorem step_signature_lower_eq_zero_iff {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicState k) :
    lowerProjection hjk (orbitPolynomial (N : DyadicRing k)
      (step N x : DyadicRing k)) = 0 ↔
    lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  rw [coe_step]
  exact map_orbitPolynomial_step_eq_zero_iff (lowerProjection hjk) N x

/-- Thus the signature's entire truncated two-adic valuation is invariant along the walk. -/
theorem iterate_signature_lower_eq_zero_iff {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicState k) (n : ℕ) :
    lowerProjection hjk (orbitPolynomial (N : DyadicRing k)
      ((step N)^[n] x : DyadicRing k)) = 0 ↔
    lowerProjection hjk (orbitPolynomial (N : DyadicRing k) (x : DyadicRing k)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_signature_lower_eq_zero_iff, ih]

/-- Every supplied odd natural number defines a valid modular parameter or state. -/
def ofOdd (k N : ℕ) (hN : Odd N) : DyadicState k :=
  ZMod.unitOfCoprime N (hN.coprime_two_right.pow_right k)

theorem coe_ofOdd (k N : ℕ) (hN : Odd N) :
    (ofOdd k N hN : DyadicRing k) = N := rfl

end KnownNReversibility.Dyadic
