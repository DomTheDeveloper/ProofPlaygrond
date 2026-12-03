import DyadicOrbitIsometry

/-!
# Compatible reduction of dyadic orbit states

By Dom the Developer.

The canonical reduction modulo a smaller power of two maps units to units
and commutes with the translated partner map and all its finite iterates.
The orbit-signature polynomial reduces by the same ring homomorphism.
All statements include the trivial modulus `2^0 = 1`.
-/

namespace KnownNReversibility.Dyadic

/-- Reduction of an invertible state to a smaller dyadic modulus. -/
def lowerState {j k : ℕ} (hjk : j ≤ k) : DyadicState k →* DyadicState j :=
  Units.map (lowerProjection hjk).toMonoidHom

@[simp]
theorem coe_lowerState {j k : ℕ} (hjk : j ≤ k) (x : DyadicState k) :
    (lowerState hjk x : DyadicRing j) = lowerProjection hjk (x : DyadicRing k) := rfl

/-- A supplied odd integer gives compatible unit states at every precision. -/
@[simp]
theorem lowerState_ofOdd {j k : ℕ} (hjk : j ≤ k) (N : ℕ) (hN : Odd N) :
    lowerState hjk (ofOdd k N hN) = ofOdd j N hN := by
  apply Units.ext
  simp only [coe_lowerState, coe_ofOdd, map_natCast]

/-- Reduction commutes with the signature polynomial itself, not just its zeros. -/
theorem lowerProjection_orbitPolynomial {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicRing k) :
    lowerProjection hjk (orbitPolynomial N x) =
      orbitPolynomial (lowerProjection hjk N) (lowerProjection hjk x) := by
  simp only [orbitPolynomial, map_sub, map_add, map_pow, map_one]

/-- The high-precision step reduces to the actual lower-precision step. -/
theorem lowerState_step {j k : ℕ} (hjk : j ≤ k) (N x : DyadicState k) :
    lowerState hjk (step N x) = step (lowerState hjk N) (lowerState hjk x) := by
  apply Units.ext
  simp only [coe_lowerState, coe_step]
  simp [stepValue, translatedUnitPartner, lowerState, map_ofNat]

/-- Every finite orbit prefix reduces to the corresponding lower-precision prefix. -/
theorem lowerState_iterate {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicState k) (n : ℕ) :
    lowerState hjk ((step N)^[n] x) =
      (step (lowerState hjk N))^[n] (lowerState hjk x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', lowerState_step,
        Function.iterate_succ_apply', ih]

theorem lowerProjection_refl (k : ℕ) :
    lowerProjection (le_refl k) = RingHom.id (DyadicRing k) := by
  exact RingHom.ext_zmod _ _

/-- Passing through an intermediate precision does not change the reduction. -/
theorem lowerProjection_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (lowerProjection hij).comp (lowerProjection hjk) = lowerProjection (hij.trans hjk) := by
  exact RingHom.ext_zmod _ _

@[simp]
theorem lowerState_refl (k : ℕ) (x : DyadicState k) :
    lowerState (le_refl k) x = x := by
  apply Units.ext
  change lowerProjection (le_refl k) (x : DyadicRing k) = (x : DyadicRing k)
  rw [lowerProjection_refl]
  rfl

/-- Unit-state reduction is likewise compatible with intermediate precisions. -/
theorem lowerState_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : DyadicState k) :
    lowerState hij (lowerState hjk x) = lowerState (hij.trans hjk) x := by
  apply Units.ext
  change lowerProjection hij (lowerProjection hjk (x : DyadicRing k)) =
    lowerProjection (hij.trans hjk) (x : DyadicRing k)
  exact congrArg (fun f : DyadicRing k →+* DyadicRing i => f (x : DyadicRing k))
    (lowerProjection_comp hij hjk)

/-- Equality of reduced unit states is exactly equality of their lower bits. -/
theorem lowerState_eq_iff {j k : ℕ} (hjk : j ≤ k) (x y : DyadicState k) :
    lowerState hjk x = lowerState hjk y ↔
      lowerProjection hjk (x : DyadicRing k) = lowerProjection hjk (y : DyadicRing k) := by
  constructor
  · intro h
    exact congrArg (fun u : DyadicState j => (u : DyadicRing j)) h
  · intro h
    exact Units.ext h

/-- Low-bit equality along the original orbit is equality along the reduced orbit. -/
theorem iterate_lower_eq_iff_reduced_orbit {j k : ℕ} (hjk : j ≤ k)
    (N x : DyadicState k) (m n : ℕ) :
    lowerProjection hjk ((step N)^[m] x : DyadicRing k) =
      lowerProjection hjk ((step N)^[n] x : DyadicRing k) ↔
    (step (lowerState hjk N))^[m] (lowerState hjk x) =
      (step (lowerState hjk N))^[n] (lowerState hjk x) := by
  rw [← lowerState_eq_iff, lowerState_iterate, lowerState_iterate]

end KnownNReversibility.Dyadic
