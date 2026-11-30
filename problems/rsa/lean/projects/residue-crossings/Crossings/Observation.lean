module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Lean.Elab.Tactic.Omega

/-!
# What an observation determines

These are information-theoretic statements.  Existence of a decoder does not
give an algorithm or a running-time bound.  The general factorization criterion
is already present in mathlib as `Function.factorsThrough_iff`.
-/

@[expose] public section

namespace Crossings

section Observation

variable {X Y Z W : Type*}

/-- Exact recoverability from an observation is constancy on its fibers. -/
theorem decoder_iff_fiber_constant [Nonempty Z] (obs : X → Y) (target : X → Z) :
    (∃ decode : Y → Z, ∀ x, decode (obs x) = target x) ↔
      ∀ x x', obs x = obs x' → target x = target x' := by
  constructor
  · rintro ⟨decode, hdecode⟩ x x' h
    rw [← hdecode x, ← hdecode x', h]
  · intro h
    have hf : Function.FactorsThrough target obs := fun {x x'} heq => h x x' heq
    obtain ⟨decode, hdecode⟩ := Function.factorsThrough_iff target |>.mp hf
    exact ⟨decode, fun x => (congrFun hdecode x).symm⟩

/-- A single collision with different target values rules out every decoder. -/
theorem collision_obstructs_decoder (obs : X → Y) (target : X → Z)
    (x x' : X) (hobs : obs x = obs x') (htarget : target x ≠ target x') :
    ¬ ∃ decode : Y → Z, ∀ z, decode (obs z) = target z := by
  rintro ⟨decode, hd⟩
  apply htarget
  rw [← hd x, ← hd x', hobs]

/-- Deterministic postprocessing cannot split an existing observation fiber. -/
theorem postprocessing_preserves_collision (obs : X → Y) (post : Y → Z)
    {x x' : X} (h : obs x = obs x') : post (obs x) = post (obs x') :=
  congrArg post h

/-- Recoverability through a coarser observation implies recoverability through the original. -/
theorem decoder_of_postprocessing (obs : X → Y) (post : Y → Z) (target : X → W)
    (h : ∃ decode : Z → W, ∀ x, decode (post (obs x)) = target x) :
    ∃ decode : Y → W, ∀ x, decode (obs x) = target x := by
  obtain ⟨decode, hd⟩ := h
  exact ⟨decode ∘ post, hd⟩

/-- All features are set-theoretically determined by an injective observation.
This deliberately makes no claim that the decoder is efficiently computable. -/
theorem injective_observation_has_decoder [Nonempty Z] (obs : X → Y)
    (hinj : Function.Injective obs) (target : X → Z) :
    ∃ decode : Y → Z, ∀ x, decode (obs x) = target x := by
  apply (decoder_iff_fiber_constant obs target).2
  intro x x' h
  exact congrArg target (hinj h)

end Observation

/-- An ordered pair of distinct prime factors; the smaller factor is first. -/
def OrderedPrimePair := {z : ℕ × ℕ // z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2}

/-- Keeping the entire product loses no information on ordered prime pairs. -/
theorem ordered_prime_product_injective :
    Function.Injective (fun z : OrderedPrimePair => z.val.1 * z.val.2) := by
  intro x y h
  obtain ⟨⟨p, q⟩, hp, hq, hpq⟩ := x
  obtain ⟨⟨r, s⟩, hr, hs, hrs⟩ := y
  simp only at h
  have hpd : p ∣ r * s := h ▸ Nat.dvd_mul_right p q
  rcases hp.dvd_mul.mp hpd with hpr | hps
  · have hpr' : p = r := (Nat.dvd_prime hr).mp hpr |>.resolve_left hp.ne_one
    have hqs : q = s := Nat.eq_of_mul_eq_mul_left hp.pos (hpr' ▸ h)
    subst r
    subst s
    rfl
  · have hps' : p = s := (Nat.dvd_prime hs).mp hps |>.resolve_left hp.ne_one
    have hqr : q = r := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa [hps', Nat.mul_comm] using h
    omega

/-- In particular the smaller factor is a function of the full product.
This existence theorem is not a polynomial-time factoring algorithm. -/
theorem smaller_factor_has_set_theoretic_decoder :
    ∃ decode : ℕ → ℕ, ∀ z : OrderedPrimePair, decode (z.val.1 * z.val.2) = z.val.1 :=
  injective_observation_has_decoder _ ordered_prime_product_injective _

end Crossings
