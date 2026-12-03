module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Group

/-!
# Product fibers, unit twists, and exact residue ambiguity

All theorems concern *local group elements*.  They do not assert that twisting
the residues of prime factors produces another integer factorization of the
same N.  For a fixed modulus, arithmetic realization is proved separately using
Dirichlet's theorem.
-/

@[expose] public section

namespace Crossings

section ProductFibers

variable {G : Type*} [CommGroup G]

/-- Ordered decompositions of a known element as a product of two group elements. -/
abbrev ProductFiber (n : G) := {z : G × G // z.1 * z.2 = n}

/-- The first coordinate freely parametrizes every compatible ordered pair. -/
def productFiberEquiv (n : G) : G ≃ ProductFiber n where
  toFun x := ⟨(x, x⁻¹ * n), by simp⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨x, y⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change x⁻¹ * n = y
      rw [← h]
      simp

/-- Knowing a product in a finite group leaves exactly `card G` ordered pairs. -/
theorem product_fiber_card [Fintype G] [DecidableEq G] (n : G) :
    Fintype.card (ProductFiber n) = Fintype.card G :=
  Fintype.card_congr (productFiberEquiv n).symm

/-- A unit twist changes the two coordinates while preserving their product. -/
theorem twist_preserves_product (u x y : G) : (u * x) * (u⁻¹ * y) = x * y := by
  calc
    (u * x) * (u⁻¹ * y) = (u * u⁻¹) * (x * y) := by ac_rfl
    _ = x * y := by simp

/-- Conversely every pair with the same product is obtained by one such twist. -/
theorem same_product_iff_twist (x y x' y' : G) :
    x * y = x' * y' ↔ ∃ u : G, x' = u * x ∧ y' = u⁻¹ * y := by
  constructor
  · intro h
    refine ⟨x' * x⁻¹, by group, ?_⟩
    apply mul_left_cancel (a := x')
    calc
      x' * y' = x * y := h.symm
      _ = x' * ((x' * x⁻¹)⁻¹ * y) := by
        simp [mul_inv_rev, mul_comm, mul_left_comm]
  · rintro ⟨u, rfl, rfl⟩
    exact (twist_preserves_product u x y).symm

/-- A property is determined by the product exactly when all twists preserve it. -/
theorem product_fiber_constant_iff_twist_invariant {Z : Type*} (h : G × G → Z) :
    (∀ x y x' y', x * y = x' * y' → h (x, y) = h (x', y')) ↔
      ∀ u x y, h (u * x, u⁻¹ * y) = h (x, y) := by
  constructor
  · intro hh u x y
    exact hh _ _ _ _ (twist_preserves_product u x y)
  · intro hh x y x' y' heq
    obtain ⟨u, rfl, rfl⟩ := (same_product_iff_twist x y x' y').mp heq
    exact (hh u x y).symm

end ProductFibers

/-- For a unit target modulo m, the product-only constraint leaves phi(m)
ordered pairs of unit residues, with no primality claim about representatives. -/
theorem unit_residue_product_fiber_card (m : ℕ) [NeZero m]
    (n : (ZMod m)ˣ) :
    Fintype.card (ProductFiber n) = m.totient := by
  rw [product_fiber_card, ZMod.card_units_eq_totient]

end Crossings
