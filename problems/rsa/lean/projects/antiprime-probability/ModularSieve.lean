import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NthRewrite

/-! Exact multiplicative residue sieves, their CRT product, and the factor-sum projection. -/
namespace Antiprime.ModularSieve

/-- All ordered pairs in a commutative ring with the designated product. -/
def PairFiber (R : Type*) [CommRing R] (c : R) := {z : R × R // z.1 * z.2 = c}

private theorem first_unit {R : Type*} [CommRing R] {c : R} (hc : IsUnit c)
    (z : PairFiber R c) : IsUnit z.val.1 :=
  isUnit_of_mul_isUnit_left (z.property.symm ▸ hc)

/-- Every unit first coordinate has exactly one possible partner when the product is a unit. -/
noncomputable def unitEquiv {R : Type*} [CommRing R] {c : R} (hc : IsUnit c) :
    Rˣ ≃ PairFiber R c where
  toFun u := ⟨((u : R), (↑(u⁻¹) : R) * c), by simp [← mul_assoc]⟩
  invFun z := (first_unit hc z).unit
  left_inv u := by apply Units.ext; exact (first_unit hc _).unit_spec
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (first_unit hc z).unit_spec
    · change (↑((first_unit hc z).unit⁻¹) : R) * c = z.val.2
      let u := (first_unit hc z).unit
      calc
        (↑(u⁻¹) : R) * c = ↑(u⁻¹) * (z.val.1 * z.val.2) :=
          congrArg (fun t : R => (↑(u⁻¹) : R) * t) z.property.symm
        _ = ↑(u⁻¹) * ((u : R) * z.val.2) :=
          congrArg (fun t : R => (↑(u⁻¹) : R) * (t * z.val.2)) (first_unit hc z).unit_spec.symm
        _ = _ := by simp [← mul_assoc]

theorem first_projection {R : Type*} [CommRing R] {c : R} (hc : IsUnit c) (x : R) :
    (∃ y, x*y=c) ↔ IsUnit x := by
  constructor
  · rintro ⟨y,hy⟩
    exact isUnit_of_mul_isUnit_left (hy.symm ▸ hc)
  · intro hx
    use (↑(hx.unit⁻¹) : R)*c
    nth_rw 1 [← hx.unit_spec]
    simp [← mul_assoc]

/-- For coprime input and modulus, exactly φ(m) ordered residue pairs survive. -/
theorem count_pairs (N m : ℕ) [NeZero m] (h : N.Coprime m) :
    Nat.card (PairFiber (ZMod m) (N : ZMod m)) = m.totient := by
  rw [← Nat.card_congr (unitEquiv ((ZMod.isUnit_iff_coprime N m).2 h))]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem residue_first_projection (N m x : ℕ) (h : N.Coprime m) :
    (∃ y : ZMod m, (x : ZMod m)*y=N) ↔ x.Coprime m :=
  (first_projection ((ZMod.isUnit_iff_coprime N m).2 h) (x : ZMod m)).trans
    (ZMod.isUnit_iff_coprime x m)

/-- For coprime moduli, the complete factor-pair sieve is the product of the two local sieves. -/
noncomputable def crtEquiv (N m k : ℕ) (h : m.Coprime k) :
    PairFiber (ZMod (m*k)) (N : ZMod (m*k)) ≃
      PairFiber (ZMod m) (N : ZMod m) × PairFiber (ZMod k) (N : ZMod k) := by
  let e := ZMod.chineseRemainder h
  have hc : e (N : ZMod (m*k)) = ((N : ZMod m), (N : ZMod k)) := map_natCast e N
  refine
    { toFun := fun z => (⟨((e z.val.1).1, (e z.val.2).1), ?_⟩,
                         ⟨((e z.val.1).2, (e z.val.2).2), ?_⟩)
      invFun := fun z => ⟨(e.symm (z.1.val.1,z.2.val.1),e.symm (z.1.val.2,z.2.val.2)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact congrArg Prod.fst ((map_mul e _ _).symm.trans ((congrArg e z.property).trans hc))
  · exact congrArg Prod.snd ((map_mul e _ _).symm.trans ((congrArg e z.property).trans hc))
  · apply e.injective
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hc]
    exact Prod.ext z.1.property z.2.property
  · intro z
    apply Subtype.ext
    simp
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp

/-- A sum survives over any field of characteristic different from two exactly
when its quadratic discriminant is square, including the repeated-root case. -/
theorem sum_projection {F : Type*} [Field F] (two : (2:F) ≠ 0) (c s : F) :
    (∃ x y : F, x*y=c ∧ x+y=s) ↔ ∃ d : F, d^2=s^2-4*c := by
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    exact ⟨x-y, by ring⟩
  · rintro ⟨d,hd⟩
    refine ⟨(s+d)/2,(s-d)/2,?_,?_⟩
    · field_simp
      linear_combination -hd
    · field_simp
      ring

end Antiprime.ModularSieve
