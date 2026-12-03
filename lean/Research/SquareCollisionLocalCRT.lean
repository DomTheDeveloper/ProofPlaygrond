import Research.SquareCollisionLocalClasses
import Mathlib.Data.Fintype.Prod

/-! # Multiplication of local center counts at coprime moduli -/

namespace Research.SquareCollisionLocalClasses

/-- Residues that survive the square-discriminant test at this modulus. -/
abbrev LocalCenter {R : Type*} [CommRing R] (N : R) :=
    {a : R // ∃ b : R, b^2 = a^2-N}

private def transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (N : R) :
    LocalCenter N ≃ LocalCenter (e N) where
  toFun a := ⟨e a.val, by
    obtain ⟨b,hb⟩ := a.property
    exact ⟨e b, by simpa only [map_sub, map_pow] using congrArg e hb⟩⟩
  invFun a := ⟨e.symm a.val, by
    obtain ⟨b,hb⟩ := a.property
    exact ⟨e.symm b, by simpa using congrArg e.symm hb⟩⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv a := by apply Subtype.ext; simp

private def split {R S : Type*} [CommRing R] [CommRing S] (N : R × S) :
    LocalCenter N ≃ LocalCenter N.1 × LocalCenter N.2 where
  toFun a := (⟨a.val.1, by
    obtain ⟨b,hb⟩ := a.property
    exact ⟨b.1, congrArg Prod.fst hb⟩⟩,
    ⟨a.val.2, by
    obtain ⟨b,hb⟩ := a.property
    exact ⟨b.2, congrArg Prod.snd hb⟩⟩)
  invFun a := ⟨(a.1.val,a.2.val), by
    obtain ⟨b,hb⟩ := a.1.property
    obtain ⟨c,hc⟩ := a.2.property
    exact ⟨(b,c), Prod.ext hb hc⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At independent moduli the permissible class counts multiply exactly. -/
theorem center_count_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (N : ℕ) :
    Fintype.card (LocalCenter (N : ZMod (m*n))) =
      Fintype.card (LocalCenter (N : ZMod m)) * Fintype.card (LocalCenter (N : ZMod n)) := by
  rw [← Fintype.card_prod]
  let e := ZMod.chineseRemainder h
  have ht := (transport e (N : ZMod (m*n))).trans (split _)
  simpa [map_natCast] using Fintype.card_congr ht

end Research.SquareCollisionLocalClasses
