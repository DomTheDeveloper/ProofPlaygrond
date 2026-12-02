import FactoringLean.Certificate
import Mathlib.Data.Fintype.Pigeonhole

namespace FactoringLean.Certificate

/-- A three-dimensional box guarantees a signed relation at cube-root height.
The residue map in this proof uses the factors. Parity and signs are unrestricted. -/
theorem cube_relation (p q : ℤ) (M B : ℕ) (hM : 0<M) (hc : M<(B+1)^3) :
    ∃ v : Triple, v≠⟨0,0,0⟩ ∧ height v≤(B:ℤ) ∧ aligned p q M v := by
  let I := Fin (B+1) × Fin (B+1) × Fin (B+1)
  let form (i : I) : ℤ := p*i.1 - q*i.2.1 - i.2.2
  have hm : 0<(M:ℤ) := by exact_mod_cast hM
  let f (i : I) : Fin M := ⟨((form i)%M).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ hm.ne')).mpr (Int.emod_lt_of_pos _ hm)⟩
  have hcard : Fintype.card (Fin M)<Fintype.card I := by
    simpa [I,pow_succ,mul_assoc] using hc
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let v : Triple := ⟨(i.1:ℤ)-j.1,(i.2.1:ℤ)-j.2.1,(i.2.2:ℤ)-j.2.2⟩
  have hzero (x y : Fin (B+1)) (hz : (x:ℤ)-y=0) : x=y := Fin.ext (by omega)
  have hd (x y : Fin (B+1)) : |(x:ℤ)-y|≤B := by have := x.isLt; have := y.isLt; rw [abs_le]; omega
  refine ⟨v,?_,max_le (hd ..) (max_le (hd ..) (hd ..)),?_⟩
  · intro hz
    have h₁ := congrArg Triple.x hz
    have h₂ := congrArg Triple.y hz
    have h₃ := congrArg Triple.z hz
    exact hij (Prod.ext (hzero _ _ h₁) (Prod.ext (hzero _ _ h₂) (hzero _ _ h₃)))
  · have hval := congrArg Fin.val he
    change ((form i)%M).toNat=((form j)%M).toNat at hval
    have heq : form j ≡ form i [ZMOD (M:ℤ)] := by
      change (form j)%M=(form i)%M
      have := Int.emod_nonneg (form i) hm.ne'
      have := Int.emod_nonneg (form j) hm.ne'
      omega
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp heq
    refine ⟨k,?_⟩
    rw [←hk]
    dsimp [form,v]
    ring

end FactoringLean.Certificate
