import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Card

namespace Agreement.Locality

/-- Fixing the unit product leaves the relative error of *any* local predictor
    uniformly distributed when both unit inputs range freely. -/
def productError {G : Type*} [Group G] (s : G → G) : G × G ≃ G × G where
  toFun v := (v.1*v.2, v.1*(s (v.1*v.2))⁻¹)
  invFun v := (v.2*s v.1, (v.2*s v.1)⁻¹*v.1)
  left_inv := by rintro ⟨a,b⟩; simp [mul_assoc]
  right_inv := by rintro ⟨z,e⟩; simp [mul_assoc]

/-- Explicit fibre of the product and of any allowed subset of error values. -/
def fibre {G : Type*} [Group G] (s : G → G) (z : G) (E : Set G) :
    {v : G × G // v.1*v.2=z ∧ v.1*(s z)⁻¹∈E} ≃ E where
  toFun v := ⟨v.val.1*(s z)⁻¹,v.property.2⟩
  invFun t := ⟨(t.val*s z,(t.val*s z)⁻¹*z),by simp [mul_assoc,t.property]⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,h,hE⟩
    apply Subtype.ext
    dsimp
    simp [mul_assoc,←h]
  right_inv := by rintro ⟨e,he⟩; apply Subtype.ext; simp [mul_assoc]

theorem fibre_count {G : Type*} [Group G] (s : G → G) (z : G) (E : Set G)
    [Fintype E] [Fintype {v : G × G // v.1*v.2=z ∧ v.1*(s z)⁻¹∈E}] :
    Fintype.card {v : G × G // v.1*v.2=z ∧ v.1*(s z)⁻¹∈E} = Fintype.card E :=
  Fintype.card_congr (fibre s z E)

end Agreement.Locality
