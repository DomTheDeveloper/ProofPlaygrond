import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace Bridge.Graph

/-- A direction supports a pair if the displayed linear combination equals e.
    Over the residue rings in the experiment, a unit product forces both coordinates to be units. -/
def supports {R : Type*} [CommRing R] (u v e x y : R) := u*x-v*y=e

/-- Swapping and negating the hidden pair preserves the offset and swaps the slopes. -/
theorem swap_neg {R : Type*} [CommRing R] (u v e x y : R) :
    supports u v e x y ↔ supports v u e (-y) (-x) := by
  unfold supports
  rw [show v*(-y)-u*(-x)=u*x-v*y by ring]

/-- A vertex is an ordered pair above the given product. -/
def Vertex {R : Type*} [CommRing R] (N : R) := {z : R × R // z.1*z.2=N}

def flip {R : Type*} [CommRing R] {N : R} (z : Vertex N) : Vertex N :=
  ⟨(-z.val.2,-z.val.1),by simpa [mul_comm] using z.property⟩

theorem flip_involutive {R : Type*} [CommRing R] {N : R} : Function.Involutive (@flip R _ N) := by
  rintro ⟨⟨x,y⟩,hz⟩
  apply Subtype.ext
  simp [flip]

/-- Adjacent vertices are supported by the very same admissible equation. -/
def edge {R : Type*} [CommRing R] {N : R} (allow : R → R → R → Prop) (z w : Vertex N) :=
  z ≠ w ∧ ∃ u v e, allow u v e ∧ supports u v e z.val.1 z.val.2 ∧
    supports u v e w.val.1 w.val.2

theorem edge_flip {R : Type*} [CommRing R] {N : R} (allow : R → R → R → Prop)
    (swap : ∀ u v e, allow u v e → allow v u e) (z w : Vertex N) :
    edge allow z w ↔ edge allow (flip z) (flip w) := by
  have forward (a b : Vertex N) (h : edge allow a b) : edge allow (flip a) (flip b) := by
    obtain ⟨hne,u,v,e,ha,h₁,h₂⟩ := h
    refine ⟨(flip_involutive.injective.ne hne),v,u,e,swap u v e ha,?_,?_⟩
    · exact (swap_neg ..).mp h₁
    · exact (swap_neg ..).mp h₂
  constructor
  · exact forward z w
  · intro h
    have hf := forward (flip z) (flip w) h
    rwa [flip_involutive z, flip_involutive w] at hf

/-- The two sides have bijective full neighbor sets. -/
def neighborEquiv {R : Type*} [CommRing R] {N : R} (allow : R → R → R → Prop)
    (swap : ∀ u v e, allow u v e → allow v u e) (z : Vertex N) :
    {w : Vertex N // edge allow z w} ≃ {w : Vertex N // edge allow (flip z) w} where
  toFun w := ⟨flip w.val,(edge_flip allow swap z w.val).mp w.property⟩
  invFun w := ⟨flip w.val,by
    have h := (edge_flip allow swap (flip z) w.val).mp w.property
    rwa [flip_involutive z] at h⟩
  left_inv w := Subtype.ext (flip_involutive w.val)
  right_inv w := Subtype.ext (flip_involutive w.val)

/-- For equal slopes the same equation supports both orientations. -/
theorem equal_slope {R : Type*} [CommRing R] {N : R} (u e : R) (z : Vertex N) :
    supports u u e z.val.1 z.val.2 ↔ supports u u e (flip z).val.1 (flip z).val.2 :=
  swap_neg ..

end Bridge.Graph
