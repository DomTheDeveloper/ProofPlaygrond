import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card

/-! The padding step from three-dimensional matching to the variable-size
sunflower problem. Edges are indexed, and incidence is a predicate on vertices. -/

namespace PrimeProductProofs.Packing

def DisjointSelection {I V : Type*} (edge : I → V → Prop) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v, ¬ (edge i v ∧ edge j v)

def ConstantIntersection {I V : Type*} (edge : I → V → Prop) (s : Finset I) : Prop :=
  ∃ core : V → Prop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ v, (edge i v ∧ edge j v) ↔ core v

/-- Each added edge has its own three vertices, indexed by `Fin 3`. -/
def padded {m : ℕ} {V : Type*} (edge : Fin m → V → Prop) :
    Fin m ⊕ Fin (m+1) → V ⊕ (Fin (m+1) × Fin 3) → Prop
  | .inl i, .inl v => edge i v
  | .inr j, .inr v => v.1 = j
  | _, _ => False

/-- A matching of size at least t exists exactly when the padded family has
a sunflower of size at least t+m+1. The projection in the reverse direction
recovers a matching from any witness. -/
theorem padding_iff {m t : ℕ} (ht : 0 < t) {V : Type*} (edge : Fin m → V → Prop) :
    (∃ s : Finset (Fin m), t ≤ s.card ∧ DisjointSelection edge s) ↔
    ∃ s : Finset (Fin m ⊕ Fin (m+1)), t + (m+1) ≤ s.card ∧
      ConstantIntersection (padded edge) s := by
  classical
  constructor
  · rintro ⟨s, hsize, hdis⟩
    refine ⟨s.disjSum Finset.univ, by simpa using hsize, fun _ => False, ?_⟩
    intro i hi j hj hij v
    refine iff_false_intro ?_
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        cases v with
        | inl x =>
          exact hdis i (Finset.inl_mem_disjSum.mp hi) j (Finset.inl_mem_disjSum.mp hj)
            (fun he => hij (congrArg Sum.inl he)) x
        | inr x => simp [padded]
      | inr j => cases v <;> simp [padded]
    | inr i =>
      cases j with
      | inl j => cases v <;> simp [padded]
      | inr j =>
        cases v with
        | inl x => simp [padded]
        | inr x =>
          rintro ⟨hi', hj'⟩
          exact hij (congrArg Sum.inr (hi'.symm.trans hj'))
  · rintro ⟨s, hsize, core, hcore⟩
    have hcount : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    have hleft : s.toLeft.card ≤ m := by simpa using Finset.card_le_univ s.toLeft
    have hright : s.toRight.card ≤ m+1 := by simpa using Finset.card_le_univ s.toRight
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.toLeft.card by omega)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < s.toRight.card by omega)
    have emptyCore (v) : ¬ core v := by
      intro hv
      have h := (hcore (.inl i) (Finset.mem_toLeft.mp hi) (.inr j) (Finset.mem_toRight.mp hj)
        (by simp) v).mpr hv
      cases v <;> simp [padded] at h
    refine ⟨s.toLeft, by omega, ?_⟩
    intro a ha b hb hab v h
    exact emptyCore (.inl v) ((hcore (.inl a) (Finset.mem_toLeft.mp ha)
      (.inl b) (Finset.mem_toLeft.mp hb) (fun e => hab (Sum.inl.inj e)) (.inl v)).mp h)

end PrimeProductProofs.Packing
