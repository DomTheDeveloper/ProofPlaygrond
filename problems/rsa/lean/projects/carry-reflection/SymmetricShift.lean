import Init

/-!
# Reversing a permutation preserves the law of a symmetric observation

Take any bijection and its inverse. The two observation fibers are themselves
in bijection. Finite spaces therefore give exactly the same frequencies.
For modular words, take the permutation to be translation by a fixed shift.
-/

namespace SymmetricShift

/-- A symmetric statistic on the directed edges of a permutation has the same
fiber sizes when the permutation is reversed. The maps in the conclusion are
mutual inverses even on infinite types. -/
theorem fiber_bijection {α β : Type} (forward backward : α → α)
    (undo : ∀ x, backward (forward x) = x)
    (redo : ∀ y, forward (backward y) = y)
    (f : α → α → β) (symmetric : ∀ x y, f x y = f y x) (v : β) :
    ∃ (g : {x // f x (forward x) = v} → {y // f y (backward y) = v})
      (h : {y // f y (backward y) = v} → {x // f x (forward x) = v}),
      (∀ x, h (g x) = x) ∧ (∀ y, g (h y) = y) := by
  let g : {x // f x (forward x) = v} → {y // f y (backward y) = v} :=
    fun x => ⟨forward x.val, by
      rw [undo, symmetric (forward x.val) x.val]
      exact x.property⟩
  let h : {y // f y (backward y) = v} → {x // f x (forward x) = v} :=
    fun y => ⟨backward y.val, by
      rw [redo, symmetric (backward y.val) y.val]
      exact y.property⟩
  exact ⟨g, h, fun x => Subtype.ext (undo x.val), fun y => Subtype.ext (redo y.val)⟩

end SymmetricShift

