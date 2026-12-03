import GeneralSieve

/-! # Selecting an exact subfamily of sieves

For a prescribed menu of observable tests, its strongest separate filters
define a set-cover instance on the false candidates. Conversely every
finite set-cover instance is realized by binary tests with one witness.
This is a reduction for general test selection, independent of factoring.
-/
namespace Antiprime.SieveSelection

open GeneralSieve

variable {X I : Type*} {V : I → Type*}

/-- Survivors of all the selected, strongest one-observation tests. -/
def survivors (W : Set X) (f : (i : I) → X → V i) (S : Set I) : Set X :=
  {x | ∀ i ∈ S, f i x ∈ labels (f i) W}

theorem witnesses_survive (W : Set X) (f : (i : I) → X → V i) (S : Set I) :
    W ⊆ survivors W f S := fun x hx _ _ => ⟨x,hx,rfl⟩

/-- With this selected menu, the surviving points form the least possible
candidate set among all independently sound one-observation filters. -/
theorem least_separate (W : Set X) (f : (i : I) → X → V i) (S : Set I)
    (A : (i : I) → Set (V i)) (hA : ∀ i ∈ S, Sound (f i) W (A i)) :
    survivors W f S ⊆ {x | ∀ i ∈ S, f i x ∈ A i} := by
  intro x hx i hi
  exact (sound_iff (f i) W (A i)).1 (hA i hi) (hx i hi)

/-- Each false candidate must be rejected somewhere in the selected menu. -/
theorem exact_iff_cover (W : Set X) (f : (i : I) → X → V i) (S : Set I) :
    survivors W f S = W ↔ ∀ x ∉ W, ∃ i ∈ S, f i x ∉ labels (f i) W := by
  classical
  constructor
  · intro h x hx
    by_contra! hall
    exact hx (h ▸ (show x ∈ survivors W f S from hall))
  · intro h
    apply Set.Subset.antisymm _ (witnesses_survive W f S)
    intro x hx
    by_contra hnot
    obtain ⟨i, hi, hreject⟩ := h x hnot
    exact hreject (hx i hi)

variable {U : Type*}

/-- Binary test associated with one set of a set-cover instance.
The added witness is none; an element of the universe is a false candidate. -/
def binaryTest (D : I → U → Bool) (i : I) :
    Option U → Bool
  | none => false
  | some u => D i u

theorem binary_labels (D : I → U → Bool) (i : I) :
    labels (binaryTest D i) {none} = {false} := by
  ext b
  simp [labels,binaryTest]

/-- Exact set-cover embedding for each selected subfamily. -/
theorem binary_selection_iff (D : I → U → Bool) (S : Set I) :
    survivors ({none} : Set (Option U)) (binaryTest D) S = {none} ↔
    ∀ u, ∃ i ∈ S, D i u = true := by
  rw [exact_iff_cover]
  constructor
  · intro h u
    obtain ⟨i,hi,hreject⟩ := h (some u) (by simp)
    exact ⟨i,hi,by simpa [binary_labels,binaryTest] using hreject⟩
  · intro h x hx
    cases x with
    | none => simp at hx
    | some u =>
      obtain ⟨i,hi,hu⟩ := h u
      exact ⟨i,hi,by simp [binary_labels,binaryTest,hu]⟩

/-- The selected-size constraint is preserved exactly for every budget k.
Finite universes and finite menus give the decision version of Set Cover. -/
theorem budget_preserved (D : I → U → Bool) (k : ℕ) :
    (∃ S : Finset I, S.card ≤ k ∧ survivors ({none} : Set (Option U)) (binaryTest D) S = {none}) ↔
    ∃ S : Finset I, S.card ≤ k ∧ ∀ u, ∃ i ∈ S, D i u = true := by
  constructor
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (binary_selection_iff D (↑S)).1 hS⟩
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (binary_selection_iff D (↑S)).2 hS⟩

end Antiprime.SieveSelection
