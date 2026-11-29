module

public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DoubleDigits.Layers
variable {A : Type}

/-- Read a fixed number of blocks, with a unique successful next action at every step. -/
def uniqueLayers : ℕ → (List (Option A) → Prop) → Prop
  | 0, p => p []
  | n+1, p => ∃! z, uniqueLayers n (fun zs => p (z::zs))

def alternating : ℕ → (List A → Prop) → Prop
  | 0, p => p []
  | n+1, p => ∀ a, ¬ alternating n (fun xs => p (a::xs))

def zeros (zs : List (Option A)) := ∀ z ∈ zs, z = none

/-- After the first baseline symbol, all remaining symbols must also be baselines. -/
def guardedRelation (p : List A → Prop) : List (Option A) → Prop
  | [] => p []
  | none :: zs => zeros zs
  | some a :: zs => guardedRelation (fun xs => p (a::xs)) zs

theorem alwaysFalse (n : ℕ) : ¬ uniqueLayers (A := A) n (fun _ => False) := by
  induction n with
  | zero => exact id
  | succ n ih => rintro ⟨_,h,_⟩; exact ih h

theorem baselineOnly (n : ℕ) : uniqueLayers (A := A) n zeros := by
  induction n with
  | zero => simp [uniqueLayers,zeros]
  | succ n ih =>
    refine ⟨none,?_,?_⟩
    · have e : (fun zs : List (Option A) => zeros (none::zs)) = zeros := by
        funext zs; simp [zeros]
      change uniqueLayers n (fun zs => zeros (none::zs))
      rw [e]
      exact ih
    · rintro (_|a) h
      · rfl
      · exfalso
        have e : (fun zs : List (Option A) => zeros (some a::zs)) = (fun _ => False) := by
          funext zs; simp [zeros]
        change uniqueLayers n (fun zs => zeros (some a::zs)) at h
        rw [e] at h
        exact alwaysFalse n h

/-- Nesting exactly-one tests implements any fixed number of alternating quantifiers. -/
theorem uniqueLayers_iff (n : ℕ) (p : List A → Prop) :
    uniqueLayers n (guardedRelation p) ↔ alternating n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨z,hz,hu⟩ a ha
      have h₀ : uniqueLayers n (fun zs => guardedRelation p (none::zs)) := baselineOnly n
      have h₁ : uniqueLayers n (fun zs => guardedRelation p (some a::zs)) :=
        (ih (fun xs => p (a::xs))).mpr ha
      exact Option.some_ne_none a ((hu (some a) h₁).trans (hu none h₀).symm)
    · intro h
      refine ⟨none,baselineOnly n,?_⟩
      rintro (_|a) ha
      · rfl
      · exact (h a ((ih _).mp ha)).elim

end DoubleDigits.Layers
