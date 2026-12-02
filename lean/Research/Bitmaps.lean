import Std
import RSA.ProductHulls

/-!
# Bitmap observations and information-preserving transformations

Author: Dom the Developer

This connects the bitmap viewpoint to the published packed Boolean rectangle
in RSA.ProductHulls and records the exact cost of scanning a finite bitmap.
The general impossibility statement is explicitly restricted to decoders
that use the supplied observation. It is not a lower bound for all algorithms.
-/

namespace Research.Bitmaps

def observe {α : Type} (tests : List (α → Bool)) (x : α) : List Bool :=
  tests.map (fun test => test x)

theorem bitmap_length {α : Type} (tests : List (α → Bool)) (x : α) :
    (observe tests x).length = tests.length := by simp [observe]

theorem same_tests_same_bitmap {α : Type} (tests : List (α → Bool)) (x y : α)
    (same : ∀ test ∈ tests, test x = test y) : observe tests x = observe tests y := by
  induction tests with
  | nil => rfl
  | cons test tests ih =>
      simp only [observe, List.map_cons]
      have first := same test (by simp)
      have rest := ih (fun t ht => same t (by simp [ht]))
      simpa only [observe, first] using congrArg (List.cons (test y)) rest

theorem transformation_preserves_collision {α β γ : Type}
    (observation : α → β) (transform : β → γ) (x y : α)
    (collision : observation x = observation y) :
    transform (observation x) = transform (observation y) := congrArg transform collision

theorem correct_decoder_separates_targets {α β γ : Type}
    (observation : α → β) (target : α → γ) (decode : β → γ)
    (correct : ∀ x, decode (observation x) = target x) (x y : α)
    (collision : observation x = observation y) : target x = target y := by
  rw [← correct x, ← correct y, collision]

theorem no_decoder_on_opposite_targets {α β γ : Type}
    (observation : α → β) (target : α → γ) (x y : α)
    (collision : observation x = observation y) (different : target x ≠ target y) :
    ¬ ∃ decode : β → γ, ∀ z, decode (observation z) = target z := by
  rintro ⟨decode, correct⟩
  exact different (correct_decoder_separates_targets observation target decode correct x y collision)

/-- A lossless encoder is injective; the decoder must actually be supplied. -/
theorem lossless_injective {α β : Type} (encode : α → β) (decode : β → α)
    (roundtrip : ∀ x, decode (encode x) = x) : Function.Injective encode := by
  intro x y same
  rw [← roundtrip x, ← roundtrip y, same]

def scanVisits : List Bool → Nat
  | [] => 0
  | _ :: xs => scanVisits xs + 1

theorem scan_visits_exact (xs : List Bool) : scanVisits xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scanVisits, ih]

theorem full_bitmap_scan_exact {α : Type} (tests : List (α → Bool)) (x : α) :
    scanVisits (observe tests x) = tests.length := by
  rw [scan_visits_exact, bitmap_length]

end Research.Bitmaps
