module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DoubleDigits.Half

/-- An accepting random string has exactly one canonical oracle transcript. -/
def acceptingTranscripts {R T : Type} (correct : R → T) (accept : R → Prop) :
    {r // accept r} ≃ {p : R × T // accept p.1 ∧ p.2 = correct p.1} where
  toFun r := ⟨(r.val, correct r.val), r.property, rfl⟩
  invFun p := ⟨p.val.1, p.property.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨r,t⟩,h,e⟩
    change t = correct r at e
    subst t
    rfl

theorem transcript_count {R T : Type} (correct : R → T) (accept : R → Prop) :
    Nat.card {p : R × T // accept p.1 ∧ p.2 = correct p.1} =
    Nat.card {r // accept r} :=
  (Nat.card_congr (acceptingTranscripts correct accept)).symm

/-- One zero test checks every oracle answer on a proposed computation path. -/
theorem transcript_zero {I : Type} [Fintype I] (answer claimed : I → ℤ) :
    (∑ i : I, (answer i - claimed i)^2) = 0 ↔ ∀ i, answer i = claimed i := by
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset I)) => sq_nonneg (answer j - claimed j))).mp h i (Finset.mem_univ i)
    nlinarith
  · intro h
    simp [h]

/-- One tag supplies the offset needed after adding transcript bits. -/
theorem padded_half (capacity target accepted : ℕ) (h : target ≤ capacity) :
    2 * (capacity - target + accepted) = 2 * capacity ↔ accepted = target := by
  omega

end DoubleDigits.Half
