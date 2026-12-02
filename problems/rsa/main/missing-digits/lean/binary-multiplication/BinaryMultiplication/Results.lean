module

public import BinaryMultiplication.Canonical
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace BinaryMultiplication

theorem solution_counts_equal (I : Instance) :
    Nat.card (CoverWitness I) = Nat.card {a : ℕ // CanonicalRestores (printPuzzle I) a} :=
  Nat.card_congr (canonicalEquiv I)

theorem finite_solutions (I : Instance) : Finite {a : ℕ // CanonicalRestores (printPuzzle I) a} := by
  let T := {x : Selection I.cols // IsCover I x}
  have h : Finite T := Finite.of_injective Subtype.val Subtype.val_injective
  exact Finite.of_equiv T (canonicalEquiv I)

/-- Preservation of the decision problem, polynomial reduction work, and an explicit
    polynomial bound on the printed tableau, in the same statement. -/
theorem binary_restoration_reduction (I : Instance) :
    ((∃ x, IsCover I x) ↔ ∃ a, CanonicalRestores (printPuzzle I) a) ∧
    printWork I ≤ printPolynomial.atSize (inputSize I) ∧
    (printPuzzle I).cells ≤ ((inputSize I+3)^2+4)^2 :=
  ⟨canonical_exactCover_iff I,printWork_polynomial I,by rw [printPuzzle_correct]; exact tableau_size I⟩

/-- Specifying one cover preserves the existence of a different solution. -/
theorem another_witness_iff (I : Instance) (x : CoverWitness I) :
    (∃ y : CoverWitness I, y ≠ x) ↔
      ∃ b : {a : ℕ // CanonicalRestores (printPuzzle I) a}, b ≠ canonicalEquiv I x := by
  let e := canonicalEquiv I
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e y, fun he => hy (e.injective he)⟩
  · rintro ⟨b, hb⟩
    refine ⟨e.symm b, ?_⟩
    intro he
    apply hb
    calc
      b = e (e.symm b) := (e.apply_symm_apply b).symm
      _ = e x := congrArg e he

/-- With positive dimensions, the dense incidence bits alone control the input size. -/
theorem dense_input_bound (I : Instance) (hm : 0 < I.rows) (hr : 0 < I.cols) :
    inputSize I ≤ 3*I.cells.length+1 := by
  have h₁ := Nat.le_mul_of_pos_right I.rows hr
  have h₂ := Nat.le_mul_of_pos_left I.cols hm
  have h := I.complete
  unfold inputSize
  omega

theorem dense_print_work (I : Instance) (hm : 0 < I.rows) (hr : 0 < I.cols) :
    printWork I ≤ printPolynomial.atSize (3*I.cells.length+1) :=
  (printWork_polynomial I).trans (printPolynomial.mono (dense_input_bound I hm hr))

/-- A verifier for arbitrary fully printed multipliers and arbitrary masks. -/
theorem binary_restoration_verification (P : Puzzle) :
    ((∃ a, CanonicalRestores P a) ↔
      ∃ w : Verifier.Word, w.length = P.factor.length ∧ (verify P w).1 = true) ∧
    (∀ w : Verifier.Word, (verify P w).2 ≤ 80*(serialSize P+w.length+2)^2) :=
  ⟨verifier_characterization P,verify_cost P⟩

/-- Pulling any correct decision procedure back along the verified printer decides Exact Cover. -/
theorem transfer_decider (solve : Puzzle → Bool)
    (correct : ∀ P, solve P = true ↔ ∃ a, CanonicalRestores P a) (I : Instance) :
    solve (printPuzzle I) = true ↔ ∃ x, IsCover I x :=
  (correct _).trans (canonical_exactCover_iff I).symm

end BinaryMultiplication
