module

public import DoubleDigits.Double
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace DoubleDigits
open BinaryMultiplication

theorem selector_is_blank (I : Instance) (j : Fin I.cols) :
    (printPuzzle I).factor[width I.cols*j.val]? = some none := by
  have hw : 0 < width I.cols := by simp [width]
  have hj : j.val < blocks I.rows I.cols := by
    have := j.isLt; unfold blocks; omega
  have hk : width I.cols*j.val < height I.rows I.cols :=
    Nat.mul_lt_mul_of_pos_left hj hw
  rw [printPuzzle_correct]
  change (factorMask I.rows I.cols)[width I.cols*j.val]? = some none
  unfold factorMask headed tabulate
  rw [List.getElem?_ofFn]
  simp only [show width I.cols*j.val < height I.rows I.cols+1 by omega,dite_true,
    Nat.ne_of_lt hk,ite_false,selectorCell,Nat.mul_div_cancel_left _ hw,
    Nat.mul_mod_right, j.isLt, and_self, ite_true]


namespace Tables
variable {V G J : Type} (S : Tables V G J)

noncomputable instance finiteDomain [Fintype J] (b : S.Block) : Fintype (S.Domain b) := by
  classical
  cases b with
  | inl v => exact inferInstanceAs (Fintype Bool)
  | inr g => exact Fintype.ofFinite {t : J → Bool // S.ok g t}

def rawColumn : S.Column → (V × Bool) ⊕ (G × (J → Bool))
  | ⟨.inl v, b⟩ => .inl (v,b)
  | ⟨.inr g, t⟩ => .inr (g,t.val)

theorem rawColumn_inj : Function.Injective S.rawColumn := by
  rintro ⟨v|g,d⟩ ⟨w|h,e⟩ eqn
  · simp [rawColumn] at eqn
    obtain ⟨rfl,rfl⟩ := eqn
    rfl
  · contradiction
  · contradiction
  · simp [rawColumn] at eqn
    obtain ⟨rfl,he⟩ := eqn
    exact congrArg (Sigma.mk _) (Subtype.ext he)

variable [Fintype V] [Fintype G] [Fintype J]

theorem row_count : Fintype.card S.Row =
    Fintype.card V + Fintype.card G + Fintype.card G * Fintype.card J := by
  simp [Row,Block]

theorem column_bound : Fintype.card S.Column ≤
    2*Fintype.card V + Fintype.card G * 2^(Fintype.card J) := by
  classical
  have h := Fintype.card_le_of_injective _ S.rawColumn_inj
  simpa [Fintype.card_fun,Nat.mul_comm] using h

end Tables

namespace Guard
variable {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]
  (S : Tables (X ⊕ Y) G (Fin 3))

noncomputable def enumRows := Fintype.equivFin (guarded S).Row
noncomputable def enumCols := Fintype.equivFin (guarded S).Column

/-- A concrete binary puzzle for each finite source. The enumeration order may
    be chosen freely; the reduction works for every consistent numbering. -/
noncomputable def puzzle := printPuzzle (matrix S (enumRows S) (enumCols S))

theorem finite_double_restoration :
    (∃ x : X → Bool, ExactlyOne {a : {n : ℕ // CanonicalRestores (puzzle S) n} //
      (fun i => a.val.testBit (width (Fintype.card (guarded S).Column) *
        (marked S (enumCols S) i).val)) = x}) ↔ ∃ x, ∀ y, ¬ rejects S x y :=
  double_restoration_iff S (enumRows S) (enumCols S)

theorem printed_black_cells (i : X) :
    (puzzle S).factor[width (Fintype.card (guarded S).Column) *
      (marked S (enumCols S) i).val]? = some none :=
  selector_is_blank (matrix S (enumRows S) (enumCols S)) (marked S (enumCols S) i)

end Guard
end DoubleDigits
