import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Sharp rational degree for an ATLAS threshold on a finite support

By Dom the Developer. Both labels occur. The denominator must be nonzero
at each prescribed node. The construction can have poles between nodes.
Source: section 7 of the recovered ATLAS moment notes.
-/
namespace Research.AtlasRationalThreshold

open Polynomial

/-- Cross-multiplied labels together with the required domain conditions. -/
structure Represents (zeros ones : Finset ℝ) (P Q : Polynomial ℝ) : Prop where
  atZero : ∀ x ∈ zeros, P.eval x = 0 ∧ Q.eval x ≠ 0
  atOne : ∀ x ∈ ones, P.eval x = Q.eval x ∧ Q.eval x ≠ 0

theorem degree_lower {zeros ones : Finset ℝ} {P Q : Polynomial ℝ}
    (hz : zeros.Nonempty) (ho : ones.Nonempty) (h : Represents zeros ones P Q) :
    max zeros.card ones.card ≤ max P.natDegree Q.natDegree := by
  obtain ⟨z, hzmem⟩ := hz
  obtain ⟨o, homem⟩ := ho
  have hP : P ≠ 0 := by
    intro eq
    have lab := h.atOne o homem
    apply lab.2
    simpa [eq] using lab.1.symm
  apply max_le
  · refine le_trans (b := P.natDegree) ?_ (le_max_left _ _)
    by_contra small
    exact hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P zeros
      (fun x hx => (h.atZero x hx).1) (by omega))
  · by_contra small
    have eq : P = Q := eq_of_natDegree_lt_card_of_eval_eq' P Q ones
      (fun x hx => (h.atOne x hx).1) (by omega)
    have lab := h.atZero z hzmem
    exact lab.2 (eq ▸ lab.1)

noncomputable def nodeProduct (s : Finset ℝ) : Polynomial ℝ :=
  ∏ a ∈ s, (X - C a)

private theorem nodeProduct_degree (s : Finset ℝ) :
    (nodeProduct s).natDegree = s.card :=
  natDegree_finsetProd_X_sub_C_eq_card s (fun a => a)

private theorem nodeProduct_eval_zero (s : Finset ℝ) (x : ℝ) :
    (nodeProduct s).eval x = 0 ↔ x ∈ s := by
  classical
  have hp : nodeProduct s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => X_sub_C_ne_zero a)
  simpa only [nodeProduct, roots_prod_X_sub_C] using
    (mem_roots (a := x) hp).symm

theorem degree_attained {zeros ones : Finset ℝ} (sep : Disjoint zeros ones) :
    ∃ P Q : Polynomial ℝ, Represents zeros ones P Q ∧
      max P.natDegree Q.natDegree ≤ max zeros.card ones.card := by
  let A := nodeProduct zeros
  let B := nodeProduct ones
  refine ⟨A, A + B, ?_, ?_⟩
  · constructor
    · intro x hx
      have ha : A.eval x = 0 := (nodeProduct_eval_zero zeros x).2 hx
      have hb : B.eval x ≠ 0 := fun eq =>
        Finset.disjoint_left.mp sep hx ((nodeProduct_eval_zero ones x).1 eq)
      exact ⟨ha, by simpa [eval_add, ha] using hb⟩
    · intro x hx
      have hb : B.eval x = 0 := (nodeProduct_eval_zero ones x).2 hx
      have ha : A.eval x ≠ 0 := fun eq =>
        Finset.disjoint_left.mp sep ((nodeProduct_eval_zero zeros x).1 eq) hx
      exact ⟨by simp [eval_add, hb], by simpa [eval_add, hb] using ha⟩
  · have da : A.natDegree = zeros.card := nodeProduct_degree zeros
    have db : B.natDegree = ones.card := nodeProduct_degree ones
    apply max_le
    · rw [da]
      exact le_max_left _ _
    · simpa only [da, db] using natDegree_add_le A B

theorem least_rational_degree {zeros ones : Finset ℝ}
    (hz : zeros.Nonempty) (ho : ones.Nonempty) (sep : Disjoint zeros ones) :
    IsLeast {d : ℕ | ∃ P Q : Polynomial ℝ, Represents zeros ones P Q ∧
      max P.natDegree Q.natDegree = d} (max zeros.card ones.card) := by
  obtain ⟨P, Q, rep, bound⟩ := degree_attained sep
  refine ⟨⟨P, Q, rep, le_antisymm bound (degree_lower hz ho rep)⟩, ?_⟩
  rintro d ⟨P, Q, rep, rfl⟩
  exact degree_lower hz ho rep

end Research.AtlasRationalThreshold

#print axioms Research.AtlasRationalThreshold.least_rational_degree
