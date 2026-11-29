module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace CarryRecurrence
open Polynomial

/-- One of more than |S| distinct target heights is absent from the constant rules. -/
theorem uncovered_height {S H : Type*} [Fintype S] [Fintype H]
    (f : S → Polynomial ℚ) (h : H → ℚ) (inj : Function.Injective h)
    (size : Fintype.card S < Fintype.card H) :
    ∃ j, ∀ s, f s ≠ C (h j) := by
  classical
  by_contra! all
  choose z hz using all
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt z size
  apply ne
  apply inj
  apply Polynomial.C_injective
  exact (hz i).symm.trans ((congrArg f eq).trans (hz j))

/-- On a target absent from all constants, a finite collection of polynomials can
fit at most its total degree many distinct positions, with any choice of the state. -/
theorem palette_hits {S : Type*} [Fintype S] (f : S → Polynomial ℚ)
    (h : ℚ) (missing : ∀ s, f s ≠ C h) (positions : Finset ℚ)
    (fit : ∀ x ∈ positions, ∃ s, (f s).eval x = h) :
    positions.card ≤ ∑ s, (f s).natDegree := by
  classical
  let rootsAt := fun s : S => ((f s - C h).roots).toFinset
  have incl : positions ⊆ Finset.univ.biUnion rootsAt := by
    intro x hx
    obtain ⟨s,hs⟩ := fit x hx
    refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,?_⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (sub_ne_zero.mpr (missing s))).mpr
    simp [Polynomial.IsRoot,hs]
  calc
    positions.card ≤ (Finset.univ.biUnion rootsAt).card := Finset.card_le_card incl
    _ ≤ ∑ s, (rootsAt s).card := Finset.card_biUnion_le
    _ ≤ ∑ s, (f s).natDegree := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ ≤ (f s - C h).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f s - C h).natDegree := Polynomial.card_roots' _
        _ ≤ (f s).natDegree := by simp

end CarryRecurrence
