import Mathlib

namespace PascalPrediction.Interpolation
open Polynomial
open scoped BigOperators

/-- Vanishing with sufficient total multiplicity forces a polynomial to vanish
identically. Extra zero exponents are permitted, including at points outside its roots. -/
theorem multiplicity_cutoff {F : Type*} [Field F] (Z : Finset F) (P : F[X])
    (w : F → ℕ) {D : ℕ} (hw : ∀ x ∈ Z, (X-C x)^(w x) ∣ P)
    (hD : D ≤ ∑ x ∈ Z, w x) (hdeg : P.natDegree < D) : P=0 := by
  classical
  by_contra hP
  have upper : ∑ x ∈ Z, w x ≤ P.natDegree := by
    calc
      _ ≤ ∑ x ∈ Z, P.roots.count x := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff hP).mpr (hw x hx)
      _ ≤ ∑ x ∈ Z ∪ P.roots.toFinset, P.roots.count x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
      _ = P.roots.card := Multiset.sum_count_eq_card (by
        intro a ha
        exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
      _ ≤ _ := Polynomial.card_roots' P
  omega

theorem many_rows {F : Type*} [Field F] (Z : Finset F) (P : F[X]) {W : ℕ}
    (h : ∀ x ∈ Z, P.eval x=0) (hdeg : P.natDegree ≤ W) (hrows : W < Z.card) :
    P=0 := by
  classical
  by_contra hP
  have hbound : Z.card ≤ P.natDegree := Polynomial.card_le_degree_of_subset_roots
    (fun x hx ↦ (Polynomial.mem_roots hP).mpr (h x hx))
  omega

/-- For any nonempty set of distinct exponents below 2^k, its field polynomial
vanishes on fewer than 2^k field points. This is the root-counting step in the
small-bias argument. It holds over every field. -/
theorem seed_root_count {F : Type*} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (T : Finset ℕ)
    (nonempty : T.Nonempty) (hT : ∀ j ∈ T, j < 2^k) :
    ((Finset.univ : Finset F).filter (fun a ↦ ∑ j ∈ T, a^j = 0)).card < 2^k := by
  classical
  let P : F[X] := ∑ j ∈ T, X^j
  obtain ⟨j,hj⟩ := nonempty
  have coeff (i : ℕ) : P.coeff i = if i ∈ T then 1 else 0 := by
    simp [P, finsetSum_coeff, Polynomial.coeff_X_pow]
  have nz : P ≠ 0 := by
    intro he
    have hc := coeff j
    simp [he,hj] at hc
  have hdeg : P.natDegree ≤ 2^k-1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (by
    intro i hi
    have hi' : i ∉ T := by intro h; have := hT i h; omega
    rw [coeff, if_neg hi'])
  have bound : ((Finset.univ : Finset F).filter (fun a ↦ ∑ j ∈ T, a^j=0)).card ≤
      P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    apply (Polynomial.mem_roots nz).mpr
    have hh := (Finset.mem_filter.mp ha).2
    simpa [IsRoot, P, Polynomial.eval_finsetSum] using hh
  have pos : 0 < 2^k := by positivity
  omega

#print axioms multiplicity_cutoff
#print axioms many_rows
#print axioms seed_root_count
end PascalPrediction.Interpolation
