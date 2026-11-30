module

public import LatticeSupport.Blocks

/-! Exact descent on an orthogonal coefficient array. The hypotheses express
the projection, the single-block sections, and a doubled-energy lift into J.
The conclusion includes actual attainment in the large lattice. -/
@[expose] public section

namespace LatticeSupport

open Finset
theorem least_in_contraction {ι A : Type*} [Fintype ι] [DecidableEq ι] [Zero A]
    [DecidableEq A] (M : Set (ι → A)) (P J : Set A) (q : A → ℚ)
    (q0 : q 0 = 0) (nonneg : ∀ a, 0 ≤ q a)
    (project : ∀ v ∈ M, ∀ j, v j ∈ P)
    (single : ∀ v ∈ M, ∀ j, (∀ k, k ≠ j → v k = 0) → v j ∈ J)
    (place : ∀ a ∈ J, a ≠ 0 → ∃ v ∈ M, v ≠ 0 ∧ ∑ j, q (v j) = q a)
    (p w : A) (hp : p ∈ P) (hp0 : p ≠ 0)
    (pmin : ∀ a ∈ P, a ≠ 0 → q p ≤ q a)
    (hw : w ∈ J) (hw0 : w ≠ 0) (wmin : ∀ a ∈ J, a ≠ 0 → q w ≤ q a)
    (lift : ∀ u ∈ P, u ≠ 0 → ∃ a ∈ J, a ≠ 0 ∧ q a ≤ 2*q u) :
    IsLeast {n : ℚ | ∃ v ∈ M, v ≠ 0 ∧ n = ∑ j, q (v j)} (q w) := by
  obtain ⟨a,ha,ha0,haq⟩ := lift p hp hp0
  have twice := (wmin a ha ha0).trans haq
  constructor
  · obtain ⟨v,hv,h0,hq⟩ := place w hw hw0
    exact ⟨v,hv,h0,hq.symm⟩
  · rintro n ⟨v,hv,h0,rfl⟩
    have existsj : ∃ j, v j ≠ 0 := by
      by_contra! h
      exact h0 (funext h)
    obtain ⟨j,hj⟩ := existsj
    by_cases hs : ∀ k, k ≠ j → v k = 0
    · have eqsum : (∑ k, q (v k)) = q (v j) := by
        apply Finset.sum_eq_single j
        · intro k _ hk
          rw [hs k hk,q0]
        · simp
      rw [eqsum]
      exact wmin _ (single v hv j hs) hj
    · push Not at hs
      obtain ⟨k,hkj,hk⟩ := hs
      have sub : ({j,k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have energy := Finset.sum_le_sum_of_subset_of_nonneg sub
        (f := fun i => q (v i)) (fun i _ _ => nonneg (v i))
      rw [Finset.sum_pair hkj.symm] at energy
      linarith [pmin _ (project v hv j) hj, pmin _ (project v hv k) hk]

end LatticeSupport
