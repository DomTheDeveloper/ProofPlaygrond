import Solution

/-! The terminal clique can be summed over unordered edges. The support argument adapts
Rudich and Rousseau's `sum_symm_pairs` in FactoringAux/Clique.lean (Apache-2.0).
The maximum update size for a sequence of cuts with 48 vertices is certified below. -/

namespace Factoring.Convergence

open Factoring.Aux Finset

/-- The full weighted terminal sum written in terms of independent edge labels. -/
theorem terminalEdgeSum {R : Type*} [CommRing R] {K L : ℕ} (T : Clique R K L) :
    T.value = ∑ u : {q // q ∈ pairs K} → Bits L,
      ∏ v, T v (symArr (zeroBits L) u v) := by
  classical
  unfold Clique.value
  symm
  refine Fintype.sum_of_injective (symArr (zeroBits L)) (symArr_injective _) _ _ ?_ ?_
  · intro arr har
    by_contra hne
    apply har
    have hd : ∀ v, arr v v = zeroBits L := by
      intro v
      by_contra h
      exact hne (by rw [Finset.prod_eq_zero (mem_univ v) (ite_eq_right h), zero_mul])
    have hs : ∀ q ∈ pairs K, arr q.1 q.2 = arr q.2 q.1 := by
      intro q hq
      by_contra h
      exact hne (by rw [Finset.prod_eq_zero hq (ite_eq_right h), mul_zero])
    refine ⟨fun q => arr q.1.1 q.1.2, ?_⟩
    funext v w
    unfold symArr
    split_ifs with h1 h2
    · rfl
    · exact hs (w,v) (mem_pairs.mpr h2)
    · have eq := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst w
      exact (hd v).symm
  · intro u
    have hd : ∀ v, symArr (zeroBits L) u v v = zeroBits L := fun v => by simp [symArr]
    have hs : ∀ q ∈ pairs K, symArr (zeroBits L) u q.1 q.2 = symArr (zeroBits L) u q.2 q.1 := by
      intro q hq
      have h := mem_pairs.mp hq
      simp [symArr, h, not_lt.mpr h.le]
    have hm : (∏ q ∈ pairs K, (if symArr (zeroBits L) u q.1 q.2 =
        symArr (zeroBits L) u q.2 q.1 then (1:R) else 0)) = 1 :=
      Finset.prod_eq_one (fun q hq => ite_eq_left (hs q hq))
    simp [hd, hm]

/-- When i vertices have been processed and one new vertex is inserted, the three
sets have sizes i, 1, K-1-i. Each edge between two different sets needs one label. -/
def updateLabels (K i : ℕ) : ℕ := i * (K-1-i) + (K-1)

theorem peakUpdate48 : (∀ i < 48, updateLabels 48 i ≤ 599) ∧ updateLabels 48 23 = 599 := by
  constructor
  · intro i hi
    interval_cases i <;> decide
  · decide

#print axioms Factoring.Convergence.terminalEdgeSum
#print axioms Factoring.Convergence.peakUpdate48

end Factoring.Convergence
