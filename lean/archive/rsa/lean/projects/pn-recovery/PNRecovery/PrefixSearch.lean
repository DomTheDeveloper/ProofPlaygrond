module

public import PNRecovery.Residues
public import PNRecovery.FloorSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Certified binary extraction from prefix counts. By Dom the Developer. -/
namespace PNRecovery.PrefixSearch

def firstPositive (f : ℕ → ℕ) (mono : Monotone f) (lo hi : ℕ)
    (hlohi : lo ≤ hi) (left : ∀ j < lo, f j = 0) (right : 0 < f hi) :
    {r : ℕ // lo ≤ r ∧ r ≤ hi ∧ 0 < f r ∧ ∀ j < r, f j = 0} := by
  by_cases split : lo < hi
  · let mid := (lo + hi) / 2
    have hmidlo : lo ≤ mid := by dsimp [mid]; omega
    have hmidhi : mid < hi := by dsimp [mid]; omega
    by_cases positive : 0 < f mid
    · obtain ⟨r, hrlo, hrmid, hrpos, hrfirst⟩ :=
        firstPositive f mono lo mid hmidlo left positive
      exact ⟨r, hrlo, hrmid.trans hmidhi.le, hrpos, hrfirst⟩
    · have midzero : f mid = 0 := by omega
      have newleft : ∀ j < mid + 1, f j = 0 := by
        intro j hj
        have bound := mono (show j ≤ mid by omega)
        omega
      obtain ⟨r, hrlo, hrhi, hrpos, hrfirst⟩ :=
        firstPositive f mono (mid + 1) hi (by omega) newleft right
      exact ⟨r, by omega, hrhi, hrpos, hrfirst⟩
  · exact ⟨hi, hlohi, le_refl _, right, by simpa [show lo = hi by omega] using left⟩
termination_by hi - lo
decreasing_by all_goals omega

theorem firstPositive_correct (f : ℕ → ℕ) (mono : Monotone f) (lo hi : ℕ)
    (hlohi : lo ≤ hi) (left : ∀ j < lo, f j = 0) (right : 0 < f hi) :
    let r := (firstPositive f mono lo hi hlohi left right).val
    lo ≤ r ∧ r ≤ hi ∧ 0 < f r ∧ ∀ j < r, f j = 0 :=
  (firstPositive f mono lo hi hlohi left right).property

theorem periodic_prefix_monotone (M : ℕ) (R : Finset ℕ) :
    Monotone (PNRecovery.Residues.prefixCount M R) := by
  intro L U hLU
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨hn.1.trans_le hLU, hn.2⟩

theorem column_prefix_monotone (count : ℕ → ℕ) :
    Monotone (fun n => ∑ j ∈ Finset.range n, count j) := by
  intro L U hLU
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono hLU
  · intros; omega

/-- Any positive rank, including the first two candidate columns. -/
def kthPrefix (f : ℕ → ℕ) (mono : Monotone f) (k hi : ℕ)
    (hk : 0 < k) (hcount : k ≤ f hi) :
    {r : ℕ // r ≤ hi ∧ k ≤ f r ∧ ∀ j < r, f j < k} := by
  let g : ℕ → ℕ := fun j => f j - (k - 1)
  have gm : Monotone g := by
    intro x y hxy
    exact Nat.sub_le_sub_right (mono hxy) (k - 1)
  have gr : 0 < g hi := by dsimp [g]; omega
  obtain ⟨r, _, hrhi, hrpos, hrmin⟩ :=
    firstPositive g gm 0 hi (Nat.zero_le _) (by intro j hj; omega) gr
  refine ⟨r, hrhi, ?_, ?_⟩
  · dsimp [g] at hrpos; omega
  · intro j hj
    have h := hrmin j hj
    dsimp [g] at h
    omega

theorem kthPrefix_correct (f : ℕ → ℕ) (mono : Monotone f) (k hi : ℕ)
    (hk : 0 < k) (hcount : k ≤ f hi) :
    let r := (kthPrefix f mono k hi hk hcount).val
    r ≤ hi ∧ k ≤ f r ∧ ∀ j < r, f j < k :=
  (kthPrefix f mono k hi hk hcount).property

end PNRecovery.PrefixSearch
