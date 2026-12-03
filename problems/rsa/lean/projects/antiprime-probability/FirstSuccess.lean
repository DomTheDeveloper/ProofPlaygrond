import BudgetThreshold
import MinimumBudget
import PublicBounds

/-! The least budget for a three-quarter success rate on the actual group sample. -/
namespace Antiprime.MinimumBudget

theorem probability_first_crossing (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (u s e h a b L : ℕ) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s) = 2^e*h)
    (hH : (Nat.card H).gcd (u*2^s) = 2^e*h)
    (hg : Nat.card G/(2^e*h)=a) (hb : Nat.card H/(2^e*h)=b)
    (hc : a.Coprime b) (he : 1≤e) (hn : 2≤a*b) :
    let steps := PublicBounds.groupedSchedule L
    let P := 1 - PublicBounds.missRate G H u s steps
    (3/4 ≤ P ↔ firstBudget a b ≤ L) ∧ (L < firstBudget a b → P < 2/3) := by
  let steps := PublicBounds.groupedSchedule L
  have spec := PublicBounds.groupedSchedule_spec L
  have T := BudgetThreshold.actual_probability_threshold G H u s e h a b
    hu ho hG hH hg hb hc steps spec.1 he hn
  change (3/4 ≤ 1-PublicBounds.missRate G H u s steps ↔ a ∣ steps.prod ∨ b ∣ steps.prod) ∧
    (¬a ∣ steps.prod → ¬b ∣ steps.prod → 1-PublicBounds.missRate G H u s steps < 2/3) at T
  have prod : steps.prod = Budget.coveredLcm L := spec.2
  rw [prod] at T
  have ha : 0 < a := by
    by_contra! hz
    simp [show a = 0 by omega] at hn
  have hb' : 0 < b := by
    by_contra! hz
    simp [show b = 0 by omega] at hn
  refine ⟨T.1.trans (covered_iff ha hb'), ?_⟩
  intro early
  have noCover := mt (covered_iff (L := L) ha hb').1 (Nat.not_le_of_lt early)
  exact T.2 (fun x => noCover (Or.inl x)) (fun x => noCover (Or.inr x))

/-- Across all positive reduced orders, the unmodified probe has a strict gap.
Equal orders have success below two thirds at every budget. -/
theorem all_rates_gap (e a b K : ℕ) (he : 1 ≤ e) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) :
    BudgetThreshold.rate e a b K < 2/3 ∨ 3/4 ≤ BudgetThreshold.rate e a b K := by
  by_cases hprod : 2 ≤ a*b
  · by_cases cover : a ∣ K ∨ b ∣ K
    · exact Or.inr ((BudgetThreshold.three_quarters_iff he ha hb hprod hc).2 cover)
    · exact Or.inl (BudgetThreshold.strictly_below_two_thirds ha hb hc
        (fun h => cover (.inl h)) (fun h => cover (.inr h)))
  · have h1 : a*b = 1 := by have := Nat.mul_pos ha hb; omega
    have aa : a = 1 := by have := Nat.le_mul_of_pos_right a hb; omega
    have bb : b = 1 := by simpa [aa] using h1
    subst a b
    left
    simp only [BudgetThreshold.rate, Nat.gcd_one_left, Nat.sub_self, Nat.cast_zero,
      zero_mul, zero_add, Nat.cast_one, mul_one, div_one]
    have hw : (0:ℚ) < 3 * 4^e := by positivity
    have hthird : (1:ℚ)/3 < (4^e+2)/(3*4^e) := by
      apply (lt_div_iff₀ hw).2
      linarith
    linarith

end Antiprime.MinimumBudget
