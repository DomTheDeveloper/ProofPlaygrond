import Mathlib.Tactic

/-! A finite first-moment bound for two events, with a pointwise exclusion criterion. -/

namespace Antiprime.MomentBound

open scoped BigOperators

/-- Two nonnegative weights control the proportion outside a pair of events. -/
theorem rough_card_lower {α : Type*} (T : Finset α) (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] (u v : α → ℝ) {M m : ℝ} (hM : 0 < M)
    (hu : ∀ x ∈ T, 0 ≤ u x) (hv : ∀ x ∈ T, 0 ≤ v x)
    (ha : ∀ x ∈ T, A x → M ≤ u x) (hb : ∀ x ∈ T, B x → M ≤ v x)
    (sumu : ∑ x ∈ T, u x ≤ (T.card : ℝ) * m)
    (sumv : ∑ x ∈ T, v x ≤ (T.card : ℝ) * m) :
    (T.card : ℝ) * (1 - 2 * m / M) ≤
      ((T.filter (fun x => ¬ A x ∧ ¬ B x)).card : ℝ) := by
  have point : ∀ x ∈ T, M ≤ (if ¬ A x ∧ ¬ B x then M else 0) + u x + v x := by
    intro x hx
    by_cases ax : A x
    · simpa [ax] using (show M ≤ u x + v x by linarith [ha x hx ax, hv x hx])
    · by_cases bx : B x
      · simpa [ax, bx] using (show M ≤ u x + v x by linarith [hb x hx bx, hu x hx])
      · simpa [ax, bx] using (show M ≤ M + u x + v x by linarith [hu x hx, hv x hx])
  have all := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at all
  have rearrange : (T.card : ℝ) * (1 - 2 * m / M) =
      ((T.card : ℝ) * M - 2 * (T.card : ℝ) * m) / M := by
    field_simp
  rw [rearrange, div_le_iff₀ hM]
  linarith

/-- A finite sample larger than each row of forbidden partners contains an allowed pair. -/
theorem exists_pair_outside_exclusions {α : Type*} (G : Finset α) (F : α → Finset α)
    (hG : G.Nonempty) (hF : ∀ x ∈ G, (F x).card < G.card) :
    ∃ x ∈ G, ∃ y ∈ G, y ∉ F x := by
  classical
  obtain ⟨x, hx⟩ := hG
  refine ⟨x, hx, ?_⟩
  by_contra! h
  have hi : G ⊆ F x := h
  exact (Nat.not_le_of_lt (hF x hx)) (Finset.card_le_card hi)

end Antiprime.MomentBound
