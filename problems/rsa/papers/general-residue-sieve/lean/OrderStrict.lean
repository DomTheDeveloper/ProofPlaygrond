import Init

/-! Exact criterion for two different nonzero supports in an exponent window. -/
namespace OrderStrict

theorem strict_iff {a b W : Nat} (ha : 0 < a) (hb : 0 < b) :
    (∃ e f, 0 < e ∧ e ≤ W ∧ 0 < f ∧ f ≤ W ∧
      a ∣ e ∧ ¬ b ∣ e ∧ b ∣ f ∧ ¬ a ∣ f) ↔
    ¬ a ∣ b ∧ ¬ b ∣ a ∧ max a b ≤ W := by
  constructor
  · rintro ⟨e,f,he,hew,hf,hfw,hae,hbe,hbf,haf⟩
    refine ⟨fun hab => haf (Nat.dvd_trans hab hbf), fun hba => hbe (Nat.dvd_trans hba hae), ?_⟩
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_dvd he hae) hew,
                           Nat.le_trans (Nat.le_of_dvd hf hbf) hfw⟩
  · rintro ⟨hab,hba,hW⟩
    rcases Nat.max_le.mp hW with ⟨haw,hbw⟩
    exact ⟨a,b,ha,haw,hb,hbw,Nat.dvd_refl _,hba,Nat.dvd_refl _,hab⟩

end OrderStrict
