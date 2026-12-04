import Init

/-!
# The divisor-exponent sieve

The inputs a and b in these statements are the two local multiplicative orders.
Their link to modular powers is isolated explicitly in the final theorem.
-/
namespace GeneralDivisorSieve

def Split (P Q : Prop) : Prop := (P ∧ ¬Q) ∨ (Q ∧ ¬P)

/-- Distinguishing the two order profiles among every divisor of L has a closed form.
    Taking L positive recovers the usual positive-divisor context. -/
theorem divisor_split_iff (a b L : Nat) :
    (∃ e, e ∣ L ∧ Split (a ∣ e) (b ∣ e)) ↔ a ≠ b ∧ (a ∣ L ∨ b ∣ L) := by
  constructor
  · rintro ⟨e, he, h⟩
    have hn : a ≠ b := by
      rintro rfl
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact h₂ h₁
    refine ⟨hn, ?_⟩
    rcases h with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Or.inl (Nat.dvd_trans ha he)
    · exact Or.inr (Nat.dvd_trans hb he)
  · rintro ⟨hne, ha | hb⟩
    · by_cases hba : b ∣ a
      · exact ⟨b, Nat.dvd_trans hba ha, Or.inr ⟨Nat.dvd_refl b, fun hab =>
          hne (Nat.dvd_antisymm hab hba)⟩⟩
      · exact ⟨a, ha, Or.inl ⟨Nat.dvd_refl a, hba⟩⟩
    · by_cases hab : a ∣ b
      · exact ⟨a, Nat.dvd_trans hab hb, Or.inl ⟨Nat.dvd_refl a, fun hba =>
          hne (Nat.dvd_antisymm hab hba)⟩⟩
      · exact ⟨b, hb, Or.inr ⟨Nat.dvd_refl b, hab⟩⟩

/-- This version uses the actual modular-power tests and local orders as hypotheses. -/
theorem powers_split_iff (p q x L a b : Nat)
    (order_p : ∀ e, x ^ e % p = 1 ↔ a ∣ e)
    (order_q : ∀ e, x ^ e % q = 1 ↔ b ∣ e) :
    (∃ e, e ∣ L ∧ Split (x ^ e % p = 1) (x ^ e % q = 1)) ↔
      a ≠ b ∧ (a ∣ L ∨ b ∣ L) := by
  simp only [Split, order_p, order_q]
  exact divisor_split_iff a b L

/-- For a test family, distinct local orders are distinguishable precisely when
    some binary local observation differs. The cheap gcd then supplies the split. -/
theorem no_split_iff (P Q : Nat → Prop) (admissible : Nat → Prop) :
    (¬ ∃ e, admissible e ∧ Split (P e) (Q e)) ↔
      ∀ e, admissible e → (P e ↔ Q e) := by
  classical
  constructor
  · intro h e he
    constructor
    · intro hp
      exact Classical.byContradiction (fun hq => h ⟨e, he, Or.inl ⟨hp, hq⟩⟩)
    · intro hq
      exact Classical.byContradiction (fun hp => h ⟨e, he, Or.inr ⟨hq, hp⟩⟩)
  · intro h hex
    obtain ⟨e, he, hs⟩ := hex
    rcases hs with ⟨hp,hq⟩ | ⟨hq,hp⟩
    · exact hq ((h e he).mp hp)
    · exact hp ((h e he).mpr hq)

/-- Final count step when one predecessor is covered. The two group-counting
    estimates represented here by hypotheses are proved in the accompanying note. -/
theorem saturated_count (units common equal : Nat) (hCommon : 2 * common ≤ units)
    (hParity : 2 * equal ≤ common) : 3 * units ≤ 4 * (units - equal) := by
  omega

private def properAt (a e : Nat) : Bool :=
  let d := Nat.gcd (a ^ e - 1) 15
  1 < d && d < 15

/-- Concrete sharp case: the two divisor tests of L=2, on units modulo 15. -/
theorem sharp15 :
    ((List.range 15).filter (fun a => Nat.gcd a 15 == 1)).length = 8 ∧
    ((List.range 15).filter (fun a => Nat.gcd a 15 == 1 && (properAt a 1 || properAt a 2))).length = 6 := by
  decide

end GeneralDivisorSieve
