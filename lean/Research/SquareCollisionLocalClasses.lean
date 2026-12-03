import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Local center counts over odd finite fields

By Dom the Developer.
-/

namespace Research.SquareCollisionLocalClasses

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The nonzero element a+b parametrizes all (a,b) with b²=a²−N. -/
private def hyperbolaEquiv (N : F) (hN : N ≠ 0) (h₂ : (2:F) ≠ 0) :
    {z : F × F // z.2^2 = z.1^2-N} ≃ Fˣ where
  toFun z := Units.mk0 (z.val.1+z.val.2) (by
    intro h
    apply hN
    have e : (z.val.1+z.val.2)*(z.val.1-z.val.2) = N := by
      linear_combination -z.property
    rwa [h, zero_mul, eq_comm] at e)
  invFun u := ⟨(((u:F)+N/u)/2, ((u:F)-N/u)/2), by
    change (((u:F)-N/u)/2)^2 = (((u:F)+N/u)/2)^2-N
    field_simp
    ring⟩
  left_inv z := by
    rcases z with ⟨⟨a,b⟩,h⟩
    have e : (a+b)*(a-b)=N := by
      change b^2=a^2-N at h
      linear_combination -h
    have add_ne : a+b ≠ 0 := fun hz => hN (by rw [← e,hz,zero_mul])
    have div_eq : N/(a+b)=a-b := (div_eq_iff add_ne).mpr (by rw [mul_comm]; exact e.symm)
    apply Subtype.ext
    apply Prod.ext
    · change ((a+b)+N/(a+b))/2=a
      rw [div_eq]; apply (div_eq_iff h₂).mpr; ring
    · change ((a+b)-N/(a+b))/2=b
      rw [div_eq]; apply (div_eq_iff h₂).mpr; ring
  right_inv u := by
    apply Units.ext
    change ((u:F)+N/u)/2 + ((u:F)-N/u)/2=u
    field_simp
    ring

private theorem rowCount (h₂ : (2:F) ≠ 0) (t : F) :
    Fintype.card {b : F // b^2=t} + (if t=0 then 1 else 0) =
      2 * (if ∃ b : F, b^2=t then 1 else 0) := by
  classical
  rw [Fintype.card_subtype]
  by_cases ht : t = 0
  · subst t
    simp [Finset.filter_eq']
  by_cases hex : ∃ b : F, b^2=t
  · obtain ⟨r, hr⟩ := hex
    have hrn : r ≠ 0 := fun h => ht (by rw [←hr,h]; simp)
    have hdiff : r ≠ -r := by
      intro h
      exact (mul_ne_zero h₂ hrn) (by linear_combination h)
    have hpair : (Finset.univ.filter (fun b : F => b^2=t)) = {r,-r} := by
      ext b
      simp [← hr, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hpair, Finset.card_pair hdiff, ite_eq_right ht, ite_eq_left ⟨r,hr⟩]
  · have hempty : (Finset.univ.filter (fun b : F => b^2=t)) = ∅ := by
      ext b
      simp [show b^2 ≠ t from fun h => hex ⟨b,h⟩]
    simp [hempty, ht, hex]

/-- Twice the number of permissible centers equals the number of nonzero
field elements plus the number of square roots of N. -/
theorem twice_center_count (N : F) (hN : N ≠ 0) (h₂ : (2:F) ≠ 0) :
    2 * Fintype.card {a : F // ∃ b : F, b^2=a^2-N} =
      Fintype.card F - 1 + Fintype.card {a : F // a^2=N} := by
  classical
  have hsum : ∑ a : F, Fintype.card {b : F // b^2=a^2-N} = Fintype.card F - 1 := by
    rw [← Fintype.card_sigma, ← Fintype.card_congr
      (Equiv.subtypeProdEquivSigmaSubtype (fun (a b : F) => b^2=a^2-N)),
      Fintype.card_congr (hyperbolaEquiv N hN h₂), Fintype.card_units]
  rw [← hsum, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum,
      Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h := (rowCount h₂ (a^2-N)).symm
  by_cases he : a^2=N
  · simp only [he, sub_self, ite_true] at h ⊢
    exact h
  · have hn : a^2-N ≠ 0 := sub_ne_zero.mpr he
    simpa [he, hn] using h

/-- At an odd prime, the local scan has (ℓ+1)/2 centers for a
nonzero square and (ℓ−1)/2 centers for a nonsquare. -/
theorem prime_center_count {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 2 < ℓ)
    (N : ZMod ℓ) (hN : N ≠ 0) :
    Fintype.card {a : ZMod ℓ // ∃ b : ZMod ℓ, b^2=a^2-N} =
      if ∃ r : ZMod ℓ, r^2=N then (ℓ+1)/2 else (ℓ-1)/2 := by
  have two : (2 : ZMod ℓ) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hc := twice_center_count N hN two
  rw [ZMod.card] at hc
  have hr := rowCount two N
  by_cases hs : ∃ r : ZMod ℓ, r^2=N
  · simp only [hs, ite_true, ite_eq_right hN, Nat.add_zero, Nat.mul_one] at hr ⊢
    omega
  · simp only [ite_eq_right hs, ite_eq_right hN, Nat.add_zero, Nat.mul_zero] at hr ⊢
    omega

end Research.SquareCollisionLocalClasses
