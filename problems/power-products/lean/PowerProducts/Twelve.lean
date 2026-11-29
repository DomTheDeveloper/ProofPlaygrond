module

public import PowerProducts.General
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace OeisA343881

private theorem twelve_factorization :
    (12 : ℕ).factorization = Finsupp.single 2 2 + Finsupp.single 3 1 := by
  change ((2 : ℕ) ^ 2 * 3).factorization = _
  rw [Nat.factorization_mul (by decide) (by decide), Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization]

private theorem twelve_three : (12 : ℕ).factorization 3 = 1 := by
  norm_num [twelve_factorization, Finsupp.single_apply]

private theorem twelve_valuations (q : ℕ) : (12 : ℕ).factorization q ≤ 2 := by
  rw [twelve_factorization, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

private theorem twelve_upper {p : ℕ} (hp : 2 < p) : IsCandidate p 12 144 := by
  exact next_power_candidate (g := 12) (d := 1) (by decide) (by decide) (by omega)

private theorem twelve_minimum_large {p : ℕ} (hp : p.Prime) (hp₉ : 9 ≤ p) :
    IsTValue p 12 144 := by
  refine ⟨twelve_upper (by omega), ?_⟩
  intro m hm
  change IsCandidate p 12 m at hm
  have hkm := hm.1
  by_contra! hsmall
  have hsmall' : m < 144 := hsmall
  have hm₀ : 0 < m := by omega
  have h₃ : m.factorization 3 ≤ 4 := by
    change m.factorization 3 ≤ Nat.log 3 144
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.le_of_dvd hm₀ ((Nat.prime_three.pow_dvd_iff_le_factorization hm₀.ne').2 le_rfl)).trans hsmall'.le
  have hmPow : m = 12 ^ m.factorization 3 := by
    apply Nat.eq_of_factorization_eq hm₀.ne' (by positivity)
    intro q
    have hq : m.factorization q ≤ 7 := valuation_le_log hm₀ hsmall'.le q
    have hmul := Nat.mul_le_mul (twelve_valuations q) h₃
    have h₁ : (12 : ℕ).factorization q * m.factorization 3 < p := by omega
    have h₂ : m.factorization q < p := by omega
    have hc := candidate_minors hp (by decide) hm q 3
    rw [twelve_three, mul_one, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at hc
    simpa [Nat.factorization_pow, Nat.mul_comm] using hc.symm
  have hbetween : 12 ^ 1 < 12 ^ m.factorization 3 ∧ 12 ^ m.factorization 3 < 12 ^ 2 :=
    ⟨hmPow ▸ hkm, hmPow ▸ hsmall'⟩
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 12)).1 hbetween.1
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < 12)).1 hbetween.2
  omega

/-- Count a prime valuation up to a given cap by testing powers for divisibility.
The four exceptional-prime certificates need only five fixed coordinates. -/
private def cappedVal (q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if q ^ (i + 1) ∣ n then i + 1 else cappedVal q n i

private theorem cappedVal_eq {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (i : ℕ) :
    cappedVal q n i = min i (n.factorization q) := by
  induction i with
  | zero => simp [cappedVal]
  | succ i ih =>
    rw [cappedVal]
    split_ifs with h
    · exact (min_eq_left ((hq.pow_dvd_iff_le_factorization hn.ne').1 h)).symm
    · have hlt := mt (hq.pow_dvd_iff_le_factorization hn.ne').2 h
      rw [ih]
      omega

private def boundedVal (q n : ℕ) : ℕ := cappedVal q n 7

private theorem boundedVal_eq {q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hb : n ≤ 144) :
    boundedVal q n = n.factorization q := by
  have H : n.factorization q ≤ 7 := valuation_le_log hn hb q
  exact (cappedVal_eq hq hn 7).trans (min_eq_right H)

private def passesTwelve (p m : ℕ) : Bool :=
  let b := boundedVal 3 m
  b % p != 0 && [2, 5, 7, 11].all fun q =>
    (boundedVal q 12 * b) % p == boundedVal q m % p

private theorem passes_of_candidate {p m : ℕ} (hp : p.Prime) (hm : IsCandidate p 12 m)
    (hbound : m ≤ 144) : passesTwelve p m = true := by
  have hkm := hm.1
  have hm₀ : 0 < m := by omega
  have h₃ : m.factorization 3 % p ≠ 0 := by
    obtain ⟨_, c, x, y, _, hx, hxp, _, _, heq⟩ := hm
    intro hzero
    have hz : (m.factorization 3 : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).2 (Nat.dvd_of_mod_eq_zero hzero)
    have h := valuation_equation (by decide : 0 < 12) hm₀ heq 3
    rw [twelve_three, Nat.cast_one, mul_one, hz, mul_zero, add_zero] at h
    exact Nat.not_dvd_of_pos_of_lt hx hxp ((CharP.cast_eq_zero_iff (ZMod p) p x).1 h)
  simp only [passesTwelve, boundedVal_eq Nat.prime_three hm₀ hbound,
    Bool.and_eq_true, bne_iff_ne, List.all_eq_true, beq_iff_eq]
  refine ⟨h₃, fun q hq => ?_⟩
  have prime : q.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  rw [boundedVal_eq prime (by decide) (by decide), boundedVal_eq prime hm₀ hbound]
  simpa [twelve_three] using candidate_minors hp (by decide) hm q 3

/-- Kernel evaluation on finitely many integers. The general proof above supplies
the entire infinite tail. -/
private theorem small_certificate (p bound : ℕ) (hb : bound ≤ 144)
    (h : ((List.range bound).all fun m => decide (m ≤ 12) || !passesTwelve p m) = true)
    (hp : p.Prime) (m : ℕ) (hm : IsCandidate p 12 m) : bound ≤ m := by
  by_contra! hlt
  have H := (List.all_eq_true.mp h) m (List.mem_range.mpr hlt)
  have hkm := hm.1
  simp [show ¬m ≤ 12 from by omega, passes_of_candidate hp hm (by omega)] at H

theorem twelve_two : IsTValue 2 12 27 := by
  refine ⟨⟨by decide, 18, 1, 1, by decide⟩, ?_⟩
  exact small_certificate 2 27 (by decide) (by decide) (by decide)

theorem twelve_three_minimum : IsTValue 3 12 18 := by
  refine ⟨⟨by decide, 6, 1, 1, by decide⟩, ?_⟩
  exact small_certificate 3 18 (by decide) (by decide) (by decide)

theorem twelve_five : IsTValue 5 12 54 := by
  refine ⟨⟨by decide, 18, 1, 3, by decide⟩, ?_⟩
  exact small_certificate 5 54 (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem twelve_seven : IsTValue 7 12 144 := by
  refine ⟨twelve_upper (by decide), ?_⟩
  exact small_certificate 7 144 (by decide) (by decide) (by decide)

/-- The exact stable value at k = 12, beginning with the prime 7. -/
theorem twelve_from_seven {p : ℕ} (hp : p.Prime) (h₇ : 7 ≤ p) : IsTValue p 12 144 := by
  by_cases h₉ : 9 ≤ p
  · exact twelve_minimum_large hp h₉
  have h₈ : p ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hp)
  have : p = 7 := by omega
  exact this ▸ twelve_seven

end OeisA343881
