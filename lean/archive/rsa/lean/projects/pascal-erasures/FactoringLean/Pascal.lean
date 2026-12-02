module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace FactoringLean

/-- The canonical residue of the signed binomial. Both executable inputs are public. -/
def signedBinom (N t : ℕ) : ZMod N :=
  (-1) ^ t * ((N - 1).choose t : ℕ)

def direction (N t : ℕ) : Bool := decide (N < 2 * (signedBinom N t).val)

theorem prime_vanishes {r N t : ℕ} (hr : r.Prime) (hN : r ∣ N) (ht : ¬ r ∣ t) :
    N.choose t ≡ 0 [MOD r] := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hz : 0 < t % r := Nat.pos_of_ne_zero fun h => ht (Nat.dvd_iff_mod_eq_zero.mpr h)
  simpa only [Nat.mod_eq_zero_of_dvd hN, Nat.choose_eq_zero_of_lt hz, zero_mul] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := r) (n := N) (k := t))

private theorem no_second_multiple {q t : ℕ} (ht : 0 < t) (h2 : t < 2 * q)
    (hne : t ≠ q) : ¬ q ∣ t := by
  rintro ⟨s, rfl⟩
  cases s with
  | zero => simp at ht
  | succ s =>
    cases s with
    | zero => simp at hne
    | succ s =>
      have := Nat.mul_le_mul_left q (show 2 ≤ s + 2 by omega)
      exact (not_le.mpr h2) (by simpa [Nat.mul_comm 2 q, Nat.add_assoc] using this)

/-- The first part of row N has just one nonzero interior coefficient. -/
theorem row_low {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p)
    (ht : 0 < t) (htp : t < p) (htq : t < 2 * q) :
    ((p*q).choose t : ZMod (p*q)) = if t = q then (p : ZMod (p*q)) else 0 := by
  have hc := (Nat.coprime_primes hp hq).2 (Nat.ne_of_gt hlt)
  have h₁ := prime_vanishes hp (dvd_mul_right p q)
    (show ¬ p ∣ t from fun h => (not_le.mpr htp) (Nat.le_of_dvd ht h))
  split_ifs with he
  · subst t
    apply (ZMod.natCast_eq_natCast_iff ..).2
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).1
    constructor
    · exact h₁.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
    · let _ : Fact q.Prime := ⟨hq⟩
      have h := Choose.choose_mul_mul_modEq_choose_nat (p := q) (a := p) (b := 1)
      simpa only [Nat.mul_one, Nat.choose_one_right, Nat.mul_comm q p] using h
  · rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).1
      ⟨h₁, prime_vanishes hq (dvd_mul_left q p) (no_second_multiple ht htq he)⟩

private theorem prefix_step {N : ℕ} (hN : 0 < N) (t : ℕ) :
    signedBinom N (t + 1) = signedBinom N t + (-1 : ZMod N) ^ (t+1) * (N.choose (t+1) : ℕ) := by
  have hrow : N.choose (t+1) = (N-1).choose t + (N-1).choose (t+1) := by
    conv_lhs => rw [show N = (N-1)+1 by omega]
    exact Nat.choose_succ_succ _ _
  rw [hrow]
  simp only [signedBinom, pow_succ, Nat.cast_add]
  ring

/-- The identity holds on the larger interval t < min(p,2q), including unbalanced inputs. -/
theorem signed_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hlt : q < p) (t : ℕ) (htp : t < p) (htq : t < 2*q) :
    signedBinom (p*q) t = if t < q then 1 else 1 - (p : ZMod (p*q)) := by
  induction t with
  | zero => simp [signedBinom, hq.pos]
  | succ t ih =>
    rw [prefix_step (Nat.mul_pos hp.pos hq.pos),
      ih (by omega) (by omega), row_low hp hq hlt (by omega) htp htq]
    by_cases he : t + 1 = q
    · have ho : (-1 : ZMod (p*q)) ^ (t+1) = -1 := by
        rw [he]; exact (hq.odd_of_ne_two (by omega)).neg_one_pow
      rw [ite_eq_left he, ite_eq_left (show t < q by omega), ite_eq_right (show ¬t+1 < q by omega), ho]
      ring
    · rw [ite_eq_right he]
      by_cases hb : t < q
      · simp [hb, show t+1 < q by omega]
      · simp [hb, show ¬t+1 < q by omega]

theorem signed_value {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hlt : q < p) (htp : t < p) (htq : t < 2*q) :
    (signedBinom (p*q) t).val = if t < q then 1 else p*q + 1 - p := by
  rw [signed_step hp hq hq2 hlt t htp htq]
  have hN : 2*p < p*q := by nlinarith [Nat.mul_le_mul_left p (show 3 ≤ q by omega), hp.pos]
  split_ifs
  · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  · have hcast : ((p*q+1-p : ℕ) : ZMod (p*q)) = 1 - (p : ZMod (p*q)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    rw [← hcast, ZMod.val_natCast_of_lt (by have := hp.one_lt; omega)]

theorem factor_sqrt_bounds {p q : ℕ} (hq : 0 < q) (hlt : q < p) :
    q ≤ (p*q).sqrt ∧ (p*q).sqrt < p := by
  exact ⟨Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ hlt.le),
    Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_left hlt (by omega))⟩

/-- For each index in the public balanced interval, the upper-half bit means q ≤ t. -/
theorem balanced_direction {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hlt : q < p) (hb : p < 2*q) (ht : t ≤ (p*q).sqrt) :
    direction (p*q) t = true ↔ q ≤ t := by
  have hs := factor_sqrt_bounds hq.pos hlt
  simp only [direction, decide_eq_true_eq]
  rw [signed_value hp hq hq2 hlt (by omega) (by omega)]
  have hN : 2*p < p*q := by nlinarith [Nat.mul_le_mul_left p (show 3 ≤ q by omega), hp.pos]
  split_ifs <;> omega

/-- Decode a single exact binomial evaluation at a public index. -/
def readFactor (N t : ℕ) : ℕ := (1 - signedBinom N t).val

theorem readFactor_correct {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hlt : q < p) (hqt : q ≤ t) (htp : t < p) (htq : t < 2*q) :
    readFactor (p*q) t = p := by
  unfold readFactor
  rw [signed_step hp hq hq2 hlt t htp htq, ite_eq_right (by omega), sub_sub_cancel]
  apply ZMod.val_natCast_of_lt
  nlinarith [Nat.mul_le_mul_left p (show 2 ≤ q by omega), hp.pos]

theorem endpoint_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : 2 < q) (hlt : q < p) (hb : p < 2*q) :
    let N := p*q
    let r := readFactor N N.sqrt
    (r, N / r) = (p, q) := by
  have hs := factor_sqrt_bounds hq.pos hlt
  dsimp only
  rw [readFactor_correct hp hq hq2 hlt hs.1 hs.2 (by omega), Nat.mul_div_cancel_left _ hp.pos]

/-- Logarithmically many public endpoints suffice even for unequal factor bit lengths. -/
theorem dyadic_coverage {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hlt : q < p) : ∃ e ≤ Nat.log 2 (p*q) + 1,
    readFactor (p*q) (min (p*q).sqrt (2^e)) = p := by
  let e := Nat.log 2 (q-1) + 1
  have hs := factor_sqrt_bounds hq.pos hlt
  have hN : q-1 ≤ p*q := le_trans (Nat.sub_le ..) (by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by omega))
  refine ⟨e, Nat.succ_le_succ (Nat.log_mono_right hN), ?_⟩
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q-1)
  have hd := Nat.pow_log_le_self 2 (show q-1 ≠ 0 by omega)
  have hhi : 2 ^ e < 2*q := by dsimp [e]; rw [pow_succ]; omega
  apply readFactor_correct hp hq hq2 hlt
  · exact le_min hs.1 (by dsimp [e]; omega)
  · exact lt_of_le_of_lt (min_le_left ..) hs.2
  · exact lt_of_le_of_lt (min_le_right ..) hhi

end FactoringLean
