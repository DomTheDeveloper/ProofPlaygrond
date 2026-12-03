module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# Divisor-swap orbit: checked core

Byline: Dom the Developer.

This file formalizes the N-only map, its semiprime orbit prefix, endpoint and
algebraic recovery identities. It makes no efficient-factorization claim.
The six-interval theorem is not asserted as a verified theorem in this file.
-/

namespace PnScaling

def divisorSwap (N x : ℕ) : ℕ :=
  if 1 < x ∧ x < N ∧ x ∣ N then N / x else x

def step (N x : ℕ) : ℕ := divisorSwap N ((x + 1) % N)

def orbit (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => step N (orbit N t)

theorem proper_divisor_prime_product {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hx1 : 1 < x) (hxN : x < p * q) (hxd : x ∣ p * q) :
    x = p ∨ x = q := by
  by_cases hpx : p ∣ x
  · obtain ⟨k, rfl⟩ := hpx
    have hkq : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hxd
    rcases hq.eq_one_or_self_of_dvd k hkq with hk | hk
    · left
      simp [hk]
    · subst k
      omega
  · have hcp : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
    have hxq : x ∣ q := hcp.dvd_of_dvd_mul_left hxd
    rcases hq.eq_one_or_self_of_dvd x hxq with hx | hx
    · omega
    · exact Or.inr hx

theorem divisorSwap_fixed {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hxp : x ≠ p) (hxq : x ≠ q) :
    divisorSwap (p * q) x = x := by
  unfold divisorSwap
  split_ifs with h
  · rcases proper_divisor_prime_product hp hq h.1 h.2.1 h.2.2 with he | he
    · exact False.elim (hxp he)
    · exact False.elim (hxq he)
  · rfl

theorem divisorSwap_at_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    divisorSwap (p * q) q = p := by
  have hqN : q < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hqd : q ∣ p * q := dvd_mul_left q p
  simp [divisorSwap, hq.one_lt, hqN, hqd, hq.ne_zero]

theorem step_before_first_factor {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hx : x + 1 < q) :
    step (p * q) x = x + 1 := by
  have hqN : q < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hxN : x + 1 < p * q := lt_trans hx hqN
  unfold step
  rw [Nat.mod_eq_of_lt hxN]
  apply divisorSwap_fixed hp hq <;> omega

theorem step_at_first_factor {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : x + 1 = q) :
    step (p * q) x = p := by
  have hqN : q < p * q := by nlinarith [hp.two_le, hq.two_le]
  simp only [step, hx, Nat.mod_eq_of_lt hqN]
  exact divisorSwap_at_q hp hq

theorem step_above_factors {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hpx : p < x + 1) (hxN : x + 1 < p * q) :
    step (p * q) x = x + 1 := by
  unfold step
  rw [Nat.mod_eq_of_lt hxN]
  apply divisorSwap_fixed hp hq <;> omega

theorem orbit_prefix {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (t : ℕ) (ht : t < p * q - (p - q)) :
    orbit (p * q) t = if t < q then t else t + (p - q) := by
  have hqpos : 0 < q := hq.pos
  have hgap : q + (p - q) = p := by omega
  have hgapN : p - q ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  induction t with
  | zero => simp [orbit, hqpos]
  | succ t ih =>
    have ht' : t < p * q - (p - q) := by omega
    rw [orbit, ih ht']
    by_cases htq : t < q
    · rw [ite_eq_left htq]
      by_cases hnq : t + 1 < q
      · rw [ite_eq_left hnq]
        exact step_before_first_factor hp hq hqp hnq
      · rw [ite_eq_right hnq]
        have he : t + 1 = q := by omega
        rw [step_at_first_factor hp hq he]
        omega
    · rw [ite_eq_right htq]
      have hnq : ¬t + 1 < q := by omega
      rw [ite_eq_right hnq]
      have hpx : p < (t + (p - q)) + 1 := by omega
      have hxN : (t + (p - q)) + 1 < p * q := by omega
      rw [step_above_factors hp hq hqp hpx hxN]
      omega

theorem sqrt_between_factors {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    q ≤ Nat.sqrt (p * q) ∧ Nat.sqrt (p * q) < p := by
  constructor
  · apply Nat.le_sqrt.mpr
    nlinarith [hq.two_le]
  · apply Nat.sqrt_lt.mpr
    nlinarith [hp.two_le]

theorem sqrt_before_outer_wrap {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    Nat.sqrt (p * q) < p * q - (p - q) := by
  have hs : Nat.sqrt (p * q) < p := (sqrt_between_factors hp hq hqp).2
  have hle : p ≤ p * q - (p - q) := by
    have hgap : p - q ≤ p := Nat.sub_le p q
    have htwo : 2 * p ≤ p * q := by nlinarith [hq.two_le]
    have hgapN : p - q ≤ p * q := by omega
    have hcancel := Nat.sub_add_cancel hgapN
    omega
  exact lt_of_lt_of_le hs hle

theorem sqrt_endpoint {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    orbit (p * q) (Nat.sqrt (p * q)) = Nat.sqrt (p * q) + (p - q) := by
  rw [orbit_prefix hp hq hqp _ (sqrt_before_outer_wrap hp hq hqp)]
  exact ite_eq_right (by have := (sqrt_between_factors hp hq hqp).1; omega)

theorem threshold_on_prefix {p q t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (ht : t < p * q - (p - q)) :
    orbit (p * q) t ≠ t ↔ q ≤ t := by
  rw [orbit_prefix hp hq hqp t ht]
  by_cases h : t < q
  · simp [h]
  · simp only [h, ite_false]
    constructor <;> intro h'
    · omega
    · omega

theorem recovered_gap {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    orbit (p * q) (Nat.sqrt (p * q)) - Nat.sqrt (p * q) = p - q := by
  rw [sqrt_endpoint hp hq hqp]
  omega

theorem gap_discriminant (p q : ℤ) :
    (p - q)^2 + 4 * (p*q) = (p+q)^2 := by ring

theorem recover_from_sum_gap (p q : ℤ) :
    ((p+q)+(p-q))/2 = p ∧ ((p+q)-(p-q))/2 = q := by
  constructor
  · have h : (p+q)+(p-q) = p*2 := by ring
    rw [h]
    omega
  · have h : (p+q)-(p-q) = q*2 := by ring
    rw [h]
    omega

theorem recover_from_nonnegative_square_root {p q r : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hroot : r^2 = (p-q)^2 + 4*(p*q)) :
    (r+(p-q))/2 = p ∧ (r-(p-q))/2 = q := by
  have hs : r = p+q := by
    rw [gap_discriminant] at hroot
    nlinarith
  rw [hs]
  exact recover_from_sum_gap p q

/-!
## Scoped recurrence obstruction

This concerns scalar, homogeneous, constant-coefficient linear recurrences on
the ordinary numeric orbit values. It does not rule out nonlinear recurrences,
other state encodings, or efficient factorization algorithms.
-/

theorem affine_window_sum {k : ℕ} (c : Fin k → ℚ) (n : ℕ)
    (hmass : (∑ i, c i) = 1)
    (hindex : (∑ i, c i * (i.val : ℚ)) = (k : ℚ)) :
    (∑ i, c i * ((n : ℚ) + (i.val : ℚ))) = (n : ℚ) + (k : ℚ) := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmass, hindex]
  ring

theorem no_short_homogeneous_recurrence {q k : ℕ} {d : ℚ}
    (hd : d ≠ 0) (hk : k + 1 < q) (u : ℕ → ℚ)
    (hprefix : ∀ n, n < q → u n = (n : ℚ))
    (hjump : u q = (q : ℚ) + d) :
    ¬ ∃ c : Fin k → ℚ, ∀ n, n + k ≤ q →
      u (n + k) = ∑ i, c i * u (n + i.val) := by
  rintro ⟨c, hrec⟩
  have hindex : (∑ i, c i * (i.val : ℚ)) = (k : ℚ) := by
    have h := hrec 0 (by omega)
    simp only [Nat.zero_add] at h
    rw [hprefix k (by omega)] at h
    have hs : (∑ i, c i * u i.val) = ∑ i, c i * (i.val : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hprefix i.val (by have := i.isLt; omega)]
    rw [hs] at h
    exact h.symm
  have hmass : (∑ i, c i) = 1 := by
    have h := hrec 1 (by omega)
    rw [hprefix (1 + k) (by omega)] at h
    have hs : (∑ i, c i * u (1 + i.val)) =
        (∑ i, c i) + ∑ i, c i * (i.val : ℚ) := by
      calc
        _ = ∑ i, c i * (1 + (i.val : ℚ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hprefix (1 + i.val) (by have := i.isLt; omega)]
          norm_num
        _ = _ := by simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
    rw [hs, hindex] at h
    push_cast at h
    linarith
  have hn : q - k + k = q := Nat.sub_add_cancel (by omega)
  have hlast := hrec (q - k) (by omega)
  rw [hn, hjump] at hlast
  have hsum : (∑ i, c i * u (q - k + i.val)) = (q : ℚ) := by
    calc
      _ = ∑ i, c i * (((q - k : ℕ) : ℚ) + (i.val : ℚ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hprefix (q - k + i.val) (by have := i.isLt; omega)]
        norm_num
      _ = ((q - k : ℕ) : ℚ) + (k : ℚ) := affine_window_sum c (q-k) hmass hindex
      _ = (q : ℚ) := by exact_mod_cast hn
  rw [hsum] at hlast
  exact hd (by linarith)

theorem semiprime_no_short_homogeneous_recurrence {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) (hk : k + 1 < q) :
    ¬ ∃ c : Fin k → ℚ, ∀ n, n + k ≤ q →
      (orbit (p*q) (n+k) : ℚ) = ∑ i, c i * (orbit (p*q) (n+i.val) : ℚ) := by
  have hqL : q < p*q - (p-q) :=
    lt_of_le_of_lt (sqrt_between_factors hp hq hqp).1
      (sqrt_before_outer_wrap hp hq hqp)
  have hd : ((p-q : ℕ) : ℚ) ≠ 0 := by
    have : p-q ≠ 0 := by omega
    exact_mod_cast this
  apply no_short_homogeneous_recurrence hd hk (fun n => (orbit (p*q) n : ℚ))
  · intro n hn
    rw [orbit_prefix hp hq hqp n (lt_trans hn hqL), ite_eq_left hn]
  · rw [orbit_prefix hp hq hqp q hqL, ite_eq_right (by omega)]
    push_cast
    rfl

end PnScaling

#print axioms PnScaling.sqrt_endpoint
#print axioms PnScaling.threshold_on_prefix
#print axioms PnScaling.recover_from_nonnegative_square_root
#print axioms PnScaling.semiprime_no_short_homogeneous_recurrence
