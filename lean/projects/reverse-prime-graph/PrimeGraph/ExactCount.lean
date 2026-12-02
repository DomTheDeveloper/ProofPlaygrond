import PrimeGraph.BitGraph
import PrimeGraph.OracleSearch
import PrimeGraph.MachineModel
import Mathlib.Data.Finset.Card

/-! Exact counts and factor recovery. By Dom the Developer.
Finite sets specify answers; they do not implement an efficient counter. -/
namespace PrimeGraph.ExactCount
open OracleSearch

def exactPairs (N t : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
    (fun x => 1 < x.1 ∧ 1 < x.2 ∧ x.2 < x.1 ∧ x.1 * x.2 = N ∧ x.2 ≤ t)

def exactCount (N t : Nat) : Nat := (exactPairs N t).card

theorem factor_bounds (p q : Nat) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    p ≤ p * q ∧ q ≤ p * q := by
  constructor
  · calc
      p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * q := Nat.mul_le_mul_left p (by have := hq.two_le; omega)
  · calc
      q = 1 * q := (Nat.one_mul q).symm
      _ ≤ p * q := Nat.mul_le_mul_right q (by have := hp.two_le; omega)

theorem exactPairs_membership (p q t : Nat) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : q < p) (x : Nat × Nat) :
    x ∈ exactPairs (p * q) t ↔ x = (p, q) ∧ q ≤ t := by
  rcases x with ⟨a, b⟩
  constructor
  · intro h
    have h := Finset.mem_filter.mp h
    obtain ⟨ha, hb⟩ := BitGraph.nontrivial_oriented_pair_unique p q a b hp hq hpq
      h.2.1 h.2.2.1 h.2.2.2.2.1 h.2.2.2.1
    subst a
    subst b
    exact ⟨rfl, h.2.2.2.2.2⟩
  · rintro ⟨h, ht⟩
    cases h
    have hb := factor_bounds p q hp hq
    apply Finset.mem_filter.mpr
    refine ⟨?_, by have := hp.two_le; omega,
      by have := hq.two_le; omega, hpq, rfl, ht⟩
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

theorem exactPairs_eq (p q t : Nat) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : q < p) :
    exactPairs (p * q) t = if q ≤ t then {(p, q)} else ∅ := by
  ext x
  rw [exactPairs_membership p q t hp hq hpq x]
  by_cases h : q ≤ t <;> simp [h]

theorem exactCount_eq_indicator (p q t : Nat) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : q < p) :
    exactCount (p * q) t = if q ≤ t then 1 else 0 := by
  unfold exactCount
  rw [exactPairs_eq p q t hp hq hpq]
  by_cases h : q ≤ t <;> simp [h]

def prefixAnswer (N t : Nat) : Bool := decide (0 < exactCount N t)

theorem prefixAnswer_correct (p q : Nat) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : q < p) :
    ThresholdCorrect (prefixAnswer (p * q)) q := by
  intro t
  unfold prefixAnswer
  rw [exactCount_eq_indicator p q t hp hq hpq]
  by_cases h : q ≤ t <;> simp [h]

theorem exact_counter_recovers_factor (p q n : Nat) (hp : Nat.Prime p)
    (hq : Nat.Prime q) (hpq : q < p) (hbits : p * q < 2 ^ n) :
    bisect (prefixAnswer (p * q)) n 0 (p * q) = q ∧
    queryCount (prefixAnswer (p * q)) n 0 (p * q) = n := by
  exact threshold_recovery _ q (p * q) n (prefixAnswer_correct p q hp hq hpq)
    (factor_bounds p q hp hq).2 hbits

theorem any_exact_counter_recovers_factor (counter : Nat → Nat → Nat)
    (p q n : Nat) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : q < p)
    (hbits : p * q < 2 ^ n)
    (hcounter : ∀ t, counter (p * q) t = exactCount (p * q) t) :
    bisect (fun t => decide (0 < counter (p * q) t)) n 0 (p * q) = q := by
  have hanswer : ThresholdCorrect (fun t => decide (0 < counter (p * q) t)) q := by
    intro t
    change decide (0 < counter (p * q) t) = decide (q ≤ t)
    rw [hcounter t]
    exact prefixAnswer_correct p q hp hq hpq t
  exact (threshold_recovery _ q (p * q) n hanswer (factor_bounds p q hp hq).2 hbits).1

theorem machinePrime_iff (p : Nat) : MachineModel.Prime p ↔ Nat.Prime p :=
  Nat.prime_def.symm

def recoverPair (answer : Nat → Bool) (N n : Nat) : Nat × Nat :=
  let q := bisect answer n 0 N
  (N / q, q)

theorem threshold_recovers_pair (answer : Nat → Bool) (p q n : Nat)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hanswer : ThresholdCorrect answer q) (hbits : p * q < 2 ^ n) :
    recoverPair answer (p * q) n = (p, q) := by
  have h := (threshold_recovery answer q (p * q) n hanswer
    (factor_bounds p q hp hq).2 hbits).1
  simp only [recoverPair, h, Nat.mul_div_cancel p hq.pos]

def boxPairs (N t : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
    (fun x => 1 < x.1 ∧ 1 < x.2 ∧ x.2 < x.1 ∧ x.2 ≤ t)

def cumulativeCount (N t Z : Nat) : Nat :=
  ((boxPairs N t).filter (fun x => x.1 * x.2 ≤ Z)).card

theorem exactPairs_as_filter (N t : Nat) :
    exactPairs N t = (boxPairs N t).filter (fun x => x.1 * x.2 = N) := by
  ext x
  constructor
  · intro h
    have h := Finset.mem_filter.mp h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h.2.2.2.2.1⟩
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · intro h
    have h := Finset.mem_filter.mp h
    have hb := Finset.mem_filter.mp h.1
    exact Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, h.2, hb.2.2.2.2⟩

theorem nat_product_count_split (B : Finset (Nat × Nat)) (Z : Nat) (hZ : 0 < Z) :
    (B.filter (fun x => x.1 * x.2 ≤ Z)).card =
      (B.filter (fun x => x.1 * x.2 ≤ Z - 1)).card +
      (B.filter (fun x => x.1 * x.2 = Z)).card := by
  have he : B.filter (fun x => x.1 * x.2 ≤ Z) =
      B.filter (fun x => x.1 * x.2 ≤ Z - 1) ∪
      B.filter (fun x => x.1 * x.2 = Z) := by
    ext x
    by_cases hx : x ∈ B
    · simp only [Finset.mem_filter, Finset.mem_union, hx, true_and]
      omega
    · simp [hx]
  have hd : Disjoint (B.filter (fun x => x.1 * x.2 ≤ Z - 1))
      (B.filter (fun x => x.1 * x.2 = Z)) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    omega
  rw [he, Finset.card_union_of_disjoint hd]

theorem cumulative_difference (N t : Nat) (hN : 0 < N) :
    cumulativeCount N t N - cumulativeCount N t (N - 1) = exactCount N t := by
  have h := nat_product_count_split (boxPairs N t) N hN
  rw [← exactPairs_as_filter N t] at h
  change cumulativeCount N t N = cumulativeCount N t (N - 1) + exactCount N t at h
  omega

def differenceAnswer (counter : Nat → Nat → Nat → Nat) (N t : Nat) : Bool :=
  decide (0 < counter N t N - counter N t (N - 1))

theorem cumulative_counter_recovers_pair (counter : Nat → Nat → Nat → Nat)
    (p q n : Nat) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : q < p)
    (hbits : p * q < 2 ^ n)
    (hcounter : ∀ t Z, counter (p * q) t Z = cumulativeCount (p * q) t Z) :
    recoverPair (differenceAnswer counter (p * q)) (p * q) n = (p, q) ∧
    2 * queryCount (differenceAnswer counter (p * q)) n 0 (p * q) = 2 * n := by
  have hanswer : ThresholdCorrect (differenceAnswer counter (p * q)) q := by
    intro t
    change decide (0 < counter (p * q) t (p * q) -
      counter (p * q) t (p * q - 1)) = decide (q ≤ t)
    rw [hcounter, hcounter, cumulative_difference (p * q) t (Nat.mul_pos hp.pos hq.pos)]
    exact prefixAnswer_correct p q hp hq hpq t
  exact ⟨threshold_recovers_pair _ p q n hp hq hanswer hbits,
    by rw [queryCount_eq_fuel]⟩

end PrimeGraph.ExactCount
