import SquareReturns
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-! # Continuous prime-factor families for the A362684 iteration
Sequence by Kevin L. Schwartz and Christian N. K. Anderson.
Proof and formalization by Dom the Developer.
-/
namespace A362684Lifetimes.ContinuousFactors
open Finset
noncomputable section

private def support (n : ℕ) := n.primeFactors.erase 2

/-- A continuous real function for each odd prime factor, specializing to that prime at b. -/
structure Family (n : ℕ) (b : ℝ) where
  factor : ℕ → ℝ → ℝ
  cont : ∀ p ∈ n.primeFactors.erase 2, Continuous (factor p)
  at_base : ∀ p ∈ n.primeFactors.erase 2, factor p b = p

def value {n b} (F : Family n b) (t : ℝ) : ℝ :=
  2^n.factorization 2 * ∏ p ∈ support n, F.factor p t ^ n.factorization p

def successor {n b} (F : Family n b) (t : ℝ) : ℝ :=
  4*value F t+1-(4*(2:ℝ)^n.factorization 2-1)*
    ∏ p ∈ support n, ∑ j ∈ range (n.factorization p+1), F.factor p t ^ j

private theorem forces_negative {n b} (F : Family n b) {s : ℝ}
    (h : value F s ≤ 0) : ∃ t, successor F t < 0 := by
  classical
  obtain ⟨p,hp,hs⟩ : ∃ p ∈ support n, F.factor p s ≤ 0 := by
    by_contra! pos
    exact (not_lt_of_ge h) (mul_pos (by positivity) (prod_pos fun i hi => pow_pos (pos i hi) _))
  have ne : (support n).Nonempty := ⟨p,hp⟩
  let m := fun t => (support n).inf' ne (fun i => F.factor i t)
  have hm : Continuous m := Continuous.finset_inf'_apply ne F.cont
  have ms : m s ≤ 0 := (inf'_le _ hp).trans hs
  have mb : 0 ≤ m b := (le_inf'_iff ne _).mpr fun i hi => by rw [F.at_base _ hi]; positivity
  obtain ⟨t,ht⟩ := intermediate_value_univ s b hm (show (0:ℝ) ∈ Set.Icc (m s) (m b) from ⟨ms,mb⟩)
  have nonneg (i) (hi : i ∈ support n) : 0 ≤ F.factor i t := ht ▸ inf'_le (fun i => F.factor i t) hi
  obtain ⟨q,hq,hmin⟩ := (support n).exists_min_image (fun i => F.factor i t) ne
  have hq0 : F.factor q t = 0 := le_antisymm ((le_inf'_iff ne _).mpr hmin |>.trans ht.le) (nonneg _ hq)
  have hqmem := (mem_erase.mp (show q ∈ n.primeFactors.erase 2 from hq)).2
  have exponent_ne : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hqmem
  have eq0 : value F t = 0 := by
    unfold value
    rw [prod_eq_zero hq (by rw [hq0, zero_pow exponent_ne])]
    simp
  have totals : (1:ℝ) ≤ ∏ i ∈ support n, ∑ j ∈ range (n.factorization i+1), F.factor i t ^ j := by
    apply one_le_prod₀
    intro i hi
    rw [sum_range_succ']
    have := sum_nonneg (s := range (n.factorization i)) (f := fun j => F.factor i t ^ (j+1))
      (fun j _ => pow_nonneg (nonneg _ hi) _)
    simpa using this
  have scale : (1:ℝ) ≤ 2^n.factorization 2 := one_le_pow₀ (by norm_num)
  refine ⟨t,?_⟩
  dsimp [successor]
  rw [eq0]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ 4*2^n.factorization 2-1 by linarith))
    (sub_nonneg.mpr totals)]

private theorem nonnegative_of_shape {n b} (F : Family n b) (hs : SquareShape n) (t : ℝ) :
    0 ≤ value F t := by
  apply mul_nonneg (by positivity)
  apply prod_nonneg
  intro p hp
  have pne := (mem_erase.mp (show p ∈ n.primeFactors.erase 2 from hp)).1
  suffices Even (n.factorization p) from this.pow_nonneg _
  obtain ⟨r,hr|hr⟩ := hs
  · simp [hr, Nat.factorization_pow, even_iff_two_dvd]
  · by_cases hz : r=0
    · simp [hr,hz]
    · simp [hr, Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero 2 hz), Nat.factorization_pow,
        Nat.Prime.factorization Nat.prime_two, Ne.symm pne, even_iff_two_dvd]

/-- Two signed step identities and a nonpositive point of the first family
force the fifth iterate of the specialized starter into the stopping set. -/
theorem fifth_iterate_stops {x : ℕ} {b s : ℝ}
    (A : Family x b) (B : Family (step x) b) (C : Family (step (step x)) b)
    (AB : ∀ t, successor A t = value B t) (BC : ∀ t, successor B t = value C t)
    (h : value A s ≤ 0) : step^[5] x ≤ 2 := by
  obtain ⟨t,ht⟩ := forces_negative A h
  rw [AB] at ht
  obtain ⟨u,hu⟩ := forces_negative B ht.le
  rw [BC] at hu
  by_contra! active
  have h4 : 2 < step^[4] (step x) := active
  rcases square_in_two h4 with h1 | h2
  · exact (not_lt_of_ge (nonnegative_of_shape B h1 t)) ht
  · exact (not_lt_of_ge (nonnegative_of_shape C h2 u)) hu

private def singleFactor {n p : ℕ} {b : ℝ} (h : support n = {p})
    (f : ℝ → ℝ) (hf : Continuous f) (hb : f b = p) : Family n b where
  factor := fun _ => f
  cont := fun _ _ => hf
  at_base := by
    intro q hq
    change q ∈ support n at hq
    rw [h, mem_singleton] at hq
    simpa [hq] using hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- A family through 242 attains the bound. -/
theorem sharp_at_242 :
    (∃ (A : Family 242 11) (B : Family (step 242) 11) (C : Family (step (step 242)) 11),
      (∀ t, successor A t = value B t) ∧ (∀ t, successor B t = value C t) ∧ value A 0 = 0) ∧
      HasLifetime 242 5 := by
  constructor
  · change ∃ (A : Family 242 11) (B : Family 38 11) (C : Family 13 11),
      (∀ t, successor A t = value B t) ∧ (∀ t, successor B t = value C t) ∧ value A 0 = 0
    let f := fun t : ℝ => (t^2-7*t-6)/2
    have ha : support 242 = {11} := by norm_num [support, Nat.primeFactors]
    have hb : support 38 = {19} := by norm_num [support, Nat.primeFactors]
    have hc : support 13 = {13} := by norm_num [support, Nat.primeFactors]
    let A := singleFactor ha id continuous_id (b := 11) (by norm_num)
    let B := singleFactor hb f (by dsimp [f]; fun_prop) (b := 11) (by norm_num [f])
    let C := singleFactor hc (fun t => f t-6) (by dsimp [f]; fun_prop) (b := 11) (by norm_num [f])
    have factA : (242:ℕ).factorization 2 = 1 := by simp [← Nat.primeFactorsList_count_eq]
    have factB : (38:ℕ).factorization 2 = 1 := by simp [← Nat.primeFactorsList_count_eq]
    have factC : (13:ℕ).factorization 2 = 0 := by simp [← Nat.primeFactorsList_count_eq]
    have powA : (242:ℕ).factorization 11 = 2 := by simp [← Nat.primeFactorsList_count_eq]
    have powB : (38:ℕ).factorization 19 = 1 := by simp [← Nat.primeFactorsList_count_eq]
    have powC : (13:ℕ).factorization 13 = 1 := by simp [← Nat.primeFactorsList_count_eq]
    refine ⟨A,B,C,?_,?_,?_⟩ <;>
      simp [successor,value,A,B,C,singleFactor,ha,hb,hc,factA,factB,factC,powA,powB,powC,
        sum_range_succ,f] <;> intros <;> ring
  · refine ⟨by decide, by decide, ?_⟩
    intro j hj
    change step^[j] 242 ≤ 2 at hj
    by_contra! hj'
    interval_cases j <;> revert hj <;> decide

#print axioms fifth_iterate_stops
#print axioms sharp_at_242
end
end A362684Lifetimes.ContinuousFactors
