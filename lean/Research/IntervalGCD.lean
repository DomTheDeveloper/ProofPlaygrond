import Research.FactorThreshold

/-!
# Exact interval tests by modular products

Author: Dom the Developer

Intervals are half-open, specified by a start and a width.
-/

namespace Research.IntervalGCD
open RSAMap.MachineModel

def product (lo : Nat) : Nat → Nat
  | 0 => 1
  | width + 1 => product lo width * (lo + width)

structure ModularProduct where
  residue : Nat
  multiplications : Nat
  deriving Repr

def modularProduct (N lo : Nat) : Nat → ModularProduct
  | 0 => ⟨1 % N, 0⟩
  | width + 1 =>
    let previous := modularProduct N lo width
    ⟨previous.residue * (lo + width) % N, previous.multiplications + 1⟩

theorem modularProduct_exact (N lo width : Nat) :
    (modularProduct N lo width).residue = product lo width % N ∧
      (modularProduct N lo width).multiplications = width := by
  induction width with
  | zero => exact ⟨rfl, rfl⟩
  | succ width ih =>
    simp [modularProduct, product, ih.1, ih.2, Nat.mod_mul_mod]

theorem product_append (lo first second : Nat) :
    product lo (first + second) = product lo first * product (lo + first) second := by
  induction second with
  | zero => simp [product]
  | succ second ih =>
    rw [Nat.add_succ, product, product, ih, Nat.mul_assoc, Nat.add_assoc]

/-- With an explicit block degree and point count both capped by K, this
partition covers fewer than K*(K+1) terms, even before any arithmetic. -/
theorem blocked_width_lt_of_cap {width size blocks tail cap : Nat}
    (partition : width = size * blocks + tail) (remainder : tail < size)
    (degreeCap : size ≤ cap) (pointCap : blocks ≤ cap) :
    width < cap * (cap + 1) := by
  have full := Nat.mul_le_mul degreeCap pointCap
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem gcd_eq_one_of_prime {p m : Nat} (prime : Prime p) (miss : ¬ p ∣ m) :
    Nat.gcd p m = 1 := by
  rcases prime.2 _ (Nat.gcd_dvd_left p m) with one | same
  · exact one
  · exact (miss (same ▸ Nat.gcd_dvd_right p m)).elim

private theorem prime_dvd_mul_iff {p x y : Nat} (prime : Prime p) :
    p ∣ x * y ↔ p ∣ x ∨ p ∣ y := by
  constructor
  · intro divides
    by_cases hit : p ∣ x
    · exact Or.inl hit
    · have reduced := (Nat.dvd_gcd_mul_iff_dvd_mul (k := p) (n := x) (m := y)).mpr divides
      rw [gcd_eq_one_of_prime prime hit, Nat.one_mul] at reduced
      exact Or.inr reduced
  · rintro (left | right)
    · exact Nat.dvd_trans left (Nat.dvd_mul_right x y)
    · exact Nat.dvd_trans right (Nat.dvd_mul_left y x)

theorem prime_dvd_product_iff {p : Nat} (prime : Prime p) (lo width : Nat) :
    p ∣ product lo width ↔ ∃ d, lo ≤ d ∧ d < lo + width ∧ p ∣ d := by
  induction width with
  | zero => have := prime.1; simp [product] <;> omega
  | succ width ih =>
    rw [product, prime_dvd_mul_iff prime, ih]
    constructor
    · rintro (⟨d, low, high, divides⟩ | divides)
      · exact ⟨d, low, by omega, divides⟩
      · exact ⟨lo + width, by omega, by omega, divides⟩
    · rintro ⟨d, low, high, divides⟩
      by_cases inside : d < lo + width
      · exact Or.inl ⟨d, low, inside, divides⟩
      · have atEnd : d = lo + width := by omega
        exact Or.inr (atEnd ▸ divides)

def intervalGCD (N lo width : Nat) : Nat :=
  Nat.gcd N (modularProduct N lo width).residue

theorem gcd_of_residue (N lo width residue : Nat)
    (ok : residue = product lo width % N) :
    Nat.gcd N residue = Nat.gcd N (product lo width) := by
  rw [ok]
  exact (Nat.gcd_comm _ _).trans (Nat.gcd_rec _ _).symm

theorem intervalGCD_eq {N p q : Nat} (factors : OrderedFactors N p q)
    {lo width : Nat} (positive : 0 < lo) (belowLarge : lo + width ≤ p) :
    intervalGCD N lo width = Nat.gcd q (product lo width) := by
  have notDivides : ¬ p ∣ product lo width := by
    intro divides
    obtain ⟨d, low, high, primeDivides⟩ := (prime_dvd_product_iff factors.1 lo width).mp divides
    have := Nat.le_of_dvd (by omega : 0 < d) primeDivides
    omega
  have coprime : Nat.gcd p (product lo width) = 1 :=
    gcd_eq_one_of_prime factors.1 notDivides
  rw [intervalGCD, gcd_of_residue N lo width _ (modularProduct_exact N lo width).1,
    ← factors.2.2.2]
  exact Nat.gcd_mul_right_left_of_gcd_eq_one coprime

theorem intervalGCD_eq_one_or_small {N p q : Nat} (factors : OrderedFactors N p q)
    {lo width : Nat} (positive : 0 < lo) (belowLarge : lo + width ≤ p) :
    intervalGCD N lo width = 1 ∨ intervalGCD N lo width = q := by
  rw [intervalGCD_eq factors positive belowLarge]
  exact factors.2.1.2 _ (Nat.gcd_dvd_left _ _)

theorem intervalGCD_returns_small {N p q : Nat} (factors : OrderedFactors N p q)
    {lo width : Nat} (positive : 0 < lo) (belowLarge : lo + width ≤ p)
    (low : lo ≤ q) (high : q < lo + width) :
    intervalGCD N lo width = q := by
  have divides := (prime_dvd_product_iff factors.2.1 lo width).mpr
    ⟨q, low, high, Nat.dvd_refl _⟩
  rw [intervalGCD_eq factors positive belowLarge]
  exact Nat.gcd_eq_left divides

def intervalTest (N lo width : Nat) : Bool :=
  let d := intervalGCD N lo width
  decide (lo ≤ d ∧ d < lo + width)

theorem intervalTest_correct {N p q : Nat} (factors : OrderedFactors N p q)
    {lo width : Nat} (low : 2 ≤ lo) (belowLarge : lo + width ≤ p) :
    intervalTest N lo width = true ↔ lo ≤ q ∧ q < lo + width := by
  have positive : 0 < lo := by omega
  constructor
  · intro answer
    have within : lo ≤ intervalGCD N lo width ∧ intervalGCD N lo width < lo + width :=
      of_decide_eq_true answer
    rcases intervalGCD_eq_one_or_small factors positive belowLarge with one | small
    · rw [one] at within
      omega
    · simpa only [small] using within
  · rintro ⟨left, right⟩
    unfold intervalTest
    rw [intervalGCD_returns_small factors positive belowLarge left right]
    exact decide_eq_true ⟨left, right⟩

theorem root_between {N p q : Nat} (factors : OrderedFactors N p q) :
    q ≤ Nat.sqrt N ∧ Nat.sqrt N < p := by
  have pPos : 0 < p := by have := factors.1.1; omega
  have lower : q * q ≤ N := by
    rw [← factors.2.2.2]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt factors.2.2.1)
  have upper : N < p * p := by
    rw [← factors.2.2.2]
    exact Nat.mul_lt_mul_of_pos_left factors.2.2.1 pPos
  constructor
  · apply Nat.le_of_not_gt
    intro tooSmall
    have square := Nat.mul_le_mul (show Nat.sqrt N + 1 ≤ q by omega)
      (show Nat.sqrt N + 1 ≤ q by omega)
    have cut := Nat.lt_succ_sqrt N
    change N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) at cut
    omega
  · apply Nat.lt_of_not_ge
    intro tooLarge
    have square := Nat.mul_le_mul tooLarge tooLarge
    have cut := Nat.sqrt_le N
    omega

/-- Both factors from public N via one gcd and exact division. -/
def recover (N : Nat) : Nat × Nat :=
  let d := intervalGCD N 2 (Nat.sqrt N - 1)
  (N / d, d)

theorem recover_correct {N p q : Nat} (factors : OrderedFactors N p q) :
    recover N = (p, q) := by
  obtain ⟨small, large⟩ := root_between factors
  have qTwo := factors.2.1.1
  have g : intervalGCD N 2 (Nat.sqrt N - 1) = q :=
    intervalGCD_returns_small factors (by decide) (by omega) qTwo (by omega)
  have quotient : N / q = p := by
    rw [← factors.2.2.2]
    exact Nat.mul_div_cancel p (by omega)
  change (N / intervalGCD N 2 (Nat.sqrt N - 1), intervalGCD N 2 (Nat.sqrt N - 1)) = (p, q)
  rw [g, quotient]

theorem recover_multiplications (N : Nat) :
    (modularProduct N 2 (Nat.sqrt N - 1)).multiplications = Nat.sqrt N - 1 :=
  (modularProduct_exact N 2 (Nat.sqrt N - 1)).2

/-- Return the exact threshold answer and modular multiplication count. -/
def threshold (N t : Nat) : Bool × Nat :=
  let U := Nat.sqrt N
  if t < 2 then (true, 0)
  else if U < t then (false, 0)
  else if t - 2 ≤ U + 1 - t then
    (!intervalTest N 2 (t - 2), t - 2)
  else
    (intervalTest N t (U + 1 - t), U + 1 - t)

theorem threshold_correct {N p q : Nat} (factors : OrderedFactors N p q) (t : Nat) :
    (threshold N t).1 = true ↔ t ≤ q := by
  obtain ⟨small, large⟩ := root_between factors
  have qTwo := factors.2.1.1
  unfold threshold
  dsimp only
  split
  · simp
    omega
  · split
    · simp
      omega
    · split
      · have left := intervalTest_correct factors (lo := 2) (width := t - 2)
          (by decide) (by omega)
        cases answer : intervalTest N 2 (t - 2) <;> simp_all <;> omega
      · have right := intervalTest_correct factors (lo := t)
          (width := Nat.sqrt N + 1 - t) (by omega) (by omega)
        rw [right]
        omega

theorem threshold_multiplications (N t : Nat) :
    (threshold N t).2 =
      if 2 ≤ t ∧ t ≤ Nat.sqrt N then min (t - 2) (Nat.sqrt N + 1 - t) else 0 := by
  unfold threshold
  dsimp only
  by_cases small : t < 2
  · simp [small, show ¬ (2 ≤ t ∧ t ≤ Nat.sqrt N) by omega]
  by_cases large : Nat.sqrt N < t
  · simp [small, large, show ¬ (2 ≤ t ∧ t ≤ Nat.sqrt N) by omega]
  have within : 2 ≤ t ∧ t ≤ Nat.sqrt N := by omega
  by_cases shorter : t - 2 ≤ Nat.sqrt N + 1 - t
  · simp [small, large, within, shorter, Nat.min_eq_left shorter]
  · have other : Nat.sqrt N + 1 - t ≤ t - 2 := by omega
    simp [small, large, within, shorter, Nat.min_eq_right other]

theorem threshold_at_most_half (N t : Nat) :
    2 * (threshold N t).2 ≤ Nat.sqrt N - 1 := by
  rw [threshold_multiplications]
  split
  · have first := Nat.min_le_left (t - 2) (Nat.sqrt N + 1 - t)
    have second := Nat.min_le_right (t - 2) (Nat.sqrt N + 1 - t)
    omega
  · omega

/-- The first threshold at even input length 2k+6 costs at least 2^k
reference multiplications, even when choosing the shorter interval. -/
theorem even_length_first_threshold_floor {input : List Bool} {k : Nat}
    (canonical : Canonical input) (length : input.length = 2 * k + 6) :
    let t := 2 ^ (k + 2)
    (Research.FactorThreshold.recover (fun N j => (threshold N j).1) input).2.head? = some t ∧
      2 ^ k ≤ (threshold (decode input) t).2 := by
  dsimp only
  have queryCount : Research.FactorThreshold.queryCount input = k + 3 := by
    unfold Research.FactorThreshold.queryCount
    omega
  refine ⟨?_, ?_⟩
  · simp [Research.FactorThreshold.recover, queryCount, Research.Hilo.search]
  · let m := 2 ^ k
    have positive : 0 < m := Nat.two_pow_pos k
    have tEq : 2 ^ (k + 2) = 4 * m := by
      simp [m, Nat.pow_add, Nat.mul_comm]
    have numericFloor := canonical_lower_bound canonical
    rw [length, show 2 * k + 6 - 1 = k + k + 5 by omega,
      Nat.pow_add 2 (k + k) 5, Nat.pow_add 2 k k] at numericFloor
    have square : (5 * m) * (5 * m) ≤ decode input := by
      calc
        _ = 25 * (m * m) := by grind
        _ ≤ 32 * (m * m) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ decode input := by simpa [m, Nat.mul_comm] using numericFloor
    have root : 5 * m ≤ Nat.sqrt (decode input) := by
      apply Nat.le_of_not_gt
      intro tooSmall
      have oneMore : Nat.sqrt (decode input) + 1 ≤ 5 * m := by omega
      have bound := Nat.mul_le_mul oneMore oneMore
      have cut := Nat.lt_succ_sqrt (decode input)
      change decode input < (Nat.sqrt (decode input) + 1) * (Nat.sqrt (decode input) + 1) at cut
      omega
    rw [threshold_multiplications, tEq, ite_eq_left (by omega)]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

theorem threshold_search_correct {input : List Bool} {p q : Nat}
    (factors : OrderedFactors (decode input) p q) :
    (Research.FactorThreshold.recover (fun N t => (threshold N t).1) input).1 = (p, q) :=
  Research.FactorThreshold.recover_correct _ factors (threshold_correct factors)

end Research.IntervalGCD

#print axioms Research.IntervalGCD.modularProduct_exact
#print axioms Research.IntervalGCD.product_append
#print axioms Research.IntervalGCD.blocked_width_lt_of_cap
#print axioms Research.IntervalGCD.intervalTest_correct
#print axioms Research.IntervalGCD.recover_correct
#print axioms Research.IntervalGCD.threshold_search_correct
#print axioms Research.IntervalGCD.threshold_multiplications
#print axioms Research.IntervalGCD.threshold_at_most_half
#print axioms Research.IntervalGCD.even_length_first_threshold_floor
