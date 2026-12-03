import Research.IntervalGCD

/-!
# Dyadic interval recovery and charged work

Author: Dom the Developer

Starting at 2, evaluate consecutive half-open dyadic intervals clipped at
the public square-root bound. One nonunit GCD supplies the smaller factor.
The charge for each modular product is its width, as certified by
`IntervalGCD.modularProduct_exact`. GCD calls are counted separately.
-/

namespace Research.DyadicIntervalGCD

open RSAMap.MachineModel
open Research.IntervalGCD

structure Result where
  factor : Option Nat
  multiplications : Nat
  gcdCalls : Nat
  deriving Repr

/-- Exhausted fuel or an empty clipped interval returns no factor. -/
def run (N upper : Nat) : Nat → Nat → Result
  | 0, _ => ⟨none, 0, 0⟩
  | fuel + 1, lo =>
      let width := min lo (upper + 1 - lo)
      if width = 0 then
        ⟨none, 0, 0⟩
      else
        let d := intervalGCD N lo width
        if d = 1 then
          let next := run N upper fuel (lo + width)
          ⟨next.factor, width + next.multiplications, next.gcdCalls + 1⟩
        else
          ⟨some d, width, 1⟩

theorem run_gcdCalls_le (N upper fuel lo : Nat) :
    (run N upper fuel lo).gcdCalls ≤ fuel := by
  induction fuel generalizing lo with
  | zero => simp [run]
  | succ fuel ih =>
      unfold run
      dsimp only
      split
      · exact Nat.zero_le _
      · split
        · have := ih (lo + min lo (upper + 1 - lo))
          change (run N upper fuel (lo + min lo (upper + 1 - lo))).gcdCalls + 1 ≤ fuel + 1
          omega
        · exact Nat.succ_le_succ (Nat.zero_le _)

/-- Successive blocks never charge the same integer twice. -/
theorem run_multiplications_add_le (N upper fuel lo : Nat) (inRange : lo ≤ upper + 1) :
    (run N upper fuel lo).multiplications + lo ≤ upper + 1 := by
  induction fuel generalizing lo with
  | zero => simpa [run] using inRange
  | succ fuel ih =>
      have widthBound : min lo (upper + 1 - lo) ≤ upper + 1 - lo :=
        Nat.min_le_right _ _
      have nextInRange : lo + min lo (upper + 1 - lo) ≤ upper + 1 := by omega
      unfold run
      dsimp only
      split
      · change 0 + lo ≤ upper + 1
        simpa only [Nat.zero_add] using inRange
      · split
        · have := ih (lo + min lo (upper + 1 - lo)) nextInRange
          change min lo (upper + 1 - lo) +
            (run N upper fuel (lo + min lo (upper + 1 - lo))).multiplications + lo ≤ upper + 1
          omega
        · change min lo (upper + 1 - lo) + lo ≤ upper + 1
          omega

private theorem run_spec {N p q upper : Nat} (factors : OrderedFactors N p q)
    (qBelow : q ≤ upper) (pAbove : upper < p) (fuel lo : Nat)
    (loPositive : 0 < lo) (loBelow : lo ≤ q) (fuelEnough : q < lo * 2 ^ fuel) :
    (run N upper fuel lo).factor = some q ∧
      (run N upper fuel lo).multiplications + lo ≤ 2 * q := by
  induction fuel generalizing lo with
  | zero => simp at fuelEnough; omega
  | succ fuel ih =>
      let width := min lo (upper + 1 - lo)
      have widthPositive : 0 < width := by
        dsimp [width]
        omega
      have widthLeLo : width ≤ lo := Nat.min_le_left _ _
      have rightBound : lo + width ≤ upper + 1 := by
        have := Nat.min_le_right lo (upper + 1 - lo)
        dsimp [width]
        omega
      have belowP : lo + width ≤ p := by omega
      change
        (if width = 0 then (⟨none, 0, 0⟩ : Result) else
          if intervalGCD N lo width = 1 then
            let next := run N upper fuel (lo + width)
            ⟨next.factor, width + next.multiplications, next.gcdCalls + 1⟩
          else ⟨some (intervalGCD N lo width), width, 1⟩).factor = some q ∧
        (if width = 0 then (⟨none, 0, 0⟩ : Result) else
          if intervalGCD N lo width = 1 then
            let next := run N upper fuel (lo + width)
            ⟨next.factor, width + next.multiplications, next.gcdCalls + 1⟩
          else ⟨some (intervalGCD N lo width), width, 1⟩).multiplications + lo ≤ 2 * q
      rw [ite_eq_right (Nat.ne_of_gt widthPositive)]
      by_cases one : intervalGCD N lo width = 1
      · rw [ite_eq_left one]
        have nextBelow : lo + width ≤ q := by
          apply Nat.le_of_not_gt
          intro inside
          have equals := intervalGCD_returns_small factors loPositive belowP loBelow inside
          have qTwo := factors.2.1.1
          omega
        have noClip : width = lo := by
          by_cases full : lo ≤ upper + 1 - lo
          · exact Nat.min_eq_left full
          · have clipped : width = upper + 1 - lo := Nat.min_eq_right (by omega)
            omega
        have enoughNext : q < (lo + width) * 2 ^ fuel := by
          rw [noClip, show lo + lo = lo * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
          simpa only [Nat.pow_succ] using fuelEnough
        obtain ⟨found, charge⟩ := ih (lo + width) (by omega) nextBelow enoughNext
        constructor
        · exact found
        · change width + (run N upper fuel (lo + width)).multiplications + lo ≤ 2 * q
          omega
      · rw [ite_eq_right one]
        have equals := (intervalGCD_eq_one_or_small factors loPositive belowP).resolve_left one
        constructor
        · change some (intervalGCD N lo width) = some q
          rw [equals]
        · change width + lo ≤ 2 * q
          omega

/-- The square-root bit length supplies enough rounds using public information. -/
def search (N : Nat) : Result :=
  let upper := Nat.sqrt N
  run N upper upper.log2 2

theorem search_gcdCalls_le (N : Nat) :
    (search N).gcdCalls ≤ (Nat.sqrt N).log2 :=
  run_gcdCalls_le _ _ _ _

theorem search_spec {N p q : Nat} (factors : OrderedFactors N p q) :
    (search N).factor = some q ∧ (search N).multiplications ≤ 2 * q - 2 := by
  obtain ⟨qBelow, pAbove⟩ := root_between factors
  have upperPow := Nat.lt_log2_self (n := Nat.sqrt N)
  have fuelEnough : q < 2 * 2 ^ (Nat.sqrt N).log2 := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ]
    exact Nat.lt_of_le_of_lt qBelow upperPow
  obtain ⟨found, charge⟩ :=
    run_spec factors qBelow pAbove (Nat.sqrt N).log2 2 (by decide) factors.2.1.1 fuelEnough
  refine ⟨found, ?_⟩
  change (run N (Nat.sqrt N) (Nat.sqrt N).log2 2).multiplications ≤ 2 * q - 2
  omega

theorem search_multiplications_le {N p q : Nat} (factors : OrderedFactors N p q) :
    (search N).multiplications ≤ min (Nat.sqrt N - 1) (2 * q - 2) := by
  obtain ⟨qBelow, _⟩ := root_between factors
  have qTwo := factors.2.1.1
  have charged := run_multiplications_add_le N (Nat.sqrt N) (Nat.sqrt N).log2 2 (by omega)
  apply Nat.le_min.mpr
  refine ⟨?_, (search_spec factors).2⟩
  change (run N (Nat.sqrt N) (Nat.sqrt N).log2 2).multiplications ≤ Nat.sqrt N - 1
  omega

/-- The factors follow by a final exact division. -/
def recover (N : Nat) : Option (Nat × Nat) :=
  (search N).factor.map (fun q => (N / q, q))

theorem recover_correct {N p q : Nat} (factors : OrderedFactors N p q) :
    recover N = some (p, q) := by
  rw [recover, (search_spec factors).1]
  have quotient : N / q = p := by
    rw [← factors.2.2.2]
    exact Nat.mul_div_cancel p (by have := factors.2.1.1; omega)
  simp [quotient]

end Research.DyadicIntervalGCD

#print axioms Research.DyadicIntervalGCD.run_gcdCalls_le
#print axioms Research.DyadicIntervalGCD.run_multiplications_add_le
#print axioms Research.DyadicIntervalGCD.search_gcdCalls_le
#print axioms Research.DyadicIntervalGCD.search_spec
#print axioms Research.DyadicIntervalGCD.search_multiplications_le
#print axioms Research.DyadicIntervalGCD.recover_correct
