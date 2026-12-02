import Std

/-! Exact threshold search. By Dom the Developer.
These theorems count oracle calls; no efficient factoring oracle is assumed. -/

namespace PrimeGraph.OracleSearch

def bisect (answer : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      if answer mid then bisect answer fuel lo mid
      else bisect answer fuel (mid + 1) hi

def ThresholdCorrect (answer : Nat → Bool) (target : Nat) : Prop :=
  ∀ t, answer t = decide (target ≤ t)

theorem bisect_correct (answer : Nat → Bool) (target fuel lo hi : Nat)
    (hanswer : ThresholdCorrect answer target)
    (hlo : lo ≤ target) (hhi : target ≤ hi)
    (hwidth : hi - lo < 2 ^ fuel) :
    bisect answer fuel lo hi = target := by
  induction fuel generalizing lo hi with
  | zero =>
      simp only [Nat.pow_zero] at hwidth
      simp only [bisect]
      omega
  | succ fuel ih =>
      simp only [bisect]
      rw [hanswer]
      split
      · rename_i h
        have hmid : target ≤ (lo + hi) / 2 := by simpa using h
        apply ih lo ((lo + hi) / 2) hlo hmid
        rw [Nat.pow_succ] at hwidth
        omega
      · rename_i h
        have hmid : ¬target ≤ (lo + hi) / 2 := by simpa using h
        apply ih ((lo + hi) / 2 + 1) hi (by omega) hhi
        rw [Nat.pow_succ] at hwidth
        omega

def queryCount (answer : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      1 + if answer mid then queryCount answer fuel lo mid
          else queryCount answer fuel (mid + 1) hi

theorem queryCount_eq_fuel (answer : Nat → Bool) (fuel lo hi : Nat) :
    queryCount answer fuel lo hi = fuel := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
      simp only [queryCount]
      split <;> simp [ih, Nat.add_comm]

theorem threshold_recovery (answer : Nat → Bool) (target N n : Nat)
    (hanswer : ThresholdCorrect answer target)
    (htarget : target ≤ N) (hbits : N < 2 ^ n) :
    bisect answer n 0 N = target ∧ queryCount answer n 0 N = n := by
  constructor
  · apply bisect_correct answer target n 0 N hanswer (Nat.zero_le target) htarget
    simpa using hbits
  · exact queryCount_eq_fuel answer n 0 N

end PrimeGraph.OracleSearch
