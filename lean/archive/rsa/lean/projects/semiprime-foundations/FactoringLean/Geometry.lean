import FactoringLean.Checks
import Mathlib.Tactic.NormNum.Prime

namespace FactoringLean.Geometry

/-- One-based prime indices i>j. The row for i begins after the previous triangular block. -/
def rank (i j : ℕ) : ℕ := (i-1).choose 2+j

theorem rows_adjacent (n : ℕ) : rank (n+2) (n+1)+1 = rank (n+3) 1 := by
  simp [rank,Nat.choose_succ_succ,add_comm,add_left_comm,add_assoc]

theorem example_index : rank 6 4=14 := by decide

/-- Ordering the factors makes the point unique. -/
theorem ordered_unique {p q u v : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (hu : u.Prime) (hv : v.Prime) (hqp : q<p) (hvu : v<u) (h : p*q=u*v) :
    p=u ∧ q=v := by
  have hd : p ∣ u*v := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with d|d
  · have he := (Nat.prime_dvd_prime_iff_eq hp hu).mp d
    subst u
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · have he := (Nat.prime_dvd_prime_iff_eq hp hv).mp d
    subst v
    rw [Nat.mul_comm u p] at h
    have hqu := Nat.eq_of_mul_eq_mul_left hp.pos h
    omega

theorem probe_count_667 : (Search.publicSearch 667).probes.length=5 ∧
    ¬23 ∣ (Search.publicSearch 667).probes.length := by rw [Examples.dyadicTrace]; decide

/-- Standard integer recurrence for the regular continued fraction of a square root.
The triple records (m, denominator, partial quotient). -/
structure Quotient where
  m : ℕ
  denominator : ℕ
  partialQuotient : ℕ
  deriving DecidableEq

def cfStep (N : ℕ) (z : Quotient) : Quotient :=
  let m := z.denominator*z.partialQuotient-z.m
  let d := (N-m^2)/z.denominator
  ⟨m,d,(N.sqrt+m)/d⟩

def completeQuotient (N : ℕ) : ℕ → Quotient
  | 0 => ⟨0,1,N.sqrt⟩
  | j+1 => cfStep N (completeQuotient N j)

/-- A balanced counterexample to the proposed universal central-denominator rule. -/
theorem cf2501 (j : ℕ) : completeQuotient 2501 (j+1)=⟨50,1,100⟩ := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    change cfStep 2501 (completeQuotient 2501 (j+1))=_
    rw [ih]
    decide +kernel

theorem cf2501_input : (2501:ℕ)=61*41 ∧ Nat.Prime 61 ∧ Nat.Prime 41 ∧ 41<61 ∧ 61<2*41 := by
  norm_num

end FactoringLean.Geometry
