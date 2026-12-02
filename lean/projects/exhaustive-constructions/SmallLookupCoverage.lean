import SmallLookupExamples

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# Semantic coverage of the optimal bounded lookup tables

Byline: Dom the Developer

The finite tables are connected to the ordinary divisor definition of prime.
Coverage is proved in Lean; it is not assumed from the external generator.
The resulting lookup remains a finite precomputed table, not a uniform
efficient factoring algorithm.
-/

namespace SmallLookupCoverage

open SmallLookupExamples

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem primeCheck_iff (p : Nat) : primeCheck p = true ↔ IsPrime p := by
  constructor
  · intro h
    have hp : 2 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hall := (Bool.and_eq_true_iff.mp h).2
    refine ⟨by omega, ?_⟩
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdp : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases he : d = p
    · exact Or.inr he
    · have hdmem : d ∈ List.range p := List.mem_range.mpr (by omega)
      have hcheck := of_decide_eq_true ((List.all_eq_true.mp hall) d hdmem)
      have hmod := Nat.mod_eq_zero_of_dvd hd
      exact Or.inl (by omega)
  · intro hp
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact decide_eq_true (by have := hp.1; omega)
    · apply List.all_eq_true.mpr
      intro d hd
      apply decide_eq_true
      have hdp : d < p := List.mem_range.mp hd
      by_cases hsmall : d ≤ 1
      · exact Or.inl hsmall
      · right
        intro hz
        rcases hp.2 d (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega

def primesBelow (B : Nat) : List Nat := (List.range B).filter primeCheck

def generatedTable (B : Nat) : List (Nat × (Nat × Nat)) :=
  (primesBelow B).flatMap fun p =>
    (((primesBelow B).filter (fun q => decide (p ≤ q ∧ p * q < B))).map
      (fun q => (p * q, (p, q))))

theorem prime_mem_below (p B : Nat) (hp : IsPrime p) (hb : p < B) :
    p ∈ primesBelow B := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr hb, (primeCheck_iff p).2 hp⟩

theorem factors_below_bound (p q B : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hb : p * q < B) : p < B ∧ q < B := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hq1 : 1 ≤ q := by have := hq.1; omega
  have hpN : p ≤ p * q := by simpa using Nat.mul_le_mul_left p hq1
  have hqN : q ≤ p * q := by simpa using Nat.mul_le_mul_right q hp1
  omega

theorem generatedTable_complete (p q B : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < B) :
    (p * q, (p, q)) ∈ generatedTable B := by
  have hbounds := factors_below_bound p q B hp hq hb
  apply List.mem_flatMap.mpr
  refine ⟨p, prime_mem_below p B hp hbounds.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨q, ?_, rfl⟩
  apply List.mem_filter.mpr
  exact ⟨prime_mem_below q B hq hbounds.2, decide_eq_true ⟨hord, hb⟩⟩

theorem sampleCheck_iff (N p q : Nat) : sampleCheck (N, (p, q)) = true ↔
    IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N := by
  simp [sampleCheck, Bool.and_eq_true, primeCheck_iff, and_assoc]

theorem samples_exact_of_checks
    (B : Nat) (samples : List (Nat × (Nat × Nat)))
    (hfactors : samples.all sampleCheck = true)
    (hbound : samples.all (fun s => decide (s.1 < B)) = true)
    (hcoverage : (generatedTable B).all (fun s => decide (s ∈ samples)) = true)
    (N p q : Nat) :
    (N, (p, q)) ∈ samples ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < B := by
  constructor
  · intro hm
    have hf := (sampleCheck_iff N p q).1 ((List.all_eq_true.mp hfactors) _ hm)
    have hb := of_decide_eq_true ((List.all_eq_true.mp hbound) _ hm)
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hb⟩
  · rintro ⟨hp, hq, hord, hprod, hB⟩
    have hg := generatedTable_complete p q B hp hq hord (by omega)
    have hm := of_decide_eq_true ((List.all_eq_true.mp hcoverage) _ hg)
    simpa [hprod] using hm

theorem bound3 : samples3.all (fun s => decide (s.1 < 2 ^ 3)) = true := by decide

theorem coverage3 :
    (generatedTable (2 ^ 3)).all (fun s => decide (s ∈ samples3)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples3_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples3 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 3 :=
  samples_exact_of_checks (2 ^ 3) samples3
    verifiedFactorChecks3 bound3 coverage3 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product3 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 3) :
    SmallLookup.eval tree3 (p * q) = (p, q) := by
  have hm := (samples3_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct3) _ hm)

#print axioms samples3_iff
#print axioms eval_prime_product3

theorem bound4 : samples4.all (fun s => decide (s.1 < 2 ^ 4)) = true := by decide

theorem coverage4 :
    (generatedTable (2 ^ 4)).all (fun s => decide (s ∈ samples4)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples4_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples4 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 4 :=
  samples_exact_of_checks (2 ^ 4) samples4
    verifiedFactorChecks4 bound4 coverage4 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product4 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 4) :
    SmallLookup.eval tree4 (p * q) = (p, q) := by
  have hm := (samples4_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct4) _ hm)

#print axioms samples4_iff
#print axioms eval_prime_product4

theorem bound5 : samples5.all (fun s => decide (s.1 < 2 ^ 5)) = true := by decide

theorem coverage5 :
    (generatedTable (2 ^ 5)).all (fun s => decide (s ∈ samples5)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples5_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples5 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 5 :=
  samples_exact_of_checks (2 ^ 5) samples5
    verifiedFactorChecks5 bound5 coverage5 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product5 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 5) :
    SmallLookup.eval tree5 (p * q) = (p, q) := by
  have hm := (samples5_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct5) _ hm)

#print axioms samples5_iff
#print axioms eval_prime_product5

theorem bound6 : samples6.all (fun s => decide (s.1 < 2 ^ 6)) = true := by decide

theorem coverage6 :
    (generatedTable (2 ^ 6)).all (fun s => decide (s ∈ samples6)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples6_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples6 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 6 :=
  samples_exact_of_checks (2 ^ 6) samples6
    verifiedFactorChecks6 bound6 coverage6 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product6 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 6) :
    SmallLookup.eval tree6 (p * q) = (p, q) := by
  have hm := (samples6_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct6) _ hm)

#print axioms samples6_iff
#print axioms eval_prime_product6

theorem bound7 : samples7.all (fun s => decide (s.1 < 2 ^ 7)) = true := by decide

theorem coverage7 :
    (generatedTable (2 ^ 7)).all (fun s => decide (s ∈ samples7)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples7_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples7 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 7 :=
  samples_exact_of_checks (2 ^ 7) samples7
    verifiedFactorChecks7 bound7 coverage7 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product7 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 7) :
    SmallLookup.eval tree7 (p * q) = (p, q) := by
  have hm := (samples7_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct7) _ hm)

#print axioms samples7_iff
#print axioms eval_prime_product7

theorem bound8 : samples8.all (fun s => decide (s.1 < 2 ^ 8)) = true := by decide

theorem coverage8 :
    (generatedTable (2 ^ 8)).all (fun s => decide (s ∈ samples8)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples8_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples8 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 8 :=
  samples_exact_of_checks (2 ^ 8) samples8
    verifiedFactorChecks8 bound8 coverage8 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product8 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 8) :
    SmallLookup.eval tree8 (p * q) = (p, q) := by
  have hm := (samples8_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct8) _ hm)

#print axioms samples8_iff
#print axioms eval_prime_product8

end SmallLookupCoverage
