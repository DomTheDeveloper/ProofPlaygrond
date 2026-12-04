import Research.IntervalCompression
import Research.PrimeBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Exact exponent reduction after a saturated power GCD

Author: Dom the Developer

The public inputs are N, a base, and a factored exponent whose power is 1
at both primes. Test one prime deletion at a time. Keep a prime when both
local congruences fail, delete it when both survive, and return a factor
when they disagree. Exhaustion is exactly equality of the two local orders.
-/

namespace Research.PowerGCDRecovery

open RSAMap.MachineModel
open Research.IntervalCompression

structure Result where
  factor : Option Nat
  probes : Nat
  deriving Repr

/-- The remaining exponent is the product of the kept and pending lists. -/
def sweep (N : Nat) (query : Nat → Nat) (kept : List Nat) : List Nat → Result
  | [] => ⟨none, 0⟩
  | r :: tail =>
    let g := query (kept.prod * tail.prod)
    let result :=
      if g = N then sweep N query kept tail
      else if g = 1 then sweep N query (r :: kept) tail
      else ⟨some g, 0⟩
    { result with probes := result.probes + 1 }

/-- Bound the charged GCD and modular-power calls by the input list length. -/
theorem sweep_probe_bound (N : Nat) (query : Nat → Nat) (kept pending : List Nat) :
    (sweep N query kept pending).probes ≤ pending.length := by
  induction pending generalizing kept with
  | nil => simp [sweep]
  | cons r tail ih =>
    unfold sweep
    dsimp only
    split
    · exact Nat.succ_le_succ (ih kept)
    · split
      · exact Nat.succ_le_succ (ih (r :: kept))
      · change 1 ≤ tail.length + 1
        omega

/-- A kept prime cannot be deleted while preserving the stated order. -/
private def Necessary (order : Nat) (kept : List Nat) (exponent : Nat) : Prop :=
  ∀ r ∈ kept, ∀ candidate, exponent = r * candidate → ¬ order ∣ candidate

private theorem inherit_necessary {order exponent removed : Nat} {kept : List Nat}
    (old : Necessary order kept (removed * exponent)) : Necessary order kept exponent := by
  intro r mem candidate equal divides
  apply old r mem (removed * candidate)
  · rw [equal, Nat.mul_left_comm]
  · exact Nat.dvd_trans divides (Nat.dvd_mul_left _ _)

private theorem insert_necessary {order r exponent : Nat} {kept : List Nat}
    (positive : 0 < r) (old : Necessary order kept (r * exponent))
    (rejects : ¬ order ∣ exponent) : Necessary order (r :: kept) (r * exponent) := by
  intro test mem candidate equal
  rcases List.mem_cons.mp mem with same | earlier
  · subst test
    rw [← Nat.eq_of_mul_eq_mul_left positive equal]
    exact rejects
  · exact old test earlier candidate equal

private theorem prime_of_list_product {r : Nat} (prime : Nat.Prime r)
    (values : List Nat) (allPrime : ∀ a ∈ values, Nat.Prime a)
    (divides : r ∣ values.prod) : r ∈ values := by
  induction values with
  | nil =>
    have one := Nat.dvd_one.mp divides
    exact (prime.ne_one one).elim
  | cons a rest ih =>
    rw [List.prod_cons, prime.dvd_mul] at divides
    rcases divides with first | other
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq prime (allPrime a (List.mem_cons_self))).mp first))
    · exact List.mem_cons.mpr (Or.inr (ih
        (fun b hb => allPrime b (List.mem_cons_of_mem _ hb)) other))

private theorem order_eq_minimal_product {order : Nat} {kept : List Nat}
    (allPrime : ∀ r ∈ kept, Nat.Prime r) (divides : order ∣ kept.prod)
    (everyNecessary : Necessary order kept kept.prod) : order = kept.prod := by
  obtain ⟨k, eq⟩ := divides
  by_cases one : k = 1
  · simpa [one] using eq.symm
  let r := k.minFac
  have prime : Nat.Prime r := Nat.minFac_prime one
  obtain ⟨other, split⟩ := Nat.minFac_dvd k
  have both : kept.prod = r * (order * other) := by
    rw [eq, split]
    dsimp [r]
    ac_rfl
  have appears := prime_of_list_product prime kept allPrime ⟨order * other, both⟩
  exact (everyNecessary r appears (order * other) both (Nat.dvd_mul_right _ _)).elim

private def Outcome (p q rp rq : Nat) : Option Nat → Prop
  | none => rp = rq
  | some d => rp ≠ rq ∧ (d = p ∨ d = q)

private theorem sweep_spec {N p q rp rq : Nat} (factors : OrderedFactors N p q)
    (query : Nat → Nat)
    (model : ∀ e, query e =
      (if rp ∣ e then p else 1) * (if rq ∣ e then q else 1))
    (kept pending : List Nat)
    (keptPrime : ∀ r ∈ kept, Nat.Prime r) (pendingPrime : ∀ r ∈ pending, Nat.Prime r)
    (commonP : rp ∣ kept.prod * pending.prod) (commonQ : rq ∣ kept.prod * pending.prod)
    (needP : Necessary rp kept (kept.prod * pending.prod))
    (needQ : Necessary rq kept (kept.prod * pending.prod)) :
    Outcome p q rp rq (sweep N query kept pending).factor := by
  have pTwo := factors.1.1
  have qTwo := factors.2.1.1
  have pBelow : p < N := by
    calc
      p = p * 1 := (Nat.mul_one p).symm
      _ < p * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = N := factors.2.2.2
  have qBelow : q < N := Nat.lt_trans factors.2.2.1 pBelow
  induction pending generalizing kept with
  | nil =>
    have hp := order_eq_minimal_product keptPrime (by simpa using commonP) (by simpa using needP)
    have hq := order_eq_minimal_product keptPrime (by simpa using commonQ) (by simpa using needQ)
    exact hp.trans hq.symm
  | cons r tail ih =>
    let trial := kept.prod * tail.prod
    have old : kept.prod * (r :: tail).prod = r * trial := by
      simp only [trial, List.prod_cons, Nat.mul_left_comm]
    have retained : (r :: kept).prod * tail.prod = r * trial := by
      simp only [trial, List.prod_cons, Nat.mul_assoc]
    have primeR := pendingPrime r List.mem_cons_self
    have tailPrime : ∀ a ∈ tail, Nat.Prime a :=
      fun a h => pendingPrime a (List.mem_cons_of_mem _ h)
    have retainedPrime : ∀ a ∈ r :: kept, Nat.Prime a := by
      intro a mem
      rcases List.mem_cons.mp mem with rfl | inKept
      · exact primeR
      · exact keptPrime a inKept
    by_cases pHit : rp ∣ trial
    · by_cases qHit : rq ∣ trial
      · have both : query trial = N := by simpa [model, pHit, qHit] using factors.2.2.2
        have next := ih kept keptPrime tailPrime pHit qHit
          (inherit_necessary (old ▸ needP)) (inherit_necessary (old ▸ needQ))
        simpa [sweep, ← show trial = kept.prod * tail.prod from rfl, both] using next
      · have first : query trial = p := by simp [model, pHit, qHit]
        have unequal : rp ≠ rq := by intro eq; exact qHit (eq ▸ pHit)
        simp only [sweep, ← show trial = kept.prod * tail.prod from rfl, first,
          ite_eq_right (Nat.ne_of_lt pBelow), ite_eq_right (show p ≠ 1 by omega)]
        exact ⟨unequal, Or.inl rfl⟩
    · by_cases qHit : rq ∣ trial
      · have second : query trial = q := by simp [model, pHit, qHit]
        have unequal : rp ≠ rq := by intro eq; exact pHit (eq.symm ▸ qHit)
        simp only [sweep, ← show trial = kept.prod * tail.prod from rfl, second,
          ite_eq_right (Nat.ne_of_lt qBelow), ite_eq_right (show q ≠ 1 by omega)]
        exact ⟨unequal, Or.inr rfl⟩
      · have neither : query trial = 1 := by simp [model, pHit, qHit]
        have Nlarge : 1 < N := by omega
        have keepP := insert_necessary primeR.pos (old ▸ needP) pHit
        have keepQ := insert_necessary primeR.pos (old ▸ needQ) qHit
        have next := ih (r :: kept) retainedPrime tailPrime
          (retained.symm ▸ old ▸ commonP) (retained.symm ▸ old ▸ commonQ)
          (retained.symm ▸ keepP) (retained.symm ▸ keepQ)
        simpa [sweep, ← show trial = kept.prod * tail.prod from rfl,
          neither, Nat.ne_of_lt Nlarge] using next

/-- Nat.powMod evaluates by binary modular powering. The addition handles
the zero-residue case without truncated natural subtraction. -/
def probeValue (N base exponent : Nat) : Nat :=
  Nat.powMod base exponent N + N - 1

def powerGCD (N base exponent : Nat) : Nat :=
  Nat.gcd N (probeValue N base exponent)

private theorem mod_pow_cast {N r : Nat} (divides : r ∣ N) (base exponent : Nat) :
    (Nat.powMod base exponent N : ZMod r) = (base : ZMod r) ^ exponent := by
  rw [Nat.powMod_def, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ divides]

theorem dvd_probeValue_iff {N r : Nat} (positive : 0 < N) (divides : r ∣ N)
    (base exponent : Nat) :
    r ∣ probeValue N base exponent ↔ orderOf (base : ZMod r) ∣ exponent := by
  rw [← ZMod.natCast_eq_zero_iff, orderOf_dvd_iff_pow_eq_one]
  unfold probeValue
  rw [Nat.cast_sub (by omega), Nat.cast_add, mod_pow_cast divides, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff N r).mpr divides, add_zero, sub_eq_zero]

theorem powerGCD_exact {N p q : Nat} (factors : OrderedFactors N p q) (base exponent : Nat) :
    powerGCD N base exponent =
      (if orderOf (base : ZMod p) ∣ exponent then p else 1) *
      (if orderOf (base : ZMod q) ∣ exponent then q else 1) := by
  have positive : 0 < N := by
    rw [← factors.2.2.2]
    exact Nat.mul_pos (by have := factors.1.1; omega) (by have := factors.2.1.1; omega)
  have pDiv : p ∣ N := factors.2.2.2 ▸ Nat.dvd_mul_right p q
  have qDiv : q ∣ N := factors.2.2.2 ▸ Nat.dvd_mul_left q p
  unfold powerGCD
  rw [← gcd_prime_mask factors]
  simp only [dvd_probeValue_iff positive pDiv, dvd_probeValue_iff positive qDiv]

def refineSaturated (N base : Nat) (exponentPrimes : List Nat) : Result :=
  sweep N (powerGCD N base) [] exponentPrimes

theorem refineSaturated_probe_bound (N base : Nat) (exponentPrimes : List Nat) :
    (refineSaturated N base exponentPrimes).probes ≤ exponentPrimes.length :=
  sweep_probe_bound N (powerGCD N base) [] exponentPrimes

/-- The executable input is N, the base and the prime factors of the public
exponent. Local orders occur only in the correctness specification. -/
theorem refineSaturated_correct {N p q : Nat} (factors : OrderedFactors N p q)
    (base : Nat) (exponentPrimes : List Nat) (allPrime : ∀ r ∈ exponentPrimes, Nat.Prime r)
    (commonP : orderOf (base : ZMod p) ∣ exponentPrimes.prod)
    (commonQ : orderOf (base : ZMod q) ∣ exponentPrimes.prod) :
    match (refineSaturated N base exponentPrimes).factor with
    | none => orderOf (base : ZMod p) = orderOf (base : ZMod q)
    | some d => orderOf (base : ZMod p) ≠ orderOf (base : ZMod q) ∧ (d = p ∨ d = q) := by
  have empty (order : Nat) : Necessary order [] (([] : List Nat).prod * exponentPrimes.prod) := by
    intro _ mem
    cases mem
  have spec := sweep_spec factors (powerGCD N base) (powerGCD_exact factors base)
    [] exponentPrimes (by simp) allPrime (by simpa using commonP) (by simpa using commonQ)
    (empty _) (empty _)
  exact spec

/-- Standard initial power GCD followed by the exponent-deletion scan on saturation. -/
def search (N base : Nat) (exponentPrimes : List Nat) : Result :=
  let initial := powerGCD N base exponentPrimes.prod
  if initial = N then
    let result := refineSaturated N base exponentPrimes
    { result with probes := result.probes + 1 }
  else if initial = 1 then ⟨none, 1⟩
  else ⟨some initial, 1⟩

theorem search_probe_bound (N base : Nat) (exponentPrimes : List Nat) :
    (search N base exponentPrimes).probes ≤ exponentPrimes.length + 1 := by
  unfold search
  dsimp only
  split
  · exact Nat.succ_le_succ (refineSaturated_probe_bound N base exponentPrimes)
  · split <;> exact Nat.succ_le_succ (Nat.zero_le _)

theorem search_correct {N p q : Nat} (factors : OrderedFactors N p q)
    (base : Nat) (exponentPrimes : List Nat) (allPrime : ∀ r ∈ exponentPrimes, Nat.Prime r) :
    let rp := orderOf (base : ZMod p)
    let rq := orderOf (base : ZMod q)
    let E := exponentPrimes.prod
    match (search N base exponentPrimes).factor with
    | none => (¬ rp ∣ E ∧ ¬ rq ∣ E) ∨ (rp ∣ E ∧ rq ∣ E ∧ rp = rq)
    | some d => d = p ∨ d = q := by
  dsimp only
  obtain ⟨qOne, qLtP, pBelow⟩ := interval_summary_values_distinct factors
  have qBelow := Nat.lt_trans qLtP pBelow
  have Nlarge : 1 < N := by omega
  have formula := powerGCD_exact factors base exponentPrimes.prod
  by_cases pHit : orderOf (base : ZMod p) ∣ exponentPrimes.prod
  · by_cases qHit : orderOf (base : ZMod q) ∣ exponentPrimes.prod
    · have initial : powerGCD N base exponentPrimes.prod = N := by
        simp [pHit, qHit, factors.2.2.2] at formula
        exact formula
      have post := refineSaturated_correct factors base exponentPrimes allPrime pHit qHit
      simp [search, initial]
      cases h : (refineSaturated N base exponentPrimes).factor with
      | none =>
        rw [h] at post
        exact Or.inr ⟨pHit, qHit, post⟩
      | some d =>
        rw [h] at post
        exact post.2
    · have initial : powerGCD N base exponentPrimes.prod = p := by
        simpa only [ite_eq_left pHit, ite_eq_right qHit, Nat.mul_one] using formula
      simp [search, initial, Nat.ne_of_lt pBelow, show p ≠ 1 by omega]
  · by_cases qHit : orderOf (base : ZMod q) ∣ exponentPrimes.prod
    · have initial : powerGCD N base exponentPrimes.prod = q := by
        simpa only [ite_eq_right pHit, ite_eq_left qHit, Nat.one_mul] using formula
      simp [search, initial, Nat.ne_of_lt qBelow, show q ≠ 1 by omega]
    · have initial : powerGCD N base exponentPrimes.prod = 1 := by
        simpa only [ite_eq_right pHit, ite_eq_right qHit, Nat.one_mul] using formula
      simp [search, initial, Nat.ne_of_lt Nlarge, pHit, qHit]

/-- Return both factors in descending order after a successful probe. -/
def recoverPair (N base : Nat) (exponentPrimes : List Nat) : Option (Nat × Nat) :=
  (search N base exponentPrimes).factor.map (fun d => (max d (N / d), min d (N / d)))

theorem recoverPair_correct {N p q base d : Nat} (factors : OrderedFactors N p q)
    (exponentPrimes : List Nat) (allPrime : ∀ r ∈ exponentPrimes, Nat.Prime r)
    (found : (search N base exponentPrimes).factor = some d) :
    recoverPair N base exponentPrimes = some (p, q) := by
  have classified := search_correct factors base exponentPrimes allPrime
  dsimp only at classified
  rw [found] at classified
  have ordered := Nat.le_of_lt factors.2.2.1
  have quotientP : N / p = q := by
    rw [← factors.2.2.2, Nat.mul_comm p q]
    exact Nat.mul_div_cancel q (by have := factors.1.1; omega)
  have quotientQ : N / q = p := by
    rw [← factors.2.2.2]
    exact Nat.mul_div_cancel p (by have := factors.2.1.1; omega)
  unfold recoverPair
  rw [found]
  rcases classified with rfl | rfl
  · simp [quotientP, Nat.max_eq_left ordered, Nat.min_eq_right ordered]
  · simp [quotientQ, Nat.max_eq_right ordered, Nat.min_eq_left ordered]

/-- A successful public-input search supplies the earlier interval evaluator. -/
theorem recovered_interval_summary {N p q base d : Nat} (factors : OrderedFactors N p q)
    (exponentPrimes : List Nat) (allPrime : ∀ r ∈ exponentPrimes, Nat.Prime r)
    (found : (search N base exponentPrimes).factor = some d) (lo width : Nat) :
    (recoverPair N base exponentPrimes).map (fun (larger, smaller) =>
      fromFactors larger smaller lo width) = some (Research.IntervalGCD.intervalGCD N lo width) := by
  rw [recoverPair_correct factors exponentPrimes allPrime found]
  simp only [Option.map_some, fromFactors_exact factors]

end Research.PowerGCDRecovery

#print axioms Research.PowerGCDRecovery.sweep_probe_bound
#print axioms Research.PowerGCDRecovery.dvd_probeValue_iff
#print axioms Research.PowerGCDRecovery.powerGCD_exact
#print axioms Research.PowerGCDRecovery.refineSaturated_correct
#print axioms Research.PowerGCDRecovery.refineSaturated_probe_bound
#print axioms Research.PowerGCDRecovery.search_probe_bound
#print axioms Research.PowerGCDRecovery.search_correct
#print axioms Research.PowerGCDRecovery.recoverPair_correct
#print axioms Research.PowerGCDRecovery.recovered_interval_summary
