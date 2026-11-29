module

public import PowerProducts.General

@[expose] public section

namespace OeisA343881

/-- The distinct-prime product in the original OEIS prediction. -/
def primeRadical (k : ℕ) : ℕ := ∏ q ∈ k.primeFactors, q

private theorem radical_valuation {k q : ℕ} (hq : q ∈ k.primeFactors) :
    (primeRadical k).factorization q = 1 := by
  have H := Nat.factorization_prod (S := k.primeFactors) (g := id)
    (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)
  change (k.primeFactors.prod id).factorization q = 1
  rw [H, Finset.sum_apply']
  rw [Finset.sum_eq_single q]
  · simpa using (Nat.prime_of_mem_primeFactors hq).factorization_self
  · intro r hr hrq
    change r.factorization q = 0
    simp [(Nat.prime_of_mem_primeFactors hr).factorization, hrq]
  · exact fun h => (h hq).elim

/-- At every prime covered by the general bound, the old formula succeeds precisely
when every positive prime exponent of the input is the same. -/
theorem original_formula_iff {k p : ℕ} (hk : 1 < k) (hp : p.Prime)
    (hsize : max (exponentGCD k + 1) ((Nat.log 2 (eventualValue k)) ^ 2) < p) :
    IsTValue p k (k * primeRadical k) ↔
      ∀ q ∈ k.primeFactors, k.factorization q = exponentGCD k := by
  have H := eventual_minimum hk hp hsize
  have hM : eventualValue k = k * primitiveBase k := by
    rw [eventualValue, pow_succ, primitiveBase_pow hk]
  constructor
  · intro h q hq
    have heq := H.unique h
    rw [hM] at heq
    have hbase := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) heq
    have hf := congrArg (fun n : ℕ => n.factorization q) (primitiveBase_pow hk)
    simpa [Nat.factorization_pow, hbase, radical_valuation hq] using hf.symm
  · intro h
    have heq : primitiveBase k = primeRadical k := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [h q hq, Nat.div_self (exponentGCD_pos hk), pow_one]
    rwa [hM, heq] at H

end OeisA343881
