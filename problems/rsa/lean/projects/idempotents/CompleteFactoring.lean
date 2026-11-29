import IdempotentFactoring
import PrimePowerDecoder

namespace IdempotentFactoring

theorem prime_power_of_small_support (n : ℕ) :
    1 < n → n.primeFactors.card < 2 →
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p^e = n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he => exact fun _ _ => ⟨p,e,hp,he,rfl⟩
  | coprime a b ha hb hab _ _ =>
    intro _ hsmall
    rw [hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors] at hsmall
    have h1 := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ha)
    have h2 := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hb)
    omega

def splitDivisor (ask : ℕ → ℕ → Bool) (n : ℕ) : ℕ :=
  n.gcd (isolate (ask n) (n.log2+1) 1 ((n+1)/2))

/-- The predicate is supplied explicitly. The reference predicate is executable. -/
def completeFactor (ask : ℕ → ℕ → Bool) (n : ℕ) : List ℕ :=
  if hn : 1 < n then
    if ask n ((n+1)/2) then
      let d := splitDivisor ask n
      if hd : 1 < d ∧ d < n then
        completeFactor ask d ++ completeFactor ask (n/d)
      else []
    else
      let pe := PrimePowerDecoder.decode n
      List.replicate pe.2 pe.1
  else []
termination_by n
decreasing_by
  · exact hd.2
  · exact Nat.div_lt_self (by omega) hd.1

theorem completeFactor_correct (n : ℕ) (hn0 : 0 < n) :
    (completeFactor parity n).prod = n ∧ ∀ p ∈ completeFactor parity n, Nat.Prime p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 1 < n
    · by_cases ht : parity n ((n+1)/2) = true
      · have bound : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
        have hd : 1 < splitDivisor parity n ∧ splitDivisor parity n < n ∧ splitDivisor parity n ∣ n :=
          split_when_multiple hn bound ((top_parity hn).mp ht)
        let d := splitDivisor parity n
        have ds : 1 < d ∧ d < n := ⟨hd.1,hd.2.1⟩
        have p1 := ih d ds.2 (by omega)
        have hdv : d ∣ n := hd.2.2
        have hq : 0 < n/d := Nat.div_pos (by omega) (by omega)
        have p2 := ih (n/d) (Nat.div_lt_self hn0 ds.1) hq
        have output : completeFactor parity n = completeFactor parity d ++ completeFactor parity (n/d) := by
          rw [completeFactor]
          simp [hn,ht,d,hd.1,hd.2.1]
        rw [output]
        constructor
        · rw [List.prod_append,p1.1,p2.1,Nat.mul_div_cancel' hdv]
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact p1.2 p h
          · exact p2.2 p h
      · have hsmall : n.primeFactors.card < 2 := by
          have := (top_parity hn).mpr.mt ht
          omega
        obtain ⟨p,e,hp,he,eq⟩ := prime_power_of_small_support n hn hsmall
        rw [completeFactor]
        simp only [dif_pos hn, ht, Bool.false_eq_true, ↓reduceIte]
        rw [← eq,PrimePowerDecoder.decode_prime_power p e hp he]
        simp [hp,List.prod_replicate]
    · have h1 : n = 1 := by omega
      subst n
      simp [completeFactor]

#print axioms completeFactor_correct

end IdempotentFactoring
