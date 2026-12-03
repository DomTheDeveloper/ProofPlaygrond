import Obstruction
import CRTWitness

/-! Arbitrarily large, square-precheck-resistant semiprimes where every local sign
choice has a small probability of splitting at every stage budget up to T. -/

namespace Antiprime.HardFamily

private theorem square_misses {p q : ℕ} (hp : p ≡ 1 [MOD 6]) (hq : q ≡ 1 [MOD 6]) :
    ¬∃ x : ℕ, x^2=p*q+1 := by
  rintro ⟨x,hx⟩
  have six : p*q+1 ≡ 2 [MOD 6] := (hp.mul hq).add_right 1
  have three : x^2 ≡ 2 [MOD 3] := hx ▸ six.of_dvd (by decide : 3 ∣ 6)
  change x^2 % 3 = 2 at three
  rw [Nat.pow_mod] at three
  have hmod : x%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases x%3 <;> norm_num at three

private theorem plus_one_eq_zero {x r : ℕ} (hr : 0<r) (h : x ≡ r-1 [MOD r]) :
    x+1 ≡ 0 [MOD r] := by
  have h' := h.add_right 1
  rw [show r-1+1=r by omega] at h'
  exact h'.trans Nat.modulus_modEq_zero

/-- For each stage cutoff and each size cutoff there is a pair of odd, non-twin
primes where every sign pair and every L ≤ T gives strict probability < 2/T.
The public square precheck also fails on every such input. -/
theorem all_signs_arbitrarily_large (T cut : ℕ) (hT : 0<T) :
    ∃ p q : ℕ, cut<p ∧ p+2<q ∧ p.Prime ∧ q.Prime ∧
    p ≡ 1 [MOD 6] ∧ q ≡ 1 [MOD 6] ∧ (¬∃ x : ℕ, x^2=p*q+1) ∧
    ∀ (m n L e : ℕ), (m+1=p ∨ m=p+1) → (n+1=q ∨ n=q+1) → L≤T →
      BudgetThreshold.rate e (m/m.gcd n) (n/m.gcd n) (Budget.coveredLcm L) < 2/(T:ℚ) := by
  let r : Fin 4 → ℕ := fun i => Nat.nth Nat.Prime (T+4+i.val)
  have pr (i : Fin 4) : (r i).Prime := Nat.prime_nth_prime _
  have hinj : Function.Injective r := by
    intro i j hij
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
    exact Fin.ext (by omega)
  have large (i : Fin 4) : max T 3 < r i := by
    have h := Nat.add_two_le_nth_prime (T+4+i.val)
    dsimp [r]
    omega
  have three (i : Fin 4) : 3 < r i := (le_max_right T 3).trans_lt (large _)
  have big (i : Fin 4) : T < r i := (le_max_left T 3).trans_lt (large _)
  obtain ⟨p,q,hcut,hgap,hp,hq,p6,q6,p0,p1,p2,p3,q0,q1,q2,q3⟩ :=
    CRTWitness.four_sign_classes r hinj pr three cut
  refine ⟨p,q,hcut,hgap,hp,hq,p6,q6,square_misses p6 q6,?_⟩
  intro m n L e hm hn hL
  have lm := Obstruction.foreign_for_shifts (pr 0) (pr 1) (big 0) (big 1)
    (three 0) (three 1) p0 (plus_one_eq_zero (pr 1).pos p1) q0 q1 hm hn
  have rn := Obstruction.foreign_for_shifts (pr 2) (pr 3) (big 2) (big 3)
    (three 2) (three 3) q2 (plus_one_eq_zero (pr 3).pos q3) p2 p3 hn hm
  have hpp := hp.two_le
  have hqq := hq.two_le
  exact Obstruction.rate_of_foreign_primes e hT hL (by omega) (by omega) lm rn

end Antiprime.HardFamily
