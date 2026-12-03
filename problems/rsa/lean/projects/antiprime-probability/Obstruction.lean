import BudgetThreshold
import PublicBounds
import Mathlib.NumberTheory.Chebyshev

/-! Large prime divisors specific to each signed local order persist in the residual
orders and give a uniform ceiling on the probability at smaller budgets. -/

namespace Antiprime.Obstruction

/-- A prime dividing the numerator, but not the other order, survives removal of
the common gcd. This holds for every valuation at that prime. -/
theorem dvd_after_gcd {r m n : ℕ} (hr : r.Prime) (hm : r ∣ m) (hn : ¬r ∣ n) :
    r ∣ m / m.gcd n := by
  have hnot : ¬r ∣ m.gcd n := fun h => hn (h.trans (Nat.gcd_dvd_right m n))
  have hprod : r ∣ (m / m.gcd n) * m.gcd n := by
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]
    exact hm
  exact (hr.dvd_mul.mp hprod).resolve_right hnot

theorem not_dvd_budget {L r : ℕ} (hr : r.Prime) (hlt : L < r) :
    ¬r ∣ Budget.coveredLcm L := by
  change ¬r ∣ Nat.lcmUpto L
  intro h
  have hmem := hr.mem_primeFactors h (Nat.lcmUpto_ne_zero L)
  rw [Nat.primeFactors_lcmUpto] at hmem
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_mem_primesLE hmem)

private theorem absent_on_either_shift {r q n : ℕ} (hr : 3 < r)
    (hq : q ≡ 2 [MOD r]) (hn : n+1=q ∨ n=q+1) : ¬r ∣ n := by
  intro hd
  have h0 := hd.modEq_zero_nat
  rcases hn with hn | rfl
  · have h1 : q ≡ 1 [MOD r] := by simpa [←hn] using h0.add_right 1
    have contra := (h1.symm.trans hq).eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have h3 : q+1 ≡ 3 [MOD r] := hq.add_right 1
    have contra := (h3.symm.trans h0).eq_of_lt_of_lt hr (by omega)
    omega

/-- Two primes control both possible choices of the first signed order, while
the other prime input is 2 on both moduli and avoids both foreign divisors. -/
theorem foreign_for_shifts {T A B p q m n : ℕ}
    (hA : A.Prime) (hB : B.Prime) (tA : T < A) (tB : T < B)
    (sA : 3 < A) (sB : 3 < B) (pA : p ≡ 1 [MOD A]) (pB : p+1 ≡ 0 [MOD B])
    (qA : q ≡ 2 [MOD A]) (qB : q ≡ 2 [MOD B])
    (hm : m+1=p ∨ m=p+1) (hn : n+1=q ∨ n=q+1) :
    ∃ r, r.Prime ∧ T < r ∧ r ∣ m ∧ ¬r ∣ n := by
  rcases hm with hm | rfl
  · have h : m+1 ≡ 0+1 [MOD A] := hm ▸ pA
    exact ⟨A,hA,tA,(Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_right_cancel' 1 h),
      absent_on_either_shift sA qA hn⟩
  · exact ⟨B,hB,tB,(Nat.modEq_zero_iff_dvd).mp pB,absent_on_either_shift sB qB hn⟩

/-- A foreign prime above the budget also witnesses that the corresponding
residual order fails the exact coverage threshold. -/
theorem not_covered_of_foreign {L r m n : ℕ} (hr : r.Prime) (hlt : L<r)
    (hm : r ∣ m) (hn : ¬r ∣ n) : ¬m/m.gcd n ∣ Budget.coveredLcm L :=
  fun hd => not_dvd_budget hr hlt ((dvd_after_gcd hr hm hn).trans hd)

/-- A prime greater than T that survives both gcd divisions controls the
relative size of the subgroup killed by the budget. -/
theorem scaled_gcd_le {T L r m n : ℕ} (hm : 0 < m) (hL : L ≤ T)
    (hr : r.Prime) (ht : T < r) (hd : r ∣ m) (hn : ¬ r ∣ n) :
    let a := m/(m.gcd n)
    T * a.gcd (Budget.coveredLcm L) ≤ a := by
  let a := m/(m.gcd n)
  let K := Budget.coveredLcm L
  let d := a.gcd K
  have ha : 0<a := Nat.div_pos (Nat.gcd_le_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left K ha
  have rda : r ∣ a := dvd_after_gcd hr hd hn
  have rdiv : r ∣ a/d := dvd_after_gcd hr rda (not_dvd_budget hr (lt_of_le_of_lt hL ht))
  have qpos : 0 < a/d := Nat.div_pos (Nat.gcd_le_left _ ha) dpos
  have hle := (le_of_lt ht).trans (Nat.le_of_dvd qpos rdiv)
  have eq : (a/d)*d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a K)
  exact (Nat.mul_le_mul_right d hle).trans_eq eq

private theorem rate_lt_of_scaled_bounds {T e a b K : ℕ} (hT : 0<T)
    (ha : 0<a) (hb : 0<b) (aa : T*a.gcd K ≤ a) (bb : T*b.gcd K ≤ b) :
    BudgetThreshold.rate e a b K < 2/(T:ℚ) := by
  let A : ℚ := a.gcd K
  let B : ℚ := b.gcd K
  let t : ℚ := T
  let delta : ℚ := ((4:ℚ)^e+2)/(3*4^e)
  have tpos : 0 < t := by dsimp [t]; exact_mod_cast hT
  have abpos : 0 < (a:ℚ)*b := by positivity
  have deltaPos : 0 < delta := by dsimp [delta]; positivity
  have hA : t*A ≤ (a:ℚ) := by dsimp [t,A]; exact_mod_cast aa
  have hB : t*B ≤ (b:ℚ) := by dsimp [t,B]; exact_mod_cast bb
  have hAb := mul_le_mul_of_nonneg_right hA (show 0≤(b:ℚ) by positivity)
  have hBa := mul_le_mul_of_nonneg_right hB (show 0≤(a:ℚ) by positivity)
  have hAB : 0 ≤ t*A*B := by dsimp [t,A,B]; positivity
  have hdelta := mul_pos tpos deltaPos
  change 1 - _ / ((a:ℚ)*b) < 2/t
  rw [Nat.cast_sub (Nat.gcd_le_left K ha), Nat.cast_sub (Nat.gcd_le_left K hb)]
  change 1 - (((a:ℚ)-A)*((b:ℚ)-B)+delta) / ((a:ℚ)*b) < 2/t
  have ident : 1 - (((a:ℚ)-A)*((b:ℚ)-B)+delta) / ((a:ℚ)*b) =
      ((a:ℚ)*b-(((a:ℚ)-A)*((b:ℚ)-B)+delta))/((a:ℚ)*b) := by field_simp
  rw [ident]
  apply (div_lt_div_iff₀ abpos tpos).2
  nlinarith only [hAb,hBa,hAB,hdelta]

/-- With a foreign prime above T on each signed order, every residual budget
L≤T has per-probe probability below 2/T on this pair of signed orders. -/
theorem rate_of_foreign_primes {T L m n : ℕ} (e : ℕ) (hT : 0<T) (hL : L≤T)
    (hm : 0<m) (hn : 0<n)
    (left : ∃ r, r.Prime ∧ T<r ∧ r ∣ m ∧ ¬r ∣ n)
    (right : ∃ r, r.Prime ∧ T<r ∧ r ∣ n ∧ ¬r ∣ m) :
    BudgetThreshold.rate e (m/m.gcd n) (n/m.gcd n) (Budget.coveredLcm L) < 2/(T:ℚ) := by
  obtain ⟨r,hr,ht,hd,hnot⟩ := left
  obtain ⟨s,hs,hu,hd',hnot'⟩ := right
  have ha := Nat.div_pos (Nat.gcd_le_left n hm) (Nat.gcd_pos_of_pos_left n hm)
  have hb := Nat.div_pos (Nat.gcd_le_left m hn) (Nat.gcd_pos_of_pos_left m hn)
  have aa := scaled_gcd_le hm hL hr ht hd hnot
  have bb := scaled_gcd_le hn hL hs hu hd' hnot'
  rw [Nat.gcd_comm n m] at hb bb
  exact rate_lt_of_scaled_bounds hT ha hb aa bb

/-- The 2/T obstruction counts the samples in the original pair of cyclic groups
that actually encounter a separating checkpoint on the public grouped schedule. -/
theorem actual_probability_lt (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] [IsCyclic G] [IsCyclic H]
    (T L u s e h : ℕ) (hT : 0<T) (hL : L≤T) (hu : Odd u) (ho : Odd h)
    (hG : (Nat.card G).gcd (u*2^s)=2^e*h)
    (hH : (Nat.card H).gcd (u*2^s)=2^e*h)
    (hCommon : (Nat.card G).gcd (Nat.card H)=2^e*h)
    (left : ∃ r, r.Prime ∧ T<r ∧ r ∣ Nat.card G ∧ ¬r ∣ Nat.card H)
    (right : ∃ r, r.Prime ∧ T<r ∧ r ∣ Nat.card H ∧ ¬r ∣ Nat.card G) :
    let steps := PublicBounds.groupedSchedule L
    1 - (Nat.card {z : G×H // ¬Chain.wins z.1 z.2 u s steps} : ℚ)/Nat.card (G×H) <
      2/(T:ℚ) := by
  let g := (Nat.card G).gcd (Nat.card H)
  let a := Nat.card G / g
  let b := Nat.card H / g
  let steps := PublicBounds.groupedSchedule L
  have ha : Nat.card G / (2^e*h) = a := by rw [←hCommon]
  have hb : Nat.card H / (2^e*h) = b := by rw [←hCommon]
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ Nat.card_pos)
  have spec := PublicBounds.groupedSchedule_spec L
  dsimp only
  rw [FiniteBudgetLaw.success_probability G H u s e h a b hu ho hG hH ha hb cop steps spec.1]
  change BudgetThreshold.rate e a b steps.prod < 2/(T:ℚ)
  rw [show steps.prod = Budget.coveredLcm L from spec.2]
  exact rate_of_foreign_primes e hT hL Nat.card_pos Nat.card_pos left right

end Antiprime.Obstruction
