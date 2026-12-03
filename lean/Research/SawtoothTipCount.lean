import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-!
# Counting A339116 row tips
Author: Dom the Developer

Prime indices in this file start at zero. The terminal vertex of the first
(singleton) row counts as a tip. The finite count is taken directly over
products, independently of the prime-counting formula proved below.
-/

namespace SawtoothTipCount

noncomputable section

abbrev prime (i : ℕ) := Nat.nth Nat.Prime i

def tip (i : ℕ) := prime i * prime (i + 1)

private theorem prime_mono : StrictMono prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem prime_pos (i : ℕ) : 0 < prime i := (Nat.prime_nth_prime i).pos

theorem row_rise (r j : ℕ) :
    prime r * prime j < prime r * prime (j + 1) :=
  Nat.mul_lt_mul_of_pos_left (prime_mono (Nat.lt_succ_self j)) (prime_pos r)

/-- The terminal vertex of row 1 is 6; every row from the next one drops. -/
theorem row_drop (i : ℕ) (hi : 1 ≤ i) : 2 * prime (i + 2) < tip i := by
  rcases i with _ | i
  · omega
  cases i with
  | zero =>
    change 2 * Nat.nth Nat.Prime 3 < Nat.nth Nat.Prime 1 * Nat.nth Nat.Prime 2
    simp [Nat.nth_prime_three_eq_seven, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  | succ i =>
    let k := i + 2
    have h5 : 5 ≤ prime k := Nat.nth_prime_two_eq_five ▸ prime_mono.monotone (show 2 ≤ k by omega)
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (prime (k + 1))
      (prime_pos _).ne'
    have hn : prime (k + 2) ≤ q :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).2 hlt
    change 2 * prime (k + 2) < prime k * prime (k + 1)
    have hp := prime_pos (k + 1)
    nlinarith [Nat.mul_le_mul_right (prime (k + 1)) h5]

theorem tip_interleaves (i : ℕ) :
    prime i * prime i < tip i ∧ tip i < prime (i + 1) * prime (i + 1) :=
  ⟨row_rise i i, Nat.mul_lt_mul_of_pos_right (prime_mono (Nat.lt_succ_self i)) (prime_pos _)⟩

/-- Every qualifying tip index is strictly smaller than the height cutoff. -/
theorem index_lt_of_tip_le {i y : ℕ} (h : tip i ≤ y) : i < y := by
  have ha := Nat.add_two_le_nth_prime i
  have hb := (tip_interleaves i).1
  change i + 2 ≤ prime i at ha
  nlinarith

def tipCount (y : ℕ) : ℕ := ((Finset.range y).filter (fun i => tip i ≤ y)).card

private theorem rank_iff (j t : ℕ) : j < Nat.primeCounting t ↔ prime j ≤ t := by
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans Nat.lt_succ_iff

/-- At a height with exactly k+1 primes up to its square root, k tips are
certain, and the product of the two primes straddling the root decides the last. -/
theorem tipCount_exact {y k : ℕ} (hm : Nat.primeCounting y.sqrt = k + 1) :
    tipCount y = k + (if tip k ≤ y then 1 else 0) := by
  have lower (i : ℕ) (hi : i < k) : tip i ≤ y := by
    have hr : i + 1 < Nat.primeCounting y.sqrt := by omega
    exact (tip_interleaves i).2.le.trans (Nat.le_sqrt.mp ((rank_iff _ _).mp hr))
  have upper (i : ℕ) (hi : tip i ≤ y) : i ≤ k := by
    have hs := Nat.le_sqrt.mpr ((tip_interleaves i).1.le.trans hi)
    have hr := (rank_iff i _).mpr hs
    omega
  unfold tipCount
  rw [← Finset.card_range (k + _)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases ht : tip k ≤ y <;> simp only [ht, ite_true, ite_false, Nat.add_zero]
  · constructor
    · rintro ⟨_, h⟩
      exact Nat.lt_succ_of_le (upper i h)
    · intro h
      have htip : tip i ≤ y := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | rfl
        · exact lower i hi
        · exact ht
      exact ⟨index_lt_of_tip_le htip, htip⟩
  · constructor
    · rintro ⟨_, h⟩
      exact lt_of_le_of_ne (upper i h) (fun he => ht (he ▸ h))
    · intro h
      exact ⟨index_lt_of_tip_le (lower i h), lower i h⟩

theorem tipCount_prime_square (k : ℕ) : tipCount (prime k * prime k) = k := by
  have hlo := (rank_iff k (prime k)).2 le_rfl
  have hhi : ¬ k + 1 < Nat.primeCounting (prime k) :=
    fun h => (prime_mono (Nat.lt_succ_self k)).not_ge ((rank_iff _ _).1 h)
  have hm : Nat.primeCounting (prime k * prime k).sqrt = k + 1 := by
    rw [Nat.sqrt_eq]
    omega
  simp [tipCount_exact hm, (tip_interleaves k).1.not_ge]

theorem count_bounds (y : ℕ) :
    tipCount y ≤ Nat.primeCounting y.sqrt ∧ Nat.primeCounting y.sqrt ≤ tipCount y + 1 := by
  cases hm : Nat.primeCounting y.sqrt with
  | zero =>
    have he : (Finset.range y).filter (fun i => tip i ≤ y) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hs := Nat.le_sqrt.mpr ((tip_interleaves i).1.le.trans (Finset.mem_filter.mp hi).2)
      have hr := (rank_iff i _).mpr hs
      omega
    simp [tipCount, he]
  | succ k =>
    rw [tipCount_exact hm]
    split <;> omega

open Filter Asymptotics

def piReal (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
def tipsReal (y : ℝ) : ℝ := tipCount ⌊y⌋₊

private theorem sqrt_floor (y : ℝ) (hy : 0 ≤ y) :
    (⌊y⌋₊).sqrt = ⌊Real.sqrt y⌋₊ := by
  apply eq_of_forall_le_iff
  intro n
  rw [Nat.le_sqrt', Nat.le_floor_iff hy, Nat.le_floor_iff (Real.sqrt_nonneg y),
    Real.le_sqrt (by positivity) hy, Nat.cast_pow]

theorem count_error_le_one (y : ℝ) (hy : 0 ≤ y) :
    |tipsReal y - piReal (Real.sqrt y)| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := count_bounds ⌊y⌋₊
  rw [sqrt_floor y hy] at h₁ h₂
  unfold tipsReal piReal
  rw [abs_le]
  have a : (tipCount ⌊y⌋₊ : ℝ) ≤ Nat.primeCounting ⌊Real.sqrt y⌋₊ := by exact_mod_cast h₁
  have b : (Nat.primeCounting ⌊Real.sqrt y⌋₊ : ℝ) ≤ tipCount ⌊y⌋₊ + 1 := by exact_mod_cast h₂
  constructor <;> linarith

def primeScale (x : ℝ) := Real.sqrt x * Real.log x
def tipScale (y : ℝ) := y ^ (1 / 4 : ℝ) * Real.log y

def PrimeEstimate (f : ℝ → ℝ) : Prop :=
  (fun x => piReal x - f x) =O[atTop] primeScale

def TipEstimate (f : ℝ → ℝ) : Prop :=
  (fun y => tipsReal y - f (Real.sqrt y)) =O[atTop] tipScale

private theorem primeScale_sqrt (y : ℝ) (hy : 0 ≤ y) :
    primeScale (Real.sqrt y) = (1 / 2 : ℝ) * tipScale y := by
  unfold primeScale tipScale
  rw [Real.log_sqrt hy, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]
  ring_nf

private theorem one_le_primeScale : ∀ᶠ x in atTop, 1 ≤ primeScale x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hlog
  exact one_le_mul_of_one_le_of_one_le ((Real.le_sqrt (by norm_num) (by linarith)).2 (by simpa))
    hlog

private theorem square_count_error :
    (fun x : ℝ => tipsReal (x ^ 2) - piReal x) =O[atTop] primeScale := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (0 : ℝ), one_le_primeScale] with x hx hs
  have h := count_error_le_one (x ^ 2) (sq_nonneg x)
  rw [Real.sqrt_sq hx] at h
  simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs)] using h.trans hs

/-- Transport the error estimate in both directions for any comparison function. -/
theorem primeEstimate_iff_tipEstimate (f : ℝ → ℝ) : PrimeEstimate f ↔ TipEstimate f := by
  have square_iff : PrimeEstimate f ↔
      (fun x : ℝ => tipsReal (x ^ 2) - f x) =O[atTop] primeScale := by
    constructor
    · intro h
      exact (square_count_error.add h).congr (fun x => by ring) (fun _ => rfl)
    · intro h
      exact (h.sub square_count_error).congr (fun x => by ring) (fun _ => rfl)
  rw [square_iff]
  constructor
  · intro h
    apply (isBigO_const_mul_right_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp
    exact (h.comp_tendsto Real.tendsto_sqrt_atTop).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun y hy => by simp [Real.sq_sqrt hy])
      ((eventually_ge_atTop (0 : ℝ)).mono fun y hy => primeScale_sqrt y hy)
  · intro h
    apply (isBigO_const_mul_right_iff (by norm_num : (2 : ℝ) ≠ 0)).mp
    exact (h.comp_tendsto (tendsto_pow_atTop (by decide : 2 ≠ 0))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => by simp [Real.sqrt_sq hx])
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => by
        have hs := primeScale_sqrt (x ^ 2) (sq_nonneg x)
        rw [Real.sqrt_sq hx] at hs
        dsimp [Function.comp_def]
        linarith)

/-! ## Comparison of the Gram and logarithmic-integral series

For k ≥ 0 the Dirichlet coefficient below is ζ(k+2). Splitting off n=1
avoids evaluating the zeta function at its pole. -/

private def tailTerm (k n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹ ^ 2 * ((n : ℝ) + 2)⁻¹ ^ k

def zetaCoeff (k : ℕ) : ℝ := 1 + ∑' n, tailTerm k n

theorem zetaCoeff_dirichlet (k : ℕ) :
    zetaCoeff k = 1 + ∑' n : ℕ, (((n : ℝ) + 2) ^ (k + 2))⁻¹ := by
  unfold zetaCoeff tailTerm
  simp only [pow_add, mul_inv_rev, inv_pow]

private theorem tail_nonneg (k n : ℕ) : 0 ≤ tailTerm k n := by
  unfold tailTerm
  positivity

private def tailMass : ℝ := ∑' n, tailTerm 0 n

private theorem tailMass_nonneg : 0 ≤ tailMass := tsum_nonneg (tail_nonneg 0)

private theorem tail_summable_zero : Summable (tailTerm 0) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  change Summable (fun n => tailTerm 0 n)
  simpa [tailTerm, inv_pow] using h

private theorem tail_majorant (k n : ℕ) : tailTerm k n ≤ tailTerm 0 n * (1/2)^k := by
  have h : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa [tailTerm] using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h k) (sq_nonneg (((n : ℝ) + 2)⁻¹))

private theorem tail_sum_bound (k : ℕ) : zetaCoeff k - 1 ≤ tailMass * (1 / 2)^k := by
  have hs := tail_summable_zero.mul_right ((1 / 2 : ℝ)^k)
  have hk := hs.of_nonneg_of_le (tail_nonneg k) (tail_majorant k)
  have h := hk.tsum_le_tsum (tail_majorant k) hs
  simpa [zetaCoeff, tailMass, tsum_mul_right] using h

private theorem zetaCoeff_one_le (k : ℕ) : 1 ≤ zetaCoeff k := by
  unfold zetaCoeff
  exact le_add_of_nonneg_right (tsum_nonneg (tail_nonneg k))

private def expTerm (u : ℝ) (k : ℕ) := u^(k+1) / (k+1).factorial
private def liTerm (u : ℝ) (k : ℕ) := expTerm u k / (k+1 : ℝ)

def logarithmicIntegral (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log x) + ∑' k, liTerm (Real.log x) k

def riemannR (x : ℝ) : ℝ := 1 + ∑' k, liTerm (Real.log x) k / zetaCoeff k

private theorem expTail (u : ℝ) : HasSum (expTerm u) (Real.exp u - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp u
  rw [← Real.exp_eq_exp_ℝ] at h
  change HasSum (fun k => expTerm u k) _
  simpa [expTerm] using (hasSum_nat_add_iff' 1).mpr h

private theorem liTerm_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ liTerm u k ∧ liTerm u k ≤ expTerm u k := by
  have he : 0 ≤ expTerm u k := by unfold expTerm; positivity
  exact ⟨div_nonneg he (by positivity), div_le_self he (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

private theorem gramTerm_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ liTerm u k / zetaCoeff k ∧ liTerm u k / zetaCoeff k ≤ liTerm u k :=
  ⟨div_nonneg (liTerm_bounds hu k).1 (zero_le_one.trans (zetaCoeff_one_le k)),
    div_le_self (liTerm_bounds hu k).1 (zetaCoeff_one_le k)⟩

private theorem gramTerm_error {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    liTerm u k - liTerm u k / zetaCoeff k ≤ 2 * tailMass * expTerm (u/2) k := by
  have hz := zetaCoeff_one_le k
  have hzpos : 0 < zetaCoeff k := by linarith
  have hprod := mul_le_mul_of_nonneg_left (tail_sum_bound k) (liTerm_bounds hu k).1
  have hle := (gramTerm_bounds hu k).2
  calc
    liTerm u k - liTerm u k / zetaCoeff k
        ≤ (liTerm u k - liTerm u k / zetaCoeff k) * zetaCoeff k :=
      le_mul_of_one_le_right (sub_nonneg.mpr hle) hz
    _ = liTerm u k * (zetaCoeff k - 1) := by field_simp
    _ ≤ liTerm u k * (tailMass * (1/2)^k) := hprod
    _ ≤ expTerm u k * (tailMass * (1/2)^k) :=
      mul_le_mul_of_nonneg_right (liTerm_bounds hu k).2
        (mul_nonneg tailMass_nonneg (by positivity))
    _ = 2 * tailMass * expTerm (u/2) k := by
      simp only [expTerm, div_pow, pow_succ, one_pow]
      ring

private theorem series_error {u : ℝ} (hu : 0 ≤ u) :
    let d := (∑' k, liTerm u k) - ∑' k, liTerm u k / zetaCoeff k
    0 ≤ d ∧ d ≤ 2 * tailMass * (Real.exp (u/2) - 1) := by
  dsimp only
  have hl := (expTail u).summable.of_nonneg_of_le
    (fun k => (liTerm_bounds hu k).1) (fun k => (liTerm_bounds hu k).2)
  have hg := hl.of_nonneg_of_le (fun k => (gramTerm_bounds hu k).1)
    (fun k => (gramTerm_bounds hu k).2)
  refine ⟨sub_nonneg.mpr (hg.tsum_le_tsum (fun k => (gramTerm_bounds hu k).2) hl), ?_⟩
  rw [← hl.tsum_sub hg]
  have hm := (expTail (u/2)).mul_left (2 * tailMass)
  rw [← hm.tsum_eq]
  exact (hl.sub hg).tsum_le_tsum (gramTerm_error hu) hm.summable

/-- The difference of the two smooth comparisons is O(√x), without RH. -/
theorem li_sub_riemannR :
    (fun x => logarithmicIntegral x - riemannR x) =O[atTop] Real.sqrt := by
  apply IsBigO.of_bound (|Real.eulerMascheroniConstant| + 3 + 2 * tailMass)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hu
  have hxpos : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by simpa)
  obtain ⟨hlo, hhi⟩ := series_error (zero_le_one.trans hu)
  rw [Real.exp_half, Real.exp_log hxpos] at hhi
  have hlog := Real.log_le_sub_one_of_pos (show 0 < Real.log x by linarith)
  have hslog := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x by linarith)
  rw [Real.log_sqrt hxpos.le] at hslog
  have hlog0 := Real.log_nonneg hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), abs_le]
  unfold logarithmicIntegral riemannR
  have hc := mul_le_mul_of_nonneg_left hs (abs_nonneg Real.eulerMascheroniConstant)
  have ht := mul_nonneg tailMass_nonneg (Real.sqrt_nonneg x)
  constructor <;> nlinarith [le_abs_self Real.eulerMascheroniConstant,
    neg_abs_le Real.eulerMascheroniConstant, tailMass_nonneg]

private theorem sqrt_isBigO_primeScale : Real.sqrt =O[atTop] primeScale := by
  apply IsBigO.of_bound 1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx
  have h := le_mul_of_one_le_right (Real.sqrt_nonneg x) hx
  simpa only [primeScale, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg x) (zero_le_one.trans hx)), one_mul] using h

theorem liEstimate_iff_riemannEstimate :
    PrimeEstimate logarithmicIntegral ↔ PrimeEstimate riemannR := by
  have h := li_sub_riemannR.trans sqrt_isBigO_primeScale
  constructor
  · intro hli
    exact (hli.add h).congr (fun x => by ring) (fun _ => rfl)
  · intro hr
    exact (hr.sub h).congr (fun x => by ring) (fun _ => rfl)

/-- The two concrete estimates are equivalent without an analytic hypothesis. -/
theorem tipEstimate_iff_vonKochBound : TipEstimate riemannR ↔ PrimeEstimate logarithmicIntegral :=
  ((primeEstimate_iff_tipEstimate riemannR).symm).trans liEstimate_iff_riemannEstimate.symm

/-- The sole external input is the classical von Koch equivalence for li. -/
theorem rh_iff_tipEstimate
    (vonKoch : RiemannHypothesis ↔ PrimeEstimate logarithmicIntegral) :
    RiemannHypothesis ↔ TipEstimate riemannR :=
  vonKoch.trans tipEstimate_iff_vonKochBound.symm

end
end SawtoothTipCount
