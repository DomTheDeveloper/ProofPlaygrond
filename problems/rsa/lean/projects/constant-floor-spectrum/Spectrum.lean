module

public import Mathlib

public section

open Real

/-!
# The constant-floor Spectrum theorem

Machine-checked core of *The Missing Two and the Last Constant Floor*
(`problems/rsa/papers/constant-floors`).  For a sum of squares of rational linear forms divided
by the product,

  `f(r) = (Σ(aᵢp + bᵢq)²)/(pq) = A·r + B + C/r`,  `r = p/q`,

with `A = Σaᵢ² ≥ 0`, `C = Σbᵢ² ≥ 0`, `B = 2Σaᵢbᵢ` satisfying `B² ≤ 4AC`, over a balance interval
`1 < r < R`, the constant floors attained are exactly `0, 1, …, ⌊K_R⌋`, where
`K_R = 4√R/(√R − 1)²`.  At `R = 2`, `K_2 = 16 + 12√2 ∈ (32, 33)`: 32 is the last constant floor and
33 is impossible.

* `spectrum_upper` — impossibility: a unit band forces `k ≤ K_R`.
* `spectrum_realize` — realizability: every `0 ≤ k < K_R` is attained.
* `K_two`, `K_two_mem` — `K_2 = 16 + 12√2` and `32 < K_2 < 33`.
* `integer_floor_le_32`, `floor_32_realized` — the last constant floor at `R = 2` is 32.

This formalizes the extremal content of the family only; it says nothing about the factors of any
particular `N` (every form here is a function of the secret ratio `r = p/q`).
-/

namespace RSA.Spectrum

/-- The value `f(r) = A·r + B + C/r` of a sum-of-squares form, as a function of `r = p/q`. -/
noncomputable def f (A B C r : ℝ) : ℝ := A * r + B + C / r

/-- The band cap `K_R = 4√R/(√R − 1)²`. -/
noncomputable def K (R : ℝ) : ℝ := 4 * Real.sqrt R / (Real.sqrt R - 1) ^ 2

/-- `K_2 = 16 + 12√2`. -/
theorem K_two : K 2 = 16 + 12 * Real.sqrt 2 := by
  unfold K
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hden : (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by
    have : Real.sqrt 2 - 1 ≠ 0 := by nlinarith [h1]
    exact pow_ne_zero 2 this
  field_simp
  nlinarith [h, Real.sqrt_nonneg 2, h1]

/-- `K_2` lies strictly between 32 and 33, so the last attainable constant floor at `R = 2` is 32
and 33 is impossible. -/
theorem K_two_mem : (32 : ℝ) < K 2 ∧ K 2 < 33 := by
  rw [K_two]
  have hlo : (4 : ℝ) / 3 < Real.sqrt 2 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < 17 / 12 := by
    rw [show (17 : ℝ) / 12 = Real.sqrt ((17 / 12) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · nlinarith [hlo]
  · nlinarith [hhi]

/-- **Impossibility (Spectrum, upper half).** Any sum-of-squares form whose value stays in a
unit band `[k, k+1]` across the balance interval — witnessed at the interior point `√R` and the
two endpoints — has `k ≤ K_R`. -/
theorem spectrum_upper (A B C R k : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : B ^ 2 ≤ 4 * A * C)
    (hR : 1 < R) (hlow : k ≤ f A B C (Real.sqrt R))
    (he1 : f A B C 1 ≤ k + 1) (heR : f A B C R ≤ k + 1) :
    k ≤ K R := by
  set t := Real.sqrt R with ht
  have hR0 : (0:ℝ) ≤ R := le_of_lt (lt_trans zero_lt_one hR)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (lt_trans zero_lt_one hR)
  have htR : t ^ 2 = R := Real.sq_sqrt hR0
  have ht1 : 1 < t := by nlinarith [htR, hR, ht0]
  have htne : t ≠ 0 := ne_of_gt ht0
  set V := A * t + C / t with hV
  have hf1 : f A B C t = V + B := by unfold f; rw [hV]; ring
  have hVnn : 0 ≤ V := by
    rw [hV]; exact add_nonneg (mul_nonneg hA ht0.le) (div_nonneg hC ht0.le)
  have hBV : B ≤ V := by
    have hcross : A * t * (C / t) = A * C := by field_simp
    have hsq : B ^ 2 ≤ V ^ 2 := by
      rw [hV]
      nlinarith [sq_nonneg (A * t - C / t), hB, hcross]
    nlinarith [hsq, hVnn]
  have hkV : k ≤ V + B := by rw [hf1] at hlow; exact hlow
  have hk2V : k ≤ 2 * V := by linarith [hBV]
  have hend : f A B C 1 + f A B C R - 2 * f A B C t = (t - 1) ^ 2 * V / t := by
    unfold f
    rw [hV, ← htR]
    field_simp
    ring
  have hVbound : (t - 1) ^ 2 * V / t ≤ 2 := by
    rw [← hend]; linarith [he1, heR, hlow]
  rw [div_le_iff₀ ht0] at hVbound
  have hden : 0 < (t - 1) ^ 2 := by
    have : 0 < t - 1 := by linarith
    positivity
  unfold K
  rw [← ht, le_div_iff₀ hden]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * V - k by linarith [hk2V]) (le_of_lt hden), hVbound]

/-- **Realizability (Spectrum, lower half).** For every real `k` with `0 ≤ k < K_R` there is a
sum-of-squares form whose value lies in `[k, k+1)` for every ratio in the open balance interval
`(1, R)`.  (The witness is the single square `(√c·p + √R·√c·q)²/(pq)`.) -/
theorem spectrum_realize (R k : ℝ) (hR : 1 < R) (hk : 0 ≤ k) (hkK : k < K R) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ 4 * A * C ∧
      ∀ r : ℝ, 1 < r → r < R → k ≤ f A B C r ∧ f A B C r < k + 1 := by
  have hR0 : 0 < R := by linarith
  set t : ℝ := Real.sqrt R with ht_def
  have htR : t ^ 2 = R := by rw [ht_def]; exact Real.sq_sqrt (le_of_lt hR0)
  have ht0 : 0 < t := by rw [ht_def]; exact Real.sqrt_pos.mpr hR0
  have ht1 : 1 < t := by nlinarith [htR, hR, ht0]
  rw [K, ← ht_def] at hkK
  have hd1 : (0 : ℝ) < (t - 1) ^ 2 := pow_pos (sub_pos.mpr ht1) 2
  have h4t : (0 : ℝ) < 4 * t := by linarith
  have h1t : (0 : ℝ) < (1 + t) ^ 2 := pow_pos (by linarith) 2
  have hfact : k * (t - 1) ^ 2 < 4 * t := (lt_div_iff₀ hd1).mp hkK
  have hineq : k / (4 * t) < (k + 1) / (1 + t) ^ 2 := by
    rw [div_lt_div_iff₀ h4t h1t]
    nlinarith [hfact]
  obtain ⟨c, hc_lo, hc_hi⟩ := exists_between hineq
  have hc0 : 0 < c := lt_of_le_of_lt (div_nonneg hk (le_of_lt h4t)) hc_lo
  refine ⟨c, 2 * t * c, t ^ 2 * c, le_of_lt hc0, mul_nonneg (sq_nonneg t) hc0.le,
    le_of_eq (by ring), ?_⟩
  intro r hr1 hr2
  have hr0 : 0 < r := by linarith
  have hrt2 : r < t ^ 2 := by rw [htR]; exact hr2
  refine ⟨?_, ?_⟩
  · have hlow_eq : f c (2 * t * c) (t ^ 2 * c) r - 4 * t * c = c * (r - t) ^ 2 / r := by
      unfold f
      field_simp [hr0.ne']
      ring
    have hk4tc : k < 4 * t * c := by
      have h := (div_lt_iff₀ h4t).mp hc_lo
      nlinarith [h]
    have hnn : 0 ≤ c * (r - t) ^ 2 / r :=
      div_nonneg (mul_nonneg hc0.le (sq_nonneg _)) hr0.le
    nlinarith [hlow_eq, hnn, hk4tc]
  · have hhigh_eq :
        f c (2 * t * c) (t ^ 2 * c) r - (1 + t) ^ 2 * c = c * (r - 1) * (r - t ^ 2) / r := by
      unfold f
      field_simp [hr0.ne']
      ring
    have hu : 0 < c * (r - 1) := mul_pos hc0 (by linarith)
    have hnum : c * (r - 1) * (r - t ^ 2) < 0 := mul_neg_of_pos_of_neg hu (by linarith)
    have hneg : c * (r - 1) * (r - t ^ 2) / r < 0 := div_neg_of_neg_of_pos hnum hr0
    have h1tc : c * (1 + t) ^ 2 < k + 1 := (lt_div_iff₀ h1t).mp hc_hi
    nlinarith [hhigh_eq, hneg, h1tc]

/-- **The last constant floor at `R = 2` (impossibility side).** Any sum-of-squares form whose
value stays in `[k, k+1]` across `R = 2` has integer floor `k ≤ 32`. -/
theorem integer_floor_le_32 (A B C : ℝ) (k : ℤ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : B ^ 2 ≤ 4 * A * C)
    (hlow : (k : ℝ) ≤ f A B C (Real.sqrt 2)) (he1 : f A B C 1 ≤ (k : ℝ) + 1)
    (heR : f A B C 2 ≤ (k : ℝ) + 1) : k ≤ 32 := by
  have hup : (k : ℝ) ≤ K 2 := spectrum_upper A B C 2 (k : ℝ) hA hC hB (by norm_num) hlow he1 heR
  have h33 : (k : ℝ) < 33 := lt_of_le_of_lt hup K_two_mem.2
  have : k < 33 := by exact_mod_cast h33
  omega

/-- **The last constant floor at `R = 2` (realized side).** Floor 32 is attained: there is a
sum-of-squares form whose value lies in `[32, 33)` for every ratio in `(1, 2)`. -/
theorem floor_32_realized :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ 4 * A * C ∧
      ∀ r : ℝ, 1 < r → r < 2 → (32 : ℝ) ≤ f A B C r ∧ f A B C r < 33 := by
  obtain ⟨A, B, C, hA, hC, hB, hband⟩ :=
    spectrum_realize 2 32 (by norm_num) (by norm_num) K_two_mem.1
  refine ⟨A, B, C, hA, hC, hB, fun r hr1 hr2 => ?_⟩
  obtain ⟨hl, hu⟩ := hband r hr1 hr2
  exact ⟨hl, by linarith [hu]⟩

end RSA.Spectrum

end
