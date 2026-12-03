import CarryAlgebra

/-!
# Exact gcd spacing of eligible carries

By Dom the Developer.

The count bounds concern a specified residue cell and interval. They do not
bound how many cells a global search must inspect.
-/

namespace ReverseCarryCertificates

/-- The actual integer gcd divides the cross term of every carry certificate. -/
theorem residue_gcd_carry_constraint (a b h D E A B t : Int)
    (hc : CarryCertificate a b h D E A B t) :
    (Int.gcd a b : Int) ∣ E + h * t :=
  common_divisor_carry_constraint a b h D E A B t (Int.gcd a b)
    (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b) hc

/-- Odd integers are relatively prime to two, directly from the remainder identity. -/
theorem odd_coprime_two (a : Int) (ha : a % 2 = 1) : Int.gcd a 2 = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro c hc hc2
  have hdiv : c ∣ a - 2 * (a / 2) :=
    Int.dvd_sub hc (Int.dvd_mul_of_dvd_left hc2)
  have heq : a - 2 * (a / 2) = 1 := by omega
  rwa [heq] at hdiv

/-- The residue gcd is coprime to every binary radix when either residue is odd. -/
theorem residue_gcd_coprime_radix (a b : Int) (r : Nat) (ha : a % 2 = 1) :
    Int.gcd (Int.gcd a b) ((2 : Int) ^ r) = 1 := by
  apply Int.gcd_pow_right_of_gcd_eq_one
  apply Int.gcd_eq_one_iff.mpr
  intro c hcg hc2
  exact (Int.gcd_eq_one_iff.mp (odd_coprime_two a ha)) c
    (Int.dvd_trans hcg (Int.gcd_dvd_left a b)) hc2

/-- Cancelling a coprime radix puts all eligible carries in one residue class. -/
theorem eligible_carry_difference (g h E t₁ t₂ : Int)
    (hcop : Int.gcd g h = 1)
    (h₁ : g ∣ E + h * t₁) (h₂ : g ∣ E + h * t₂) :
    g ∣ t₂ - t₁ := by
  have hsub := Int.dvd_sub h₂ h₁
  have heq : E + h * t₂ - (E + h * t₁) = h * (t₂ - t₁) := by grind
  rw [heq] at hsub
  have hcancel := (Int.dvd_gcd_mul_iff_dvd_mul (k := g) (n := h)
    (m := t₂ - t₁)).mpr hsub
  simpa [hcop] using hcancel

/-- Eligible weighted sums differ by a multiple of the product of radix and gcd. -/
theorem eligible_sum_difference (g h E t₁ t₂ : Int)
    (hcop : Int.gcd g h = 1)
    (h₁ : g ∣ E + h * t₁) (h₂ : g ∣ E + h * t₂) :
    h * g ∣ (E + h * t₂) - (E + h * t₁) := by
  obtain ⟨k, hk⟩ := eligible_carry_difference g h E t₁ t₂ hcop h₁ h₂
  refine ⟨k, ?_⟩
  grind

/-- Increasing eligible carries separate their weighted sums by at least h*g. -/
theorem eligible_sum_gap (g h E t₁ t₂ : Int)
    (hh : 0 < h) (hcop : Int.gcd g h = 1)
    (h₁ : g ∣ E + h * t₁) (h₂ : g ∣ E + h * t₂) (ht : t₁ < t₂) :
    h * g ≤ (E + h * t₂) - (E + h * t₁) := by
  have hmul := Int.mul_lt_mul_of_pos_left ht hh
  exact Int.le_of_dvd (by omega)
    (eligible_sum_difference g h E t₁ t₂ hcop h₁ h₂)

/-- An interval narrower than h*g contains at most one eligible carry. -/
theorem narrow_interval_unique (g h E X₀ X₁ t₁ t₂ : Int)
    (hh : 0 < h) (hcop : Int.gcd g h = 1)
    (h₁ : g ∣ E + h * t₁) (h₂ : g ∣ E + h * t₂)
    (hb₁ : X₀ ≤ E + h * t₁ ∧ E + h * t₁ ≤ X₁)
    (hb₂ : X₀ ≤ E + h * t₂ ∧ E + h * t₂ ≤ X₁)
    (hwidth : X₁ - X₀ < h * g) : t₁ = t₂ := by
  by_cases heq : t₁ = t₂
  · exact heq
  · by_cases hlt : t₁ < t₂
    · have hgap := eligible_sum_gap g h E t₁ t₂ hh hcop h₁ h₂ hlt
      omega
    · have hgt : t₂ < t₁ := by omega
      have hgap := eligible_sum_gap g h E t₂ t₁ hh hcop h₂ h₁ hgt
      omega

/-- Consecutive spacing accumulates over any finite indexed sequence. -/
theorem sequence_span_bound (x : Nat → Int) (M : Int) (n : Nat)
    (hstep : ∀ i, i < n → M ≤ x (i + 1) - x i) :
    (n : Int) * M ≤ x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hnext := hstep n (Nat.lt_succ_self n)
    have hcast : ((n + 1 : Nat) : Int) * M = (n : Int) * M + M := by
      simp [Int.add_mul]
    rw [hcast]
    omega

/-- A finite increasing sequence of eligible carries obeys the compressed width bound. -/
theorem eligible_sequence_width (g h E X₀ X₁ : Int) (t : Nat → Int) (n : Nat)
    (hh : 0 < h) (hcop : Int.gcd g h = 1)
    (heligible : ∀ i, i ≤ n → g ∣ E + h * t i)
    (hincreasing : ∀ i, i < n → t i < t (i + 1))
    (hlower : X₀ ≤ E + h * t 0) (hupper : E + h * t n ≤ X₁) :
    (n : Int) * (h * g) ≤ X₁ - X₀ := by
  have hspan := sequence_span_bound (fun i => E + h * t i) (h * g) n
    (fun i hi => eligible_sum_gap g h E (t i) (t (i + 1)) hh hcop
      (heligible i (Nat.le_of_lt hi)) (heligible (i + 1) hi) (hincreasing i hi))
  omega

/-- Counting n+1 eligible witnesses gives the exact floor bound. -/
theorem eligible_sequence_count (g h E X₀ X₁ : Int) (t : Nat → Int) (n : Nat)
    (hh : 0 < h) (hg : 0 < g) (hcop : Int.gcd g h = 1)
    (heligible : ∀ i, i ≤ n → g ∣ E + h * t i)
    (hincreasing : ∀ i, i < n → t i < t (i + 1))
    (hlower : X₀ ≤ E + h * t 0) (hupper : E + h * t n ≤ X₁) :
    (n : Int) + 1 ≤ 1 + (X₁ - X₀) / (h * g) := by
  have hwidth := eligible_sequence_width g h E X₀ X₁ t n hh hcop
    heligible hincreasing hlower hupper
  have hdiv := Int.le_ediv_of_mul_le (Int.mul_pos hh hg) hwidth
  omega

/-- A strictly increasing list of eligible carries obeys the compressed width bound. -/
theorem eligible_list_width (g h E X₀ X₁ : Int) (ts : List Int)
    (hh : 0 < h) (hcop : Int.gcd g h = 1) (hinterval : X₀ ≤ X₁)
    (horder : ts.Pairwise (· < ·))
    (heligible : ∀ t ∈ ts, g ∣ E + h * t)
    (hbounds : ∀ t ∈ ts, X₀ ≤ E + h * t ∧ E + h * t ≤ X₁) :
    ((ts.length - 1 : Nat) : Int) * (h * g) ≤ X₁ - X₀ := by
  by_cases hempty : ts = []
  · simp [hempty]
    omega
  · have hlen : 0 < ts.length := List.length_pos_iff.mpr hempty
    have hmem (i : Nat) (hi : i < ts.length) : ts[i]! ∈ ts := by
      rw [getElem!_pos ts i hi]
      exact List.getElem_mem hi
    apply eligible_sequence_width g h E X₀ X₁ (fun i => ts[i]!) (ts.length - 1)
      hh hcop
    · intro i hi
      exact heligible _ (hmem i (by omega))
    · intro i hi
      have h₀ : i < ts.length := by omega
      have h₁ : i + 1 < ts.length := by omega
      rw [getElem!_pos ts i h₀, getElem!_pos ts (i + 1) h₁]
      exact horder.rel_getElem_of_lt h₀ h₁ (Nat.lt_succ_self i)
    · exact (hbounds _ (hmem 0 hlen)).1
    · exact (hbounds _ (hmem (ts.length - 1) (by omega))).2

/-- The eligible-carry list has at most one plus the compressed interval quotient. -/
theorem eligible_list_count (g h E X₀ X₁ : Int) (ts : List Int)
    (hh : 0 < h) (hg : 0 < g) (hcop : Int.gcd g h = 1)
    (hinterval : X₀ ≤ X₁) (horder : ts.Pairwise (· < ·))
    (heligible : ∀ t ∈ ts, g ∣ E + h * t)
    (hbounds : ∀ t ∈ ts, X₀ ≤ E + h * t ∧ E + h * t ≤ X₁) :
    (ts.length : Int) ≤ 1 + (X₁ - X₀) / (h * g) := by
  have hwidth := eligible_list_width g h E X₀ X₁ ts hh hcop hinterval
    horder heligible hbounds
  have hdiv := Int.le_ediv_of_mul_le (Int.mul_pos hh hg) hwidth
  omega

/-- Nonnegative weights carry rectangular coordinate bounds to weighted-sum bounds. -/
theorem weighted_box_bounds (a b A₀ A₁ B₀ B₁ A B : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A₀ ≤ A ∧ A ≤ A₁) (hB : B₀ ≤ B ∧ B ≤ B₁) :
    b * A₀ + a * B₀ ≤ b * A + a * B ∧
      b * A + a * B ≤ b * A₁ + a * B₁ := by
  have hA₀ := Int.mul_le_mul_of_nonneg_left hA.1 hb
  have hA₁ := Int.mul_le_mul_of_nonneg_left hA.2 hb
  have hB₀ := Int.mul_le_mul_of_nonneg_left hB.1 ha
  have hB₁ := Int.mul_le_mul_of_nonneg_left hB.2 ha
  omega

/-- A rectangle's actual carry witnesses satisfy the gcd-compressed count bound. -/
theorem box_carry_count (a b g h D E A₀ A₁ B₀ B₁ : Int) (ts : List Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hg : 0 < g)
    (hga : g ∣ a) (hgb : g ∣ b) (hcop : Int.gcd g h = 1)
    (hAbox : A₀ ≤ A₁) (hBbox : B₀ ≤ B₁)
    (horder : ts.Pairwise (· < ·))
    (hwitness : ∀ t ∈ ts, ∃ A B : Int,
      (A₀ ≤ A ∧ A ≤ A₁) ∧ (B₀ ≤ B ∧ B ≤ B₁) ∧
        CarryCertificate a b h D E A B t) :
    (ts.length : Int) ≤
      1 + (b * (A₁ - A₀) + a * (B₁ - B₀)) / (h * g) := by
  have hinterval : b * A₀ + a * B₀ ≤ b * A₁ + a * B₁ := by
    have hA := Int.mul_le_mul_of_nonneg_left hAbox hb
    have hB := Int.mul_le_mul_of_nonneg_left hBbox ha
    omega
  have heligible : ∀ t ∈ ts, g ∣ E + h * t := by
    intro t ht
    obtain ⟨A, B, _, _, hc⟩ := hwitness t ht
    exact common_divisor_carry_constraint a b h D E A B t g hga hgb hc
  have hbounds : ∀ t ∈ ts,
      b * A₀ + a * B₀ ≤ E + h * t ∧ E + h * t ≤ b * A₁ + a * B₁ := by
    intro t ht
    obtain ⟨A, B, hA, hB, hc⟩ := hwitness t ht
    rw [← hc.2]
    exact weighted_box_bounds a b A₀ A₁ B₀ B₁ A B ha hb hA hB
  have hcount := eligible_list_count g h E (b * A₀ + a * B₀) (b * A₁ + a * B₁)
    ts hh hg hcop hinterval horder heligible hbounds
  have hwidth : (b * A₁ + a * B₁) - (b * A₀ + a * B₀) =
      b * (A₁ - A₀) + a * (B₁ - B₀) := by grind
  rwa [hwidth] at hcount

/-- For binary radix and odd residue, the actual gcd supplies every compression hypothesis. -/
theorem binary_box_carry_count (a b D E A₀ A₁ B₀ B₁ : Int) (r : Nat)
    (ts : List Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (haodd : a % 2 = 1)
    (hAbox : A₀ ≤ A₁) (hBbox : B₀ ≤ B₁)
    (horder : ts.Pairwise (· < ·))
    (hwitness : ∀ t ∈ ts, ∃ A B : Int,
      (A₀ ≤ A ∧ A ≤ A₁) ∧ (B₀ ≤ B ∧ B ≤ B₁) ∧
        CarryCertificate a b ((2 : Int) ^ r) D E A B t) :
    (ts.length : Int) ≤
      1 + (b * (A₁ - A₀) + a * (B₁ - B₀)) /
        (((2 : Int) ^ r) * (Int.gcd a b : Int)) := by
  have hh : 0 < (2 : Int) ^ r := Int.pow_pos (by decide)
  have hgNat : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b (by omega)
  have hg : 0 < (Int.gcd a b : Int) := by omega
  exact box_carry_count a b (Int.gcd a b) ((2 : Int) ^ r) D E A₀ A₁ B₀ B₁ ts
    ha hb hh hg (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
    (residue_gcd_coprime_radix a b r haodd) hAbox hBbox horder hwitness

end ReverseCarryCertificates
