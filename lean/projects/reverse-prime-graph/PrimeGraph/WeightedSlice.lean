import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact arithmetic for nonlinear weighted slices

Public byline: Dom the Developer.

Algebraic, order-theoretic, and finite-counting results. No machine running-time
bound, bound on the number of slices, or general fast factoring claim is assumed.
-/

namespace PrimeGraph.WeightedSlice

def weightedSum (α β p q : ℤ) : ℤ := α * p + β * q
def weightedDiff (α β p q : ℤ) : ℤ := α * p - β * q
def discriminant (α β L Z : ℤ) : ℤ := L ^ 2 - 4 * α * β * Z

theorem weighted_square_identity (α β p q : ℤ) :
    (α * p - β * q) ^ 2 = (α * p + β * q) ^ 2 - 4 * α * β * (p * q) := by
  ring

theorem discriminant_on_slice (α β p q L : ℤ)
    (hL : α * p + β * q = L) :
    (α * p - β * q) ^ 2 = discriminant α β L (p * q) := by
  rw [← hL]
  exact weighted_square_identity α β p q

theorem product_le_iff_square_ge (α β p q L Z : ℤ)
    (hL : α * p + β * q = L) (hpos : 0 < α * β) :
    p * q ≤ Z ↔ discriminant α β L Z ≤ (α * p - β * q) ^ 2 := by
  have hc : 0 < 4 * α * β := by nlinarith
  have he := discriminant_on_slice α β p q L hL
  unfold discriminant at he ⊢
  constructor
  · intro h
    have hm := (Int.mul_le_mul_left hc).mpr h
    nlinarith only [he, hm]
  · intro h
    apply (Int.mul_le_mul_left hc).mp
    nlinarith only [he, h]

theorem product_le_iff_square_le (α β p q L Z : ℤ)
    (hL : α * p + β * q = L) (hneg : α * β < 0) :
    p * q ≤ Z ↔ (α * p - β * q) ^ 2 ≤ discriminant α β L Z := by
  have hc : 0 < -(4 * α * β) := by nlinarith
  have he := discriminant_on_slice α β p q L hL
  unfold discriminant at he ⊢
  constructor
  · intro h
    have hm := (Int.mul_le_mul_left hc).mpr h
    nlinarith only [he, hm]
  · intro h
    apply (Int.mul_le_mul_left hc).mp
    nlinarith only [he, h]

theorem product_eq_iff_square_eq (α β p q L Z : ℤ)
    (hL : α * p + β * q = L) (hab : α * β ≠ 0) :
    p * q = Z ↔ (α * p - β * q) ^ 2 = discriminant α β L Z := by
  have he := discriminant_on_slice α β p q L hL
  constructor
  · intro h
    simpa only [h] using he
  · intro h
    unfold discriminant at he h
    have hz : (4 * (α * β)) * (p * q - Z) = 0 := by
      nlinarith only [he, h]
    have hc : 4 * (α * β) ≠ 0 := mul_ne_zero (by norm_num) hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)

theorem target_discriminant_nonnegative (α β p q L : ℤ)
    (hL : α * p + β * q = L) :
    0 ≤ discriminant α β L (p * q) := by
  rw [← discriminant_on_slice α β p q L hL]
  exact sq_nonneg _

theorem positive_weights_nonpositive_discriminant (α β p q L Z : ℤ)
    (hL : α * p + β * q = L) (hpos : 0 < α * β)
    (hD : discriminant α β L Z ≤ 0) : p * q ≤ Z := by
  apply (product_le_iff_square_ge α β p q L Z hL hpos).mpr
  exact hD.trans (sq_nonneg _)

theorem opposite_weights_negative_discriminant (α β p q L Z : ℤ)
    (hL : α * p + β * q = L) (hneg : α * β < 0)
    (hD : discriminant α β L Z < 0) : ¬ p * q ≤ Z := by
  intro h
  have hs := (product_le_iff_square_le α β p q L Z hL hneg).mp h
  have hn := sq_nonneg (α * p - β * q)
  omega

theorem reconstruction_numerators (α β p q : ℤ) :
    2 * α * p = weightedSum α β p q + weightedDiff α β p q ∧
    2 * β * q = weightedSum α β p q - weightedDiff α β p q := by
  unfold weightedSum weightedDiff
  constructor <;> ring

/-- Signed reconstruction is sound for either sign of each nonzero weight. -/
theorem signed_reconstruction_sound (α β L S N p q : ℤ)
    (hab : α * β ≠ 0)
    (hp : 2 * α * p = L + S) (hq : 2 * β * q = L - S)
    (hS : S ^ 2 = discriminant α β L N) : p * q = N := by
  have hm : (2 * α * p) * (2 * β * q) = (L + S) * (L - S) := by
    rw [hp, hq]
  unfold discriminant at hS
  have hz : (4 * (α * β)) * (p * q - N) = 0 := by
    nlinarith only [hm, hS]
  have hc : 4 * (α * β) ≠ 0 := mul_ne_zero (by norm_num) hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)

theorem signed_reconstruction_complete (α β p q N : ℤ)
    (hN : p * q = N) :
    ∃ L S : ℤ,
      2 * α * p = L + S ∧ 2 * β * q = L - S ∧
      S ^ 2 = discriminant α β L N := by
  refine ⟨weightedSum α β p q, weightedDiff α β p q, ?_, ?_, ?_⟩
  · exact (reconstruction_numerators α β p q).1
  · exact (reconstruction_numerators α β p q).2
  · unfold weightedDiff weightedSum
    rw [← hN]
    exact weighted_square_identity α β p q

theorem line_parameter_preserves_value (α β Xb Yb k : ℤ) :
    α * (Xb + β * k) + β * (Yb - α * k) = α * Xb + β * Yb := by
  ring

/-- An explicit Bézout witness gives all integer points of a primitive line. -/
theorem line_parameter_complete (α β s t X Y Xb Yb : ℤ)
    (hbez : s * α + t * β = 1)
    (hline : α * X + β * Y = α * Xb + β * Yb) :
    ∃ k : ℤ, X = Xb + β * k ∧ Y = Yb - α * k := by
  let k := t * (X - Xb) - s * (Y - Yb)
  have hz : α * (X - Xb) + β * (Y - Yb) = 0 := by
    nlinarith only [hline]
  have hx : β * k = X - Xb := by
    calc
      β * k = (s * α + t * β) * (X - Xb) -
          s * (α * (X - Xb) + β * (Y - Yb)) := by dsimp [k]; ring
      _ = X - Xb := by rw [hbez, hz]; ring
  have hy : -α * k = Y - Yb := by
    calc
      -α * k = (s * α + t * β) * (Y - Yb) -
          t * (α * (X - Xb) + β * (Y - Yb)) := by dsimp [k]; ring
      _ = Y - Yb := by rw [hbez, hz]; ring
  exact ⟨k, by linarith only [hx], by nlinarith only [hy]⟩

theorem line_parameter_iff (α β s t X Y Xb Yb : ℤ)
    (hbez : s * α + t * β = 1) :
    α * X + β * Y = α * Xb + β * Yb ↔
      ∃ k : ℤ, X = Xb + β * k ∧ Y = Yb - α * k := by
  constructor
  · exact line_parameter_complete α β s t X Y Xb Yb hbez
  · rintro ⟨k, rfl, rfl⟩
    exact line_parameter_preserves_value α β Xb Yb k

theorem carry_substitution_identity (R Xb Yb α β k : ℤ) :
    (Xb + β * k) + R * (Yb - α * k) =
      Xb + R * Yb + (β - R * α) * k := by
  ring

theorem carry_divisibility_iff (m H R Xb Yb α β k : ℤ) :
    m ∣ H - ((Xb + β * k) + R * (Yb - α * k)) ↔
      m ∣ (H - Xb - R * Yb) - (β - R * α) * k := by
  have he : H - ((Xb + β * k) + R * (Yb - α * k)) =
      (H - Xb - R * Yb) - (β - R * α) * k := by ring
  rw [he]

/-- A Bézout inverse converts a primitive congruence to one residue class. -/
theorem primitive_congruence_iff (C M T s r k : ℤ)
    (hbez : s * C + r * M = 1) :
    M ∣ C * k - T ↔ M ∣ k - s * T := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨s * w + r * k, ?_⟩
    calc
      k - s * T = (s * C + r * M) * k - s * T := by rw [hbez]; ring
      _ = s * (C * k - T) + r * M * k := by ring
      _ = M * (s * w + r * k) := by rw [hw]; ring
  · rintro ⟨w, hw⟩
    refine ⟨C * w - r * T, ?_⟩
    have hco : s * C - 1 = -(r * M) := by linarith only [hbez]
    calc
      C * k - T = C * (k - s * T) + (s * C - 1) * T := by ring
      _ = M * (C * w - r * T) := by rw [hw, hco]; ring

theorem primitive_congruence_progression (C M T s r k : ℤ)
    (hbez : s * C + r * M = 1) :
    M ∣ C * k - T ↔ ∃ j : ℤ, k = s * T + M * j := by
  rw [primitive_congruence_iff C M T s r k hbez]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by linarith only [hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by linarith only [hj]⟩

/-- No division occurs here; α',β' may be reduced line coefficients. -/
theorem weighted_difference_progression
    (α β α' β' m P Q Xb Yb k₀ M j : ℤ) :
    α * (P + m * (Xb + β' * (k₀ + M * j))) -
        β * (Q + m * (Yb - α' * (k₀ + M * j))) =
      (α * (P + m * (Xb + β' * k₀)) -
        β * (Q + m * (Yb - α' * k₀))) +
      m * (α * β' + β * α') * M * j := by
  ring

theorem reduced_progression_step (α β α' β' d : ℤ)
    (ha : α = d * α') (hb : β = d * β') :
    α * β' + β * α' = 2 * d * α' * β' := by
  rw [ha, hb]
  ring

/-- Exact square-root bounds are enough; rounding at equality is explicit. -/
theorem square_le_iff_interval (S D w : ℤ)
    (hw : 0 ≤ w) (hlo : w ^ 2 ≤ D) (hhi : D < (w + 1) ^ 2) :
    S ^ 2 ≤ D ↔ -w ≤ S ∧ S ≤ w := by
  constructor
  · intro h
    constructor
    · by_contra hs
      have h₁ : 0 ≤ -S - (w + 1) := by omega
      have h₂ : 0 ≤ -S + (w + 1) := by omega
      have hc := mul_nonneg h₁ h₂
      nlinarith only [h, hhi, hc]
    · by_contra hs
      have h₁ : 0 ≤ S - (w + 1) := by omega
      have h₂ : 0 ≤ S + (w + 1) := by omega
      have hc := mul_nonneg h₁ h₂
      nlinarith only [h, hhi, hc]
  · rintro ⟨h₁, h₂⟩
    have hc := mul_nonneg (show 0 ≤ w - S by omega) (show 0 ≤ w + S by omega)
    nlinarith only [hc, hlo]

theorem square_lt_iff_interval (S D w : ℤ)
    (hw : 0 ≤ w) (hlo : w ^ 2 ≤ D - 1) (hhi : D - 1 < (w + 1) ^ 2) :
    S ^ 2 < D ↔ -w ≤ S ∧ S ≤ w := by
  have he := square_le_iff_interval S (D - 1) w hw hlo hhi
  omega

def linearizedProduct (P Q p q : ℤ) : ℤ :=
  P * Q + Q * (p - P) + P * (q - Q)

theorem linearized_product_identity (P Q p q : ℤ) :
    p * q = linearizedProduct P Q p q + (p - P) * (q - Q) := by
  unfold linearizedProduct
  ring

theorem linearized_le_product (P Q p q : ℤ) (hp : P ≤ p) (hq : Q ≤ q) :
    linearizedProduct P Q p q ≤ p * q := by
  have hc := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
  have he := linearized_product_identity P Q p q
  linarith

theorem base_le_linearized (P Q p q : ℤ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hp : P ≤ p) (hq : Q ≤ q) :
    P * Q ≤ linearizedProduct P Q p q := by
  have h₁ := mul_nonneg hQ (sub_nonneg.mpr hp)
  have h₂ := mul_nonneg hP (sub_nonneg.mpr hq)
  unfold linearizedProduct
  linarith

theorem linearized_le_corner_product (P Q p q P₁ Q₁ : ℤ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : P ≤ p) (hq : Q ≤ q) (hp₁ : p ≤ P₁) (hq₁ : q ≤ Q₁) :
    linearizedProduct P Q p q ≤ P₁ * Q₁ := by
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hp₁ P) hQ
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hq₁ Q) hP
  have h₃ := linearized_le_product P Q P₁ Q₁ (hp.trans hp₁) (hq.trans hq₁)
  unfold linearizedProduct at h₃ ⊢
  linarith

theorem gradient_layer_divisibility (P Q m h N J : ℤ)
    (hN : N = P * Q + m * h) (hJ : m ∣ J - h) :
    m ^ 2 ∣ (P * Q + m * J) - N := by
  obtain ⟨k, hk⟩ := hJ
  refine ⟨k, ?_⟩
  rw [hN]
  calc
    P * Q + m * J - (P * Q + m * h) = m * (J - h) := by ring
    _ = m * (m * k) := by rw [hk]
    _ = m ^ 2 * k := by ring

theorem gradient_map_injective (P Q m : ℤ) (hm : m ≠ 0) :
    Function.Injective (fun J : ℤ => P * Q + m * J) := by
  intro J K h
  apply mul_left_cancel₀ hm
  linarith only [h]

def gradientSlices (P Q m a b h : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (Q * a + P * b)).filter fun J => m ∣ J - h

def productLayers (P Q m a b N : ℤ) : Finset ℤ :=
  (Finset.Icc (P * Q) ((P + m * a) * (Q + m * b))).filter
    fun T => m ^ 2 ∣ T - N

/-- Injection from every enclosing gradient slice to a possible product layer. -/
theorem gradient_slice_count_le_product_layers (P Q m a b h N : ℤ)
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : N = P * Q + m * h) :
    (gradientSlices P Q m a b h).card ≤ (productLayers P Q m a b N).card := by
  have hinj := gradient_map_injective P Q m (ne_of_gt hm)
  have hsub : (gradientSlices P Q m a b h).image (fun J => P * Q + m * J) ⊆
      productLayers P Q m a b N := by
    intro T hT
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hJbox, hJdiv⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hJlo, hJhi⟩ := Finset.mem_Icc.mp hJbox
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · have hw := mul_nonneg (le_of_lt hm) hJlo
        linarith only [hw]
      · have hw := mul_le_mul_of_nonneg_left hJhi (le_of_lt hm)
        have hc := mul_nonneg (mul_nonneg (sq_nonneg m) ha) hb
        nlinarith only [hw, hc]
    · exact gradient_layer_divisibility P Q m h N J hN hJdiv
  calc
    (gradientSlices P Q m a b h).card =
        ((gradientSlices P Q m a b h).image (fun J => P * Q + m * J)).card := by
      symm
      exact Finset.card_image_of_injective _ hinj
    _ ≤ (productLayers P Q m a b N).card := Finset.card_le_card hsub

def productCount (B : Finset (ℤ × ℤ)) (Z : ℤ) : ℕ :=
  (B.filter fun x => x.1 * x.2 ≤ Z).card

def exactProductCount (B : Finset (ℤ × ℤ)) (Z : ℤ) : ℕ :=
  (B.filter fun x => x.1 * x.2 = Z).card

/-- The same finite candidate set B must be used at both thresholds. -/
theorem product_count_split (B : Finset (ℤ × ℤ)) (Z : ℤ) :
    productCount B Z = productCount B (Z - 1) + exactProductCount B Z := by
  have he : B.filter (fun x => x.1 * x.2 ≤ Z) =
      B.filter (fun x => x.1 * x.2 ≤ Z - 1) ∪
      B.filter (fun x => x.1 * x.2 = Z) := by
    ext x
    by_cases hx : x ∈ B
    · simp only [Finset.mem_filter, Finset.mem_union, hx, true_and]
      omega
    · simp [hx]
  have hd : Disjoint (B.filter (fun x => x.1 * x.2 ≤ Z - 1))
      (B.filter (fun x => x.1 * x.2 = Z)) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    omega
  unfold productCount exactProductCount
  rw [he, Finset.card_union_of_disjoint hd]

theorem exact_count_as_difference (B : Finset (ℤ × ℤ)) (Z : ℤ) :
    productCount B Z - productCount B (Z - 1) = exactProductCount B Z := by
  have he := product_count_split B Z
  omega

theorem exact_count_positive_iff (B : Finset (ℤ × ℤ)) (Z : ℤ) :
    0 < exactProductCount B Z ↔ ∃ p q : ℤ, (p, q) ∈ B ∧ p * q = Z := by
  unfold exactProductCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨p, q⟩, h⟩
    exact ⟨p, q, (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
  · rintro ⟨p, q, hB, hN⟩
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨hB, hN⟩⟩

theorem threshold_difference_positive_iff (B : Finset (ℤ × ℤ)) (Z : ℤ) :
    0 < productCount B Z - productCount B (Z - 1) ↔
      ∃ p q : ℤ, (p, q) ∈ B ∧ p * q = Z := by
  rw [exact_count_as_difference]
  exact exact_count_positive_iff B Z

theorem example_14453_certificate :
    (149 : ℤ) * 97 = 14453 ∧
    3 * (149 : ℤ) - 97 = 350 ∧
    (544 : ℤ) ^ 2 = discriminant 3 (-1) 350 14453 ∧
    2 * 3 * (149 : ℤ) = 350 + 544 ∧
    2 * (-1) * (97 : ℤ) = 350 - 544 := by
  norm_num [discriminant]

/-- The actual executable integer square root provides the required bounds. -/
theorem int_sqrt_bounds (D : ℤ) (hD : 0 ≤ D) :
    0 ≤ Int.sqrt D ∧ (Int.sqrt D) ^ 2 ≤ D ∧ D < (Int.sqrt D + 1) ^ 2 := by
  have hloN := Nat.sqrt_le' D.toNat
  have hhiN := Nat.lt_succ_sqrt' D.toNat
  have hlo : (Int.sqrt D) ^ 2 ≤ (D.toNat : ℤ) := by
    unfold Int.sqrt
    exact_mod_cast hloN
  have hhi : (D.toNat : ℤ) < (Int.sqrt D + 1) ^ 2 := by
    unfold Int.sqrt
    exact_mod_cast hhiN
  rw [Int.toNat_of_nonneg hD] at hlo hhi
  exact ⟨Int.sqrt_nonneg D, hlo, hhi⟩

theorem square_le_iff_sqrt_interval (S D : ℤ) (hD : 0 ≤ D) :
    S ^ 2 ≤ D ↔ -Int.sqrt D ≤ S ∧ S ≤ Int.sqrt D := by
  obtain ⟨hw, hlo, hhi⟩ := int_sqrt_bounds D hD
  exact square_le_iff_interval S D (Int.sqrt D) hw hlo hhi

theorem square_lt_iff_sqrt_interval (S D : ℤ) (hD : 0 < D) :
    S ^ 2 < D ↔ -Int.sqrt (D - 1) ≤ S ∧ S ≤ Int.sqrt (D - 1) := by
  obtain ⟨hw, hlo, hhi⟩ := int_sqrt_bounds (D - 1) (by omega)
  exact square_lt_iff_interval S D (Int.sqrt (D - 1)) hw hlo hhi

def apPositiveCount (S δ lo hi jlo jhi : ℤ) : ℕ :=
  (min jhi ((hi - S) / δ) + 1 - max jlo (-((S - lo) / δ))).toNat

/-- A total closed formula, including negative and zero progression steps. -/
def apIntervalCount (S δ lo hi jlo jhi : ℤ) : ℕ :=
  if 0 < δ then apPositiveCount S δ lo hi jlo jhi
  else if δ < 0 then apPositiveCount (-S) (-δ) (-hi) (-lo) jlo jhi
  else if lo ≤ S ∧ S ≤ hi then (jhi + 1 - jlo).toNat else 0

theorem ap_interval_iff_pos (S δ lo hi j : ℤ) (hδ : 0 < δ) :
    lo ≤ S + δ * j ∧ S + δ * j ≤ hi ↔
      -((S - lo) / δ) ≤ j ∧ j ≤ (hi - S) / δ := by
  have hl : -((S - lo) / δ) ≤ j ↔ lo ≤ S + δ * j := by
    calc
      -((S - lo) / δ) ≤ j ↔ -j ≤ (S - lo) / δ := by omega
      _ ↔ (-j) * δ ≤ S - lo := Int.le_ediv_iff_mul_le hδ
      _ ↔ lo ≤ S + δ * j := by constructor <;> intro h <;> nlinarith only [h]
  have hu : j ≤ (hi - S) / δ ↔ S + δ * j ≤ hi := by
    rw [Int.le_ediv_iff_mul_le hδ]
    constructor <;> intro h <;> nlinarith only [h]
  exact (and_congr hl hu).symm

theorem ap_interval_filter_pos (S δ lo hi jlo jhi : ℤ) (hδ : 0 < δ) :
    (Finset.Icc jlo jhi).filter (fun j => lo ≤ S + δ * j ∧ S + δ * j ≤ hi) =
      Finset.Icc (max jlo (-((S - lo) / δ))) (min jhi ((hi - S) / δ)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  rw [ap_interval_iff_pos S δ lo hi j hδ]
  omega

theorem ap_interval_card_pos (S δ lo hi jlo jhi : ℤ) (hδ : 0 < δ) :
    ((Finset.Icc jlo jhi).filter (fun j => lo ≤ S + δ * j ∧ S + δ * j ≤ hi)).card =
      apPositiveCount S δ lo hi jlo jhi := by
  rw [ap_interval_filter_pos S δ lo hi jlo jhi hδ, Int.card_Icc]
  rfl

theorem ap_interval_card_neg (S δ lo hi jlo jhi : ℤ) (hδ : δ < 0) :
    ((Finset.Icc jlo jhi).filter (fun j => lo ≤ S + δ * j ∧ S + δ * j ≤ hi)).card =
      apPositiveCount (-S) (-δ) (-hi) (-lo) jlo jhi := by
  have he : (Finset.Icc jlo jhi).filter (fun j => lo ≤ S + δ * j ∧ S + δ * j ≤ hi) =
      (Finset.Icc jlo jhi).filter (fun j => -hi ≤ -S + -δ * j ∧ -S + -δ * j ≤ -lo) := by
    apply Finset.filter_congr
    intro j hj
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith only [h₁, h₂]
  rw [he]
  exact ap_interval_card_pos (-S) (-δ) (-hi) (-lo) jlo jhi (by omega)

theorem ap_interval_count_correct (S δ lo hi jlo jhi : ℤ) :
    ((Finset.Icc jlo jhi).filter (fun j => lo ≤ S + δ * j ∧ S + δ * j ≤ hi)).card =
      apIntervalCount S δ lo hi jlo jhi := by
  by_cases hp : 0 < δ
  · simp only [apIntervalCount, hp, ↓reduceIte]
    exact ap_interval_card_pos S δ lo hi jlo jhi hp
  · by_cases hn : δ < 0
    · simp only [apIntervalCount, hp, hn, ↓reduceIte]
      exact ap_interval_card_neg S δ lo hi jlo jhi hn
    · have hz : δ = 0 := by omega
      subst δ
      by_cases hc : lo ≤ S ∧ S ≤ hi <;> simp [apIntervalCount, hc, Int.card_Icc]

def apSquareLeCount (S δ D jlo jhi : ℤ) : ℕ :=
  if D < 0 then 0 else apIntervalCount S δ (-Int.sqrt D) (Int.sqrt D) jlo jhi

def apSquareGeCount (S δ D jlo jhi : ℤ) : ℕ :=
  if D ≤ 0 then (jhi + 1 - jlo).toNat
  else (jhi + 1 - jlo).toNat -
    apIntervalCount S δ (-Int.sqrt (D - 1)) (Int.sqrt (D - 1)) jlo jhi

theorem ap_square_le_count_correct (S δ D jlo jhi : ℤ) :
    ((Finset.Icc jlo jhi).filter (fun j => (S + δ * j) ^ 2 ≤ D)).card =
      apSquareLeCount S δ D jlo jhi := by
  by_cases hD : D < 0
  · have he : ∀ j : ℤ, ¬ (S + δ * j) ^ 2 ≤ D := by
      intro j hj
      have hs := sq_nonneg (S + δ * j)
      omega
    simp [apSquareLeCount, hD, he]
  · have he : (Finset.Icc jlo jhi).filter (fun j => (S + δ * j) ^ 2 ≤ D) =
        (Finset.Icc jlo jhi).filter
          (fun j => -Int.sqrt D ≤ S + δ * j ∧ S + δ * j ≤ Int.sqrt D) := by
      apply Finset.filter_congr
      intro j hj
      exact square_le_iff_sqrt_interval (S + δ * j) D (by omega)
    rw [he, ap_interval_count_correct]
    simp only [apSquareLeCount, hD, ↓reduceIte]

theorem ap_square_ge_count_correct (S δ D jlo jhi : ℤ) :
    ((Finset.Icc jlo jhi).filter (fun j => D ≤ (S + δ * j) ^ 2)).card =
      apSquareGeCount S δ D jlo jhi := by
  by_cases hD : D ≤ 0
  · have he : ∀ j : ℤ, D ≤ (S + δ * j) ^ 2 := fun j => hD.trans (sq_nonneg _)
    simp [apSquareGeCount, hD, he, Int.card_Icc]
  · let f : ℤ → Prop := fun j =>
      -Int.sqrt (D - 1) ≤ S + δ * j ∧ S + δ * j ≤ Int.sqrt (D - 1)
    have he : (Finset.Icc jlo jhi).filter (fun j => D ≤ (S + δ * j) ^ 2) =
        (Finset.Icc jlo jhi).filter (fun j => ¬ f j) := by
      apply Finset.filter_congr
      intro j hj
      have hs := square_lt_iff_sqrt_interval (S + δ * j) D (by omega)
      dsimp [f]
      omega
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc jlo jhi) f
    have hf : ((Finset.Icc jlo jhi).filter f).card =
        apIntervalCount S δ (-Int.sqrt (D - 1)) (Int.sqrt (D - 1)) jlo jhi :=
      ap_interval_count_correct S δ (-Int.sqrt (D - 1)) (Int.sqrt (D - 1)) jlo jhi
    rw [he]
    simp only [apSquareGeCount, hD, ↓reduceIte]
    rw [Int.card_Icc] at hc
    omega

theorem opposite_weight_slice_count
    (p q : ℤ → ℤ) (α β L S δ Z jlo jhi : ℤ)
    (hneg : α * β < 0)
    (hL : ∀ j ∈ Finset.Icc jlo jhi, α * p j + β * q j = L)
    (hS : ∀ j ∈ Finset.Icc jlo jhi, α * p j - β * q j = S + δ * j) :
    ((Finset.Icc jlo jhi).filter (fun j => p j * q j ≤ Z)).card =
      apSquareLeCount S δ (discriminant α β L Z) jlo jhi := by
  have he : (Finset.Icc jlo jhi).filter (fun j => p j * q j ≤ Z) =
      (Finset.Icc jlo jhi).filter (fun j => (S + δ * j) ^ 2 ≤ discriminant α β L Z) := by
    apply Finset.filter_congr
    intro j hj
    rw [product_le_iff_square_le α β (p j) (q j) L Z (hL j hj) hneg, hS j hj]
  rw [he]
  exact ap_square_le_count_correct S δ (discriminant α β L Z) jlo jhi

theorem same_sign_weight_slice_count
    (p q : ℤ → ℤ) (α β L S δ Z jlo jhi : ℤ)
    (hpos : 0 < α * β)
    (hL : ∀ j ∈ Finset.Icc jlo jhi, α * p j + β * q j = L)
    (hS : ∀ j ∈ Finset.Icc jlo jhi, α * p j - β * q j = S + δ * j) :
    ((Finset.Icc jlo jhi).filter (fun j => p j * q j ≤ Z)).card =
      apSquareGeCount S δ (discriminant α β L Z) jlo jhi := by
  have he : (Finset.Icc jlo jhi).filter (fun j => p j * q j ≤ Z) =
      (Finset.Icc jlo jhi).filter (fun j => discriminant α β L Z ≤ (S + δ * j) ^ 2) := by
    apply Finset.filter_congr
    intro j hj
    rw [product_le_iff_square_ge α β (p j) (q j) L Z (hL j hj) hpos, hS j hj]
  rw [he]
  exact ap_square_ge_count_correct S δ (discriminant α β L Z) jlo jhi

def signedCandidate (α β L S : ℤ) : ℤ × ℤ :=
  ((L + S) / (2 * α), (L - S) / (2 * β))

/-- Two explicit candidates computed from N and an exact weighted value. -/
def weightedCandidates (N α β L : ℤ) : Finset (ℤ × ℤ) :=
  {signedCandidate α β L (Int.sqrt (discriminant α β L N)),
   signedCandidate α β L (-Int.sqrt (discriminant α β L N))}

theorem factor_eq_signed_candidate (α β p q L : ℤ)
    (ha : α ≠ 0) (hb : β ≠ 0) (hL : α * p + β * q = L) :
    (p, q) = signedCandidate α β L (α * p - β * q) := by
  apply Prod.ext
  · dsimp [signedCandidate]
    symm
    apply Int.ediv_eq_of_eq_mul_right (mul_ne_zero (by norm_num) ha)
    rw [← hL]
    ring
  · dsimp [signedCandidate]
    symm
    apply Int.ediv_eq_of_eq_mul_right (mul_ne_zero (by norm_num) hb)
    rw [← hL]
    ring

/-- A true weighted value produces the true ordered factors among at most two candidates. -/
theorem weighted_candidates_complete (N α β p q L : ℤ)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hN : p * q = N) (hL : α * p + β * q = L) :
    (p, q) ∈ weightedCandidates N α β L := by
  let S := α * p - β * q
  let D := discriminant α β L N
  have hS : S * S = D := by
    have he := discriminant_on_slice α β p q L hL
    rw [hN] at he
    dsimp [S, D]
    nlinarith only [he]
  have hr : Int.sqrt D * Int.sqrt D = D :=
    (Int.exists_mul_self D).mp ⟨S, hS⟩
  have hz : (Int.sqrt D - S) * (Int.sqrt D + S) = 0 := by
    nlinarith only [hr, hS]
  have hpq : (p, q) = signedCandidate α β L S :=
    factor_eq_signed_candidate α β p q L ha hb hL
  change (p, q) ∈ {signedCandidate α β L (Int.sqrt D),
    signedCandidate α β L (-Int.sqrt D)}
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases mul_eq_zero.mp hz with h | h
  · have he : Int.sqrt D = S := by linarith only [h]
    exact Or.inl (by simpa only [he] using hpq)
  · have he : -Int.sqrt D = S := by linarith only [h]
    exact Or.inr (by simpa only [he] using hpq)

theorem weighted_candidates_card_le_two (N α β L : ℤ) :
    (weightedCandidates N α β L).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

def verifiedWeightedCandidates (N α β L : ℤ) : Finset (ℤ × ℤ) :=
  (weightedCandidates N α β L).filter fun x => x.1 * x.2 = N

theorem verified_weighted_candidates_sound (N α β L p q : ℤ)
    (h : (p, q) ∈ verifiedWeightedCandidates N α β L) : p * q = N :=
  (Finset.mem_filter.mp h).2

theorem verified_weighted_candidates_complete (N α β p q L : ℤ)
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hN : p * q = N) (hL : α * p + β * q = L) :
    (p, q) ∈ verifiedWeightedCandidates N α β L := by
  apply Finset.mem_filter.mpr
  exact ⟨weighted_candidates_complete N α β p q L ha hb hN hL, hN⟩

end PrimeGraph.WeightedSlice
