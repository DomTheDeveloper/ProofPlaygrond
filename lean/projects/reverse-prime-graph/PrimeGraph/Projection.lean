import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact local projection arithmetic
Public byline: Dom the Developer.
These arithmetic statements concern a supplied rectangle and carry relation.
The external fixed-dimensional ILP theorem is not an axiom of this file.
No general polynomial factoring result is asserted here.
-/
namespace PrimeGraph.Projection

def Aligned (D phase J : ℤ) : Prop := D ∣ J - phase
instance (D phase J : ℤ) : Decidable (Aligned D phase J) :=
  inferInstanceAs (Decidable (D ∣ J - phase))
def alignedValues (D phase lo hi : ℤ) : Finset ℤ :=
  (Finset.Icc lo hi).filter (Aligned D phase)
def alignedCount (D phase lo hi : ℤ) : ℤ :=
  (hi - phase) / D - (lo - 1 - phase) / D

theorem mem_alignedValues (D phase lo hi J : ℤ) :
    J ∈ alignedValues D phase lo hi ↔ lo ≤ J ∧ J ≤ hi ∧ Aligned D phase J := by
  simp only [alignedValues, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩

theorem aligned_iff_parameter (D phase J : ℤ) :
    Aligned D phase J ↔ ∃ k : ℤ, J = phase + D * k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

theorem carry_implies_projection
    (m D R H X Y alpha beta : ℤ)
    (hDm : D ∣ m) (hDdir : D ∣ alpha * R - beta)
    (hcarry : m ∣ X + R * Y - H) :
    Aligned D (alpha * H) (alpha * X + beta * Y) := by
  have h₁ : D ∣ alpha * (X + R * Y - H) :=
    dvd_mul_of_dvd_right (dvd_trans hDm hcarry) alpha
  have h₂ : D ∣ (alpha * R - beta) * Y := dvd_mul_of_dvd_left hDdir Y
  have h := Int.dvd_sub h₁ h₂
  unfold Aligned
  have he : alpha * X + beta * Y - alpha * H =
      alpha * (X + R * Y - H) - (alpha * R - beta) * Y := by ring
  rw [he]
  exact h

theorem carry_implies_gcd_projection
    (m R H X Y alpha beta : ℤ)
    (hcarry : m ∣ X + R * Y - H) :
    Aligned (Int.gcd m (alpha * R - beta)) (alpha * H)
      (alpha * X + beta * Y) := by
  exact carry_implies_projection m _ R H X Y alpha beta
    (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hcarry

theorem parameter_in_interval_iff (D phase lo hi k : ℤ) (hD : 0 < D) :
    lo ≤ phase + D * k ∧ phase + D * k ≤ hi ↔
      (lo - 1 - phase) / D < k ∧ k ≤ (hi - phase) / D := by
  rw [Int.ediv_lt_iff_lt_mul hD, Int.le_ediv_iff_mul_le hD]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- Counts aligned VALUES, not compatible lattice points. -/
theorem alignedValues_card (D phase lo hi : ℤ) (hD : 0 < D) :
    (alignedValues D phase lo hi).card = (alignedCount D phase lo hi).toNat := by
  have hcard :
      (Finset.Ioc ((lo - 1 - phase) / D) ((hi - phase) / D)).card =
        (alignedValues D phase lo hi).card := by
    apply Finset.card_bij (fun k _ => phase + D * k)
    · intro k hk
      have hk' := Finset.mem_Ioc.mp hk
      have hb := (parameter_in_interval_iff D phase lo hi k hD).mpr hk'
      exact (mem_alignedValues D phase lo hi _).mpr
        ⟨hb.1, hb.2, (aligned_iff_parameter D phase _).mpr ⟨k, rfl⟩⟩
    · intro i hi j hj hij
      have he : D * i = D * j := by linarith
      exact mul_left_cancel₀ (ne_of_gt hD) he
    · intro J hJ
      obtain ⟨hlo, hhi, ha⟩ := (mem_alignedValues D phase lo hi J).mp hJ
      obtain ⟨k, rfl⟩ := (aligned_iff_parameter D phase J).mp ha
      exact ⟨k, Finset.mem_Ioc.mpr
        ((parameter_in_interval_iff D phase lo hi k hD).mp ⟨hlo, hhi⟩), rfl⟩
  rw [← hcard, Int.card_Ioc]
  rfl

theorem alignedCount_nonneg (D phase lo hi : ℤ) (hD : 0 < D) (hbox : lo ≤ hi) :
    0 ≤ alignedCount D phase lo hi := by
  have h : (lo - 1 - phase) / D ≤ (hi - phase) / D :=
    Int.ediv_le_ediv (by omega) (by omega)
  simp only [alignedCount]
  omega

def Predecessor (D phase lo P : ℤ) : Prop :=
  Aligned D phase P ∧ lo - D ≤ P ∧ P ≤ lo - 1

theorem predecessor_quotient (D phase lo z : ℤ) (hD : 0 < D)
    (hlo : lo - D ≤ phase + D * z) (hhi : phase + D * z ≤ lo - 1) :
    (lo - 1 - phase) / D = z := by
  apply (Int.ediv_eq_iff_of_pos hD).mpr
  constructor <;> nlinarith

theorem predecessor_exists (D phase lo : ℤ) (hD : 0 < D) :
    ∃ P, Predecessor D phase lo P := by
  let z := (lo - 1 - phase) / D
  have hz := (Int.ediv_eq_iff_of_pos hD).mp (show (lo - 1 - phase) / D = z from rfl)
  refine ⟨phase + D * z, ?_⟩
  refine ⟨(aligned_iff_parameter D phase _).mpr ⟨z, rfl⟩, ?_, ?_⟩ <;> nlinarith

theorem alignedCount_le_iff_predecessor
    (D phase lo hi K P : ℤ) (hD : 0 < D)
    (hP : Predecessor D phase lo P) :
    alignedCount D phase lo hi ≤ K ↔ hi ≤ P + (K + 1) * D - 1 := by
  obtain ⟨ha, hlo, hhi⟩ := hP
  obtain ⟨z, rfl⟩ := (aligned_iff_parameter D phase P).mp ha
  have hz := predecessor_quotient D phase lo z hD hlo hhi
  simp only [alignedCount, hz]
  have he : (hi - phase) / D - z ≤ K ↔ (hi - phase) / D ≤ K + z := by omega
  rw [he, Int.ediv_le_iff_le_mul hD]
  constructor <;> intro h <;> nlinarith

theorem alignedCount_cutoff_exists (D phase lo hi K : ℤ) (hD : 0 < D) :
    alignedCount D phase lo hi ≤ K ↔
      ∃ z : ℤ, lo - D ≤ phase + D * z ∧ phase + D * z ≤ lo - 1 ∧
        hi ≤ phase + D * z + (K + 1) * D - 1 := by
  constructor
  · intro hc
    obtain ⟨P, hp⟩ := predecessor_exists D phase lo hD
    obtain ⟨z, hz⟩ := (aligned_iff_parameter D phase P).mp hp.1
    refine ⟨z, ?_, ?_, ?_⟩
    · simpa only [← hz] using hp.2.1
    · simpa only [← hz] using hp.2.2
    · simpa only [← hz] using
        (alignedCount_le_iff_predecessor D phase lo hi K P hD hp).mp hc
  · rintro ⟨z, hlo, hhi, hu⟩
    apply (alignedCount_le_iff_predecessor D phase lo hi K (phase + D * z) hD
      ⟨(aligned_iff_parameter D phase _).mpr ⟨z, rfl⟩, hlo, hhi⟩).mpr
    exact hu

theorem cutoff_width_bound (D phase lo hi K : ℤ) (hD : 0 < D)
    (hcut : alignedCount D phase lo hi ≤ K) :
    hi - lo ≤ (K + 1) * D - 2 := by
  obtain ⟨z, hlo, hhi, hu⟩ := (alignedCount_cutoff_exists D phase lo hi K hD).mp hcut
  linarith

theorem alignedValues_mono
    (D D' phase phase' lo lo' hi hi' : ℤ)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hdiv : D ∣ D') (hphase : D ∣ phase' - phase) :
    alignedValues D' phase' lo' hi' ⊆ alignedValues D phase lo hi := by
  intro J hJ
  obtain ⟨hl, hu, ha⟩ := (mem_alignedValues D' phase' lo' hi' J).mp hJ
  apply (mem_alignedValues D phase lo hi J).mpr
  refine ⟨le_trans hlo hl, le_trans hu hhi, ?_⟩
  have h := Int.dvd_add (dvd_trans hdiv ha) hphase
  unfold Aligned
  convert h using 1; ring

theorem alignedValues_card_mono
    (D D' phase phase' lo lo' hi hi' : ℤ)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hdiv : D ∣ D') (hphase : D ∣ phase' - phase) :
    (alignedValues D' phase' lo' hi').card ≤ (alignedValues D phase lo hi).card :=
  Finset.card_le_card (alignedValues_mono D D' phase phase' lo lo' hi hi'
    hlo hhi hdiv hphase)

theorem alignedValues_card_scale_le
    (D D' phase lo hi d : ℤ) (hd : 0 < d) (hdiv : D' ∣ d * D) :
    (alignedValues D phase lo hi).card ≤
      (alignedValues D' (d * phase) (d * lo) (d * hi)).card := by
  apply Finset.card_le_card_of_injOn (fun J => d * J)
  · intro J hJ
    obtain ⟨hl, hu, ha⟩ := (mem_alignedValues D phase lo hi J).mp hJ
    apply (mem_alignedValues D' (d * phase) (d * lo) (d * hi) (d * J)).mpr
    refine ⟨mul_le_mul_of_nonneg_left hl (le_of_lt hd),
      mul_le_mul_of_nonneg_left hu (le_of_lt hd), ?_⟩
    obtain ⟨k, hk⟩ := ha
    have hmul : D' ∣ (d * D) * k := dvd_mul_of_dvd_left hdiv k
    unfold Aligned
    have he : d * J - d * phase = (d * D) * k := by
      calc
        _ = d * (J - phase) := by ring
        _ = d * (D * k) := by rw [hk]
        _ = _ := by ring
    rw [he]
    exact hmul
  · intro i hi j hj hij
    exact mul_left_cancel₀ (ne_of_gt hd) hij

theorem scaled_gcd_dvd (m F d : ℤ) :
    (Int.gcd m (d * F) : ℤ) ∣ d * (Int.gcd m F : ℤ) := by
  rw [Int.gcd_eq_gcd_ab m F]
  have hm : (Int.gcd m (d * F) : ℤ) ∣ d * m * Int.gcdA m F :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left m (d * F)) d) _
  have hf : (Int.gcd m (d * F) : ℤ) ∣ d * F * Int.gcdB m F :=
    dvd_mul_of_dvd_left (Int.gcd_dvd_right m (d * F)) _
  convert Int.dvd_add hm hf using 1; ring

theorem common_scaling_card_dominance
    (m F phase lo hi d : ℤ) (hd : 0 < d) :
    (alignedValues (Int.gcd m F) phase lo hi).card ≤
      (alignedValues (Int.gcd m (d * F)) (d * phase) (d * lo) (d * hi)).card :=
  alignedValues_card_scale_le _ _ phase lo hi d hd (scaled_gcd_dvd m F d)

def branchLo (negative : Bool) (b beta : ℤ) : ℤ :=
  if negative then beta * b else 0

def branchHi (negative : Bool) (a b alpha beta : ℤ) : ℤ :=
  if negative then alpha * a else alpha * a + beta * b

def signedCoefficientBounds (negative : Bool) (D beta : ℤ) : Prop :=
  if negative then -(D - 1) ≤ beta ∧ beta ≤ -1 else 1 ≤ beta ∧ beta ≤ D - 1

def Canonical (negative : Bool) (D R alpha beta : ℤ) : Prop :=
  1 ≤ alpha ∧ alpha ≤ D - 1 ∧ signedCoefficientBounds negative D beta ∧
    Odd alpha ∧ D ∣ R * alpha - beta

/-- Three integer variables; all displayed constraints are linear for fixed inputs. -/
def ThreeVariableCutoff
    (negative : Bool) (D R H a b K A k z : ℤ) : Prop :=
  let alpha := 2 * A + 1
  let beta := R * alpha - D * k
  let lo := branchLo negative b beta
  let hi := branchHi negative a b alpha beta
  let P := alpha * H + D * z
  1 ≤ alpha ∧ alpha ≤ D - 1 ∧ signedCoefficientBounds negative D beta ∧
    lo - D ≤ P ∧ P ≤ lo - 1 ∧ hi ≤ P + (K + 1) * D - 1

/-- Arithmetic equivalence only: no complexity oracle or algorithm is postulated. -/
theorem three_variable_cutoff_iff
    (negative : Bool) (D R H a b K : ℤ) (hD : 0 < D) :
    (∃ alpha beta : ℤ, Canonical negative D R alpha beta ∧
      alignedCount D (alpha * H) (branchLo negative b beta)
        (branchHi negative a b alpha beta) ≤ K) ↔
      ∃ A k z : ℤ, ThreeVariableCutoff negative D R H a b K A k z := by
  constructor
  · rintro ⟨alpha, beta, ⟨ha₁, ha₂, hb, ho, hd⟩, hc⟩
    obtain ⟨A, hA⟩ := ho
    have hA' : alpha = 2 * A + 1 := by nlinarith
    obtain ⟨k, hk⟩ := hd
    have hbeta : beta = R * (2 * A + 1) - D * k := by
      rw [hA'] at hk
      linarith
    obtain ⟨z, hz₁, hz₂, hz₃⟩ :=
      (alignedCount_cutoff_exists D (alpha * H) (branchLo negative b beta)
        (branchHi negative a b alpha beta) K hD).mp hc
    refine ⟨A, k, z, ?_⟩
    simp only [ThreeVariableCutoff]
    simpa only [hA', hbeta] using And.intro ha₁
      (And.intro ha₂ (And.intro hb (And.intro hz₁ (And.intro hz₂ hz₃))))
  · rintro ⟨A, k, z, h⟩
    simp only [ThreeVariableCutoff] at h
    obtain ⟨ha₁, ha₂, hb, hz₁, hz₂, hz₃⟩ := h
    refine ⟨2 * A + 1, R * (2 * A + 1) - D * k, ?_, ?_⟩
    · refine ⟨ha₁, ha₂, hb, ⟨A, by ring⟩, ?_⟩
      exact ⟨k, by ring⟩
    · apply (alignedCount_cutoff_exists D ((2 * A + 1) * H)
        (branchLo negative b (R * (2 * A + 1) - D * k))
        (branchHi negative a b (2 * A + 1) (R * (2 * A + 1) - D * k)) K hD).mpr
      exact ⟨z, hz₁, hz₂, hz₃⟩

theorem alignedValues_phase_shift (D phase lo hi t : ℤ) :
    alignedValues D (phase + D * t) lo hi = alignedValues D phase lo hi := by
  ext J
  simp only [mem_alignedValues]
  have he : Aligned D (phase + D * t) J ↔ Aligned D phase J := by
    unfold Aligned
    constructor
    · intro h
      have h' := Int.dvd_add h (dvd_mul_right D t)
      convert h' using 1; ring
    · intro h
      have h' := Int.dvd_sub h (dvd_mul_right D t)
      convert h' using 1; ring
  rw [he]

theorem modulus_one_count (phase lo hi : ℤ) :
    alignedCount 1 phase lo hi = hi - lo + 1 := by
  simp only [alignedCount, Int.ediv_one]
  ring

theorem concrete_projection_count :
    alignedCount 16 0 (-5) 15 = 1 := by decide

theorem concrete_one_weight_count :
    alignedCount 16 0 0 30 = 2 := by decide

/-- Enclosing interval for arbitrary signs of both integer coefficients. -/
def enclosingLo (a b alpha beta : ℤ) : ℤ :=
  min 0 (alpha * a) + min 0 (beta * b)
def enclosingHi (a b alpha beta : ℤ) : ℤ :=
  max 0 (alpha * a) + max 0 (beta * b)

theorem scaled_coordinate_bounds (c a x : ℤ) (hx : 0 ≤ x) (hxa : x ≤ a) :
    min 0 (c * a) ≤ c * x ∧ c * x ≤ max 0 (c * a) := by
  by_cases hc : 0 ≤ c
  · exact ⟨le_trans (min_le_left _ _) (mul_nonneg hc hx),
      le_trans (mul_le_mul_of_nonneg_left hxa hc) (le_max_right _ _)⟩
  · have hc' : c ≤ 0 := by omega
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hxa hc'),
      le_trans (mul_nonpos_of_nonpos_of_nonneg hc' hx) (le_max_left _ _)⟩

theorem projection_enclosure (a b alpha beta X Y : ℤ)
    (hX : 0 ≤ X) (hXa : X ≤ a) (hY : 0 ≤ Y) (hYb : Y ≤ b) :
    enclosingLo a b alpha beta ≤ alpha * X + beta * Y ∧
      alpha * X + beta * Y ≤ enclosingHi a b alpha beta := by
  have hx := scaled_coordinate_bounds alpha a X hX hXa
  have hy := scaled_coordinate_bounds beta b Y hY hYb
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem projected_value_mem
    (m D R H a b alpha beta X Y : ℤ)
    (hDm : D ∣ m) (hDdir : D ∣ alpha * R - beta)
    (hcarry : m ∣ X + R * Y - H)
    (hX : 0 ≤ X) (hXa : X ≤ a) (hY : 0 ≤ Y) (hYb : Y ≤ b) :
    alpha * X + beta * Y ∈ alignedValues D (alpha * H)
      (enclosingLo a b alpha beta) (enclosingHi a b alpha beta) := by
  have hb := projection_enclosure a b alpha beta X Y hX hXa hY hYb
  exact (mem_alignedValues _ _ _ _ _).mpr
    ⟨hb.1, hb.2, carry_implies_projection m D R H X Y alpha beta hDm hDdir hcarry⟩

theorem gcd_modulus_pos (m F : ℤ) (hm : m ≠ 0) :
    (0 : ℤ) < (Int.gcd m F : ℤ) := by
  have hn : Int.gcd m F ≠ 0 := by
    intro hz
    have hmz : m = 0 := by simpa [hz] using Int.gcd_dvd_left m F
    exact hm hmz
  omega

/-- Every integer one-weight direction separates these two genuine carry points. -/
theorem concrete_every_one_weight_ge_two (t : ℤ) :
    2 ≤ alignedCount (Int.gcd (16 : ℤ) (5 - t)) 0
      (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t) := by
  let D : ℤ := Int.gcd (16 : ℤ) (5 - t)
  have hDm : D ∣ 16 := Int.gcd_dvd_left _ _
  have hDdir : D ∣ 1 * 5 - t := by simpa only [one_mul] using Int.gcd_dvd_right (16 : ℤ) (5 - t)
  have h₀ : (0 : ℤ) ∈ alignedValues D 0 (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t) := by
    simpa only [mul_zero, add_zero] using
      projected_value_mem 16 D 5 0 5 5 1 t 0 0 hDm hDdir
        (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₁ : 1 + t * 3 ∈ alignedValues D 0 (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t) := by
    simpa only [mul_zero, mul_one] using
      projected_value_mem 16 D 5 0 5 5 1 t 1 3 hDm hDdir
        (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : (0 : ℤ) ≠ 1 + t * 3 := by omega
  have hc := Finset.one_lt_card.mpr ⟨0, h₀, 1 + t * 3, h₁, hne⟩
  have hD : 0 < D := gcd_modulus_pos 16 (5 - t) (by decide)
  rw [alignedValues_card D 0 (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t) hD] at hc
  change 2 ≤ alignedCount D 0 (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t)
  omega

theorem concrete_one_weight_attains_two :
    alignedCount (Int.gcd (16 : ℤ) (5 - 5)) 0
      (enclosingLo 5 5 1 5) (enclosingHi 5 5 1 5) = 2 := by decide

theorem concrete_two_weight_attains_one :
    alignedCount (Int.gcd (16 : ℤ) (3 * 5 - (-1))) 0
      (enclosingLo 5 5 3 (-1)) (enclosingHi 5 5 3 (-1)) = 1 := by decide

/-- A strict local improvement over ALL integer one-weight choices. -/
theorem concrete_strict_improvement (t : ℤ) :
    alignedCount (Int.gcd (16 : ℤ) (3 * 5 - (-1))) 0
      (enclosingLo 5 5 3 (-1)) (enclosingHi 5 5 3 (-1)) <
    alignedCount (Int.gcd (16 : ℤ) (5 - t)) 0
      (enclosingLo 5 5 1 t) (enclosingHi 5 5 1 t) := by
  rw [concrete_two_weight_attains_one]
  have h := concrete_every_one_weight_ge_two t
  omega

/-- Odd ratio and even modulus force the encoded second coefficient odd. -/
theorem encoded_coefficients_odd (A r d k : ℤ) :
    Odd (2 * A + 1) ∧ Odd ((2 * r + 1) * (2 * A + 1) - (2 * d) * k) := by
  refine ⟨⟨A, by ring⟩, ⟨2 * r * A + r + A - d * k, ?_⟩⟩
  ring


/-- The original local objective, with its actual gcd modulus. -/
def directionCount (m R H a b alpha beta : ℤ) : ℤ :=
  alignedCount (Int.gcd m (alpha * R - beta)) (alpha * H)
    (enclosingLo a b alpha beta) (enclosingHi a b alpha beta)

theorem gcd_two_odd_one (F : ℤ) (hF : Odd F) : Int.gcd 2 F = 1 := by
  obtain ⟨t, ht⟩ := hF
  have h₁ := Int.gcd_dvd_right (2 : ℤ) F
  have h₂ : (Int.gcd (2 : ℤ) F : ℤ) ∣ 2 * t :=
    dvd_mul_of_dvd_left (Int.gcd_dvd_left (2 : ℤ) F) t
  have h := Int.dvd_sub h₁ h₂
  have he : F - 2 * t = 1 := by omega
  rw [he] at h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)

theorem gcd_dyadic_odd_one (r : ℕ) (F : ℤ) (hF : Odd F) :
    Int.gcd ((2 : ℤ) ^ r) F = 1 :=
  Int.gcd_pow_left_of_gcd_eq_one (gcd_two_odd_one F hF)

theorem opposite_parity_direction_odd (R alpha beta : ℤ) (hR : Odd R)
    (hop : (Even alpha ∧ Odd beta) ∨ (Odd alpha ∧ Even beta)) :
    Odd (alpha * R - beta) := by
  obtain ⟨r, rfl⟩ := hR
  rcases hop with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨2 * a * r + a - b - 1, by ring⟩
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨2 * a * r + a + r - b, by ring⟩

theorem coordinate_width (c a : ℤ) (ha : 0 ≤ a) :
    max 0 (c * a) - min 0 (c * a) = |c| * a := by
  by_cases hc : 0 ≤ c
  · have hca := mul_nonneg hc ha
    rw [max_eq_right hca, min_eq_left hca, abs_of_nonneg hc]
    ring
  · have hc' : c ≤ 0 := by omega
    have hca := mul_nonpos_of_nonpos_of_nonneg hc' ha
    rw [max_eq_left hca, min_eq_right hca, abs_of_nonpos hc']
    ring

theorem projection_width (a b alpha beta : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    enclosingHi a b alpha beta - enclosingLo a b alpha beta =
      |alpha| * a + |beta| * b := by
  unfold enclosingLo enclosingHi
  calc
    _ = (max 0 (alpha * a) - min 0 (alpha * a)) +
        (max 0 (beta * b) - min 0 (beta * b)) := by ring
    _ = _ := by rw [coordinate_width alpha a ha, coordinate_width beta b hb]

theorem directionCount_eq_width_of_gcd_one (m R H a b alpha beta : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : Int.gcd m (alpha * R - beta) = 1) :
    directionCount m R H a b alpha beta = |alpha| * a + |beta| * b + 1 := by
  unfold directionCount
  rw [hg]
  change alignedCount 1 _ _ _ = _
  rw [modulus_one_count, projection_width a b alpha beta ha hb]

theorem opposite_parity_lower_bound (r : ℕ) (R H a b alpha beta : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hane : alpha ≠ 0) (hbne : beta ≠ 0)
    (hop : (Even alpha ∧ Odd beta) ∨ (Odd alpha ∧ Even beta)) :
    a + b + 1 ≤ directionCount ((2 : ℤ) ^ r) R H a b alpha beta := by
  have hg := gcd_dyadic_odd_one r (alpha * R - beta)
    (opposite_parity_direction_odd R alpha beta hR hop)
  rw [directionCount_eq_width_of_gcd_one _ _ _ _ _ _ _ ha hb hg]
  have hap : 0 < |alpha| := abs_pos.mpr hane
  have hbp : 0 < |beta| := abs_pos.mpr hbne
  have hα : (1 : ℤ) ≤ |alpha| := by omega
  have hβ : (1 : ℤ) ≤ |beta| := by omega
  have h₁ := mul_le_mul_of_nonneg_right hα ha
  have h₂ := mul_le_mul_of_nonneg_right hβ hb
  linarith

theorem alignedCount_le_interval_size (D phase lo hi : ℤ)
    (hD : 0 < D) (hbox : lo ≤ hi) : alignedCount D phase lo hi ≤ hi - lo + 1 := by
  have hc : (alignedValues D phase lo hi).card ≤ (Finset.Icc lo hi).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [alignedValues_card D phase lo hi hD, Int.card_Icc] at hc
  have hn := alignedCount_nonneg D phase lo hi hD hbox
  omega

theorem enclosingLo_le_zero (a b alpha beta : ℤ) : enclosingLo a b alpha beta ≤ 0 := by
  have h := add_le_add (min_le_left 0 (alpha * a)) (min_le_left 0 (beta * b))
  simpa [enclosingLo] using h

theorem enclosingHi_nonneg (a b alpha beta : ℤ) : 0 ≤ enclosingHi a b alpha beta := by
  have h := add_le_add (le_max_left 0 (alpha * a)) (le_max_left 0 (beta * b))
  simpa [enclosingHi] using h

theorem directionCount_nonneg (m R H a b alpha beta : ℤ) (hm : m ≠ 0) :
    0 ≤ directionCount m R H a b alpha beta :=
  alignedCount_nonneg _ _ _ _ (gcd_modulus_pos m _ hm)
    (le_trans (enclosingLo_le_zero _ _ _ _) (enclosingHi_nonneg _ _ _ _))

theorem one_one_upper_bound (m R H a b : ℤ) (hm : m ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : directionCount m R H a b 1 1 ≤ a + b + 1 := by
  have h := alignedCount_le_interval_size (Int.gcd m (1 * R - 1)) (1 * H)
    (enclosingLo a b 1 1) (enclosingHi a b 1 1) (gcd_modulus_pos m _ hm)
    (le_trans (enclosingLo_le_zero _ _ _ _) (enclosingHi_nonneg _ _ _ _))
  change directionCount m R H a b 1 1 ≤ _ at h
  rw [projection_width a b 1 1 ha hb] at h
  simpa only [show |(1 : ℤ)| = 1 by decide, one_mul] using h

theorem opposite_parity_dominated (r : ℕ) (R H a b alpha beta : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hane : alpha ≠ 0) (hbne : beta ≠ 0)
    (hop : (Even alpha ∧ Odd beta) ∨ (Odd alpha ∧ Even beta)) :
    directionCount ((2 : ℤ) ^ r) R H a b 1 1 ≤
      directionCount ((2 : ℤ) ^ r) R H a b alpha beta := by
  exact le_trans (one_one_upper_bound _ _ _ _ _ (pow_ne_zero _ (by decide)) ha hb)
    (opposite_parity_lower_bound r R H a b alpha beta hR ha hb hane hbne hop)

theorem positive_axis_left_count (r : ℕ) (R H a b : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    directionCount ((2 : ℤ) ^ r) R H a b 1 0 = a + 1 := by
  have hg : Int.gcd ((2 : ℤ) ^ r) (1 * R - 0) = 1 := by
    simpa using gcd_dyadic_odd_one r R hR
  rw [directionCount_eq_width_of_gcd_one _ _ _ _ _ _ _ ha hb hg]
  norm_num [abs_of_nonneg (by decide : (0 : ℤ) ≤ 1)]

theorem positive_axis_right_count (m R H a b : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : directionCount m R H a b 0 1 = b + 1 := by
  have hg : Int.gcd m (0 * R - 1) = 1 := by simp
  rw [directionCount_eq_width_of_gcd_one _ _ _ _ _ _ _ ha hb hg]
  norm_num [abs_of_nonneg (by decide : (0 : ℤ) ≤ 1)]

theorem negative_axis_left_count (r : ℕ) (R H a b : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    directionCount ((2 : ℤ) ^ r) R H a b (-1) 0 = a + 1 := by
  have hg : Int.gcd ((2 : ℤ) ^ r) ((-1) * R - 0) = 1 := by
    simpa using gcd_dyadic_odd_one r R hR
  rw [directionCount_eq_width_of_gcd_one _ _ _ _ _ _ _ ha hb hg]
  norm_num [abs_of_nonneg (by decide : (0 : ℤ) ≤ 1)]

theorem negative_axis_right_count (m R H a b : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : directionCount m R H a b 0 (-1) = b + 1 := by
  have hg : Int.gcd m (0 * R - (-1)) = 1 := by simp
  rw [directionCount_eq_width_of_gcd_one _ _ _ _ _ _ _ ha hb hg]
  norm_num [abs_of_nonneg (by decide : (0 : ℤ) ≤ 1)]


theorem enclosingLo_scale (a b alpha beta d : ℤ) (hd : 0 ≤ d) :
    enclosingLo a b (d * alpha) (d * beta) = d * enclosingLo a b alpha beta := by
  unfold enclosingLo
  rw [mul_add, mul_min_of_nonneg 0 (alpha * a) hd,
    mul_min_of_nonneg 0 (beta * b) hd]
  simp only [mul_zero, mul_assoc]

theorem enclosingHi_scale (a b alpha beta d : ℤ) (hd : 0 ≤ d) :
    enclosingHi a b (d * alpha) (d * beta) = d * enclosingHi a b alpha beta := by
  unfold enclosingHi
  rw [mul_add, mul_max_of_nonneg 0 (alpha * a) hd,
    mul_max_of_nonneg 0 (beta * b) hd]
  simp only [mul_zero, mul_assoc]

/-- Canceling any positive common factor, including an even one, cannot increase the objective. -/
theorem directionCount_common_scaling (m R H a b alpha beta d : ℤ)
    (hm : m ≠ 0) (hd : 0 < d) :
    directionCount m R H a b alpha beta ≤
      directionCount m R H a b (d * alpha) (d * beta) := by
  let F := alpha * R - beta
  let lo := enclosingLo a b alpha beta
  let hi := enclosingHi a b alpha beta
  have hg₀ := gcd_modulus_pos m F hm
  have hg₁ := gcd_modulus_pos m (d * F) hm
  have hc := common_scaling_card_dominance m F (alpha * H) lo hi d hd
  rw [alignedValues_card _ _ _ _ hg₀, alignedValues_card _ _ _ _ hg₁] at hc
  have he : directionCount m R H a b (d * alpha) (d * beta) =
      alignedCount (Int.gcd m (d * F)) (d * (alpha * H)) (d * lo) (d * hi) := by
    unfold directionCount
    rw [enclosingLo_scale a b alpha beta d (le_of_lt hd),
      enclosingHi_scale a b alpha beta d (le_of_lt hd)]
    have hF : (d * alpha) * R - d * beta = d * F := by dsimp [F]; ring
    rw [hF, mul_assoc]
  have hn₀ := directionCount_nonneg m R H a b alpha beta hm
  have hn₁ := directionCount_nonneg m R H a b (d * alpha) (d * beta) hm
  rw [he] at hn₁ ⊢
  change 0 ≤ alignedCount (Int.gcd m F) (alpha * H) lo hi at hn₀
  change alignedCount (Int.gcd m F) (alpha * H) lo hi ≤ _
  omega

theorem integer_even_or_odd (x : ℤ) : Even x ∨ Odd x := by
  by_cases h : x % 2 = 0
  · exact Or.inl ⟨x / 2, by omega⟩
  · exact Or.inr ⟨x / 2, by omega⟩

theorem primitive_not_both_even (alpha beta : ℤ)
    (hp : Int.gcd alpha beta = 1) (ha : Even alpha) (hb : Even beta) : False := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h₁ : (2 : ℤ) ∣ alpha := ⟨a, by linarith⟩
  have h₂ : (2 : ℤ) ∣ beta := ⟨b, by linarith⟩
  have h := Int.dvd_gcd h₁ h₂
  rw [hp] at h
  norm_num at h

/-- Exact all-integer lower-bound reduction to odd directions and the two axes. -/
theorem all_integer_lower_bound_iff (r : ℕ) (R H a b c : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ alpha beta : ℤ, alpha ≠ 0 ∨ beta ≠ 0 →
      c ≤ directionCount ((2 : ℤ) ^ r) R H a b alpha beta) ↔
    (∀ alpha beta : ℤ, Odd alpha → Odd beta →
      c ≤ directionCount ((2 : ℤ) ^ r) R H a b alpha beta) ∧
      c ≤ a + 1 ∧ c ≤ b + 1 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro alpha beta hα hβ
      have hane : alpha ≠ 0 := by obtain ⟨k, hk⟩ := hα; omega
      exact hall alpha beta (Or.inl hane)
    · have h := hall 1 0 (Or.inl (by decide))
      rwa [positive_axis_left_count r R H a b hR ha hb] at h
    · have h := hall 0 1 (Or.inr (by decide))
      rwa [positive_axis_right_count _ R H a b ha hb] at h
  · rintro ⟨hodd, hleft, hright⟩ alpha beta hpair
    have hgn : Int.gcd alpha beta ≠ 0 := by
      intro hz
      have hαz : alpha = 0 := by simpa [hz] using Int.gcd_dvd_left alpha beta
      have hβz : beta = 0 := by simpa [hz] using Int.gcd_dvd_right alpha beta
      rcases hpair with hα | hβ
      · exact hα hαz
      · exact hβ hβz
    obtain ⟨alpha', beta', hp, hα, hβ⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hgn)
    let d : ℤ := Int.gcd alpha beta
    have hd : 0 < d := by dsimp [d]; omega
    have hs := directionCount_common_scaling ((2 : ℤ) ^ r) R H a b alpha' beta' d
      (pow_ne_zero _ (by decide)) hd
    have hα' : d * alpha' = alpha := by dsimp [d]; nlinarith [hα]
    have hβ' : d * beta' = beta := by dsimp [d]; nlinarith [hβ]
    rw [hα', hβ'] at hs
    apply le_trans (b := directionCount ((2 : ℤ) ^ r) R H a b alpha' beta') ?_ hs
    by_cases hzα : alpha' = 0
    · have hbunit : beta'.natAbs = 1 := by simpa [hzα] using hp
      rcases Int.natAbs_eq_iff.mp hbunit with hβone | hβneg
      · rw [hzα, hβone, Nat.cast_one, positive_axis_right_count _ R H a b ha hb]
        exact hright
      · rw [hzα, hβneg, Nat.cast_one, negative_axis_right_count _ R H a b ha hb]
        exact hright
    by_cases hzβ : beta' = 0
    · have haunit : alpha'.natAbs = 1 := by simpa [hzβ] using hp
      rcases Int.natAbs_eq_iff.mp haunit with hαone | hαneg
      · rw [hαone, hzβ, Nat.cast_one, positive_axis_left_count r R H a b hR ha hb]
        exact hleft
      · rw [hαneg, hzβ, Nat.cast_one, negative_axis_left_count r R H a b hR ha hb]
        exact hleft
    rcases integer_even_or_odd alpha' with hαeven | hαodd
    · rcases integer_even_or_odd beta' with hβeven | hβodd
      · exact (primitive_not_both_even alpha' beta' hp hαeven hβeven).elim
      · exact le_trans (hodd 1 1 (by decide) (by decide))
          (opposite_parity_dominated r R H a b alpha' beta' hR ha hb hzα hzβ
            (Or.inl ⟨hαeven, hβodd⟩))
    · rcases integer_even_or_odd beta' with hβeven | hβodd
      · exact le_trans (hodd 1 1 (by decide) (by decide))
          (opposite_parity_dominated r R H a b alpha' beta' hR ha hb hzα hzβ
            (Or.inr ⟨hαodd, hβeven⟩))
      · exact hodd alpha' beta' hαodd hβodd

/-- Given an odd-direction optimum, the exact all-integer optimum is its minimum with the axes. -/
theorem all_integer_minimum_from_odd_minimum
    (r : ℕ) (R H a b alpha₀ beta₀ : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα₀ : Odd alpha₀) (_hβ₀ : Odd beta₀)
    (hmin : ∀ alpha beta : ℤ, Odd alpha → Odd beta →
      directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀ ≤
        directionCount ((2 : ℤ) ^ r) R H a b alpha beta) :
    let c := min (directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀) (min (a + 1) (b + 1))
    (∀ alpha beta : ℤ, alpha ≠ 0 ∨ beta ≠ 0 →
      c ≤ directionCount ((2 : ℤ) ^ r) R H a b alpha beta) ∧
    ∃ alpha beta : ℤ, (alpha ≠ 0 ∨ beta ≠ 0) ∧
      directionCount ((2 : ℤ) ^ r) R H a b alpha beta = c := by
  dsimp only
  let v := directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀
  constructor
  · apply (all_integer_lower_bound_iff r R H a b _ hR ha hb).mpr
    refine ⟨?_, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
    intro alpha beta hα hβ
    exact le_trans (min_le_left _ _) (hmin alpha beta hα hβ)
  · by_cases hv : v ≤ min (a + 1) (b + 1)
    · refine ⟨alpha₀, beta₀, Or.inl ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hα₀
        omega
      · exact (min_eq_left hv).symm
    · have hv' : min (a + 1) (b + 1) ≤ v := by omega
      by_cases hab : a + 1 ≤ b + 1
      · refine ⟨1, 0, Or.inl (by decide), ?_⟩
        rw [positive_axis_left_count r R H a b hR ha hb,
          min_eq_right hv', min_eq_left hab]
      · have hba : b + 1 ≤ a + 1 := by omega
        refine ⟨0, 1, Or.inr (by decide), ?_⟩
        rw [positive_axis_right_count _ R H a b ha hb,
          min_eq_right hv', min_eq_right hba]


theorem odd_neg_of_odd (x : ℤ) (hx : Odd x) : Odd (-x) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨-k - 1, ?_⟩
  linarith

theorem odd_emod_even (x D : ℤ) (hx : Odd x) (hD : Even D) : Odd (x % D) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨d, hd⟩ := hD
  refine ⟨a - d * (x / D), ?_⟩
  rw [Int.emod_def]
  calc
    x - D * (x / D) = (2 * a + 1) - (d + d) * (x / D) := by rw [ha, hd]
    _ = _ := by ring

theorem positive_odd_remainder_bounds (x D : ℤ)
    (hx : 0 < x) (hxo : Odd x) (hD : 0 < D) (hDe : Even D) :
    0 < x % D ∧ x % D < D ∧ x % D ≤ x := by
  have ho := odd_emod_even x D hxo hDe
  have hn : 0 ≤ x % D := Int.emod_nonneg _ (ne_of_gt hD)
  have hne : x % D ≠ 0 := by obtain ⟨t, ht⟩ := ho; omega
  have hl := Int.emod_lt_of_pos x hD
  have hq : 0 ≤ x / D := Int.ediv_nonneg (le_of_lt hx) (le_of_lt hD)
  have hp := mul_nonneg (le_of_lt hD) hq
  refine ⟨by omega, hl, ?_⟩
  rw [Int.emod_def]
  linarith

/-- Shrinking a coefficient toward zero while preserving its sign shrinks its endpoint interval. -/
theorem coefficient_enclosure_mono (a c c' : ℤ) (ha : 0 ≤ a)
    (hc : (0 ≤ c' ∧ c' ≤ c) ∨ (c ≤ c' ∧ c' ≤ 0)) :
    min 0 (c * a) ≤ min 0 (c' * a) ∧ max 0 (c' * a) ≤ max 0 (c * a) := by
  rcases hc with ⟨hc'pos, hle⟩ | ⟨hle, hc'neg⟩
  · have hcpos : 0 ≤ c := le_trans hc'pos hle
    have hp := mul_nonneg hcpos ha
    have hp' := mul_nonneg hc'pos ha
    rw [min_eq_left hp, min_eq_left hp', max_eq_right hp, max_eq_right hp']
    exact ⟨le_refl _, mul_le_mul_of_nonneg_right hle ha⟩
  · have hcneg : c ≤ 0 := le_trans hle hc'neg
    have hp := mul_nonpos_of_nonpos_of_nonneg hcneg ha
    have hp' := mul_nonpos_of_nonpos_of_nonneg hc'neg ha
    rw [min_eq_right hp, min_eq_right hp', max_eq_left hp, max_eq_left hp']
    exact ⟨mul_le_mul_of_nonneg_right hle ha, le_refl _⟩

/-- Canonical descent core: preserve both coefficient residues and shrink signed intervals. -/
theorem coefficient_reduction_properties
    (m R H a b alpha beta alpha' beta' : ℤ) (hm : m ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : (0 ≤ alpha' ∧ alpha' ≤ alpha) ∨ (alpha ≤ alpha' ∧ alpha' ≤ 0))
    (hβ : (0 ≤ beta' ∧ beta' ≤ beta) ∨ (beta ≤ beta' ∧ beta' ≤ 0))
    (hαmod : (Int.gcd m (alpha * R - beta) : ℤ) ∣ alpha - alpha')
    (hβmod : (Int.gcd m (alpha * R - beta) : ℤ) ∣ beta - beta') :
    Int.gcd m (alpha * R - beta) ∣ Int.gcd m (alpha' * R - beta') ∧
    directionCount m R H a b alpha' beta' ≤ directionCount m R H a b alpha beta := by
  let D : ℤ := Int.gcd m (alpha * R - beta)
  obtain ⟨kα, hkα⟩ := hαmod
  obtain ⟨kβ, hkβ⟩ := hβmod
  obtain ⟨kF, hkF⟩ := Int.gcd_dvd_right m (alpha * R - beta)
  have hF' : D ∣ alpha' * R - beta' := by
    refine ⟨kF - kα * R + kβ, ?_⟩
    calc
      alpha' * R - beta' = (alpha * R - beta) - (alpha - alpha') * R + (beta - beta') := by ring
      _ = D * kF - D * kα * R + D * kβ := by rw [hkF, hkα, hkβ]
      _ = _ := by ring
  have hg : Int.gcd m (alpha * R - beta) ∣ Int.gcd m (alpha' * R - beta') :=
    Int.dvd_gcd (Int.gcd_dvd_left m (alpha * R - beta)) hF'
  refine ⟨hg, ?_⟩
  have hgc : D ∣ (Int.gcd m (alpha' * R - beta') : ℤ) := Int.natCast_dvd_natCast.mpr hg
  have hphase : D ∣ alpha' * H - alpha * H := by
    refine ⟨-kα * H, ?_⟩
    calc
      alpha' * H - alpha * H = -(alpha - alpha') * H := by ring
      _ = -(D * kα) * H := by rw [hkα]
      _ = _ := by ring
  have hax := coefficient_enclosure_mono a alpha alpha' ha hα
  have hby := coefficient_enclosure_mono b beta beta' hb hβ
  have hlo : enclosingLo a b alpha beta ≤ enclosingLo a b alpha' beta' := add_le_add hax.1 hby.1
  have hhi : enclosingHi a b alpha' beta' ≤ enclosingHi a b alpha beta := add_le_add hax.2 hby.2
  have hc := alignedValues_card_mono D (Int.gcd m (alpha' * R - beta'))
    (alpha * H) (alpha' * H) (enclosingLo a b alpha beta) (enclosingLo a b alpha' beta')
    (enclosingHi a b alpha beta) (enclosingHi a b alpha' beta') hlo hhi hgc hphase
  rw [alignedValues_card _ _ _ _ (gcd_modulus_pos m _ hm),
    alignedValues_card _ _ _ _ (gcd_modulus_pos m _ hm)] at hc
  have hn := directionCount_nonneg m R H a b alpha beta hm
  have hn' := directionCount_nonneg m R H a b alpha' beta' hm
  change (directionCount m R H a b alpha' beta').toNat ≤ (directionCount m R H a b alpha beta).toNat at hc
  omega

/-- Odd coefficients over an even modulus have an even actual gcd modulus. -/
theorem odd_direction_gcd_even (m R alpha beta : ℤ)
    (hm : Even m) (hR : Odd R) (hα : Odd alpha) (hβ : Odd beta) :
    Even (Int.gcd m (alpha * R - beta) : ℤ) := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨r, hr⟩ := hR
  obtain ⟨a, ha⟩ := hα
  obtain ⟨b, hb⟩ := hβ
  have hm2 : (2 : ℤ) ∣ m := ⟨d, by linarith⟩
  have hF2 : (2 : ℤ) ∣ alpha * R - beta := by
    refine ⟨2 * a * r + a + r - b, ?_⟩
    rw [ha, hr, hb]
    ring
  have hg : (2 : ℕ) ∣ Int.gcd m (alpha * R - beta) := Int.dvd_gcd hm2 hF2
  have hgc : (2 : ℤ) ∣ (Int.gcd m (alpha * R - beta) : ℤ) := Int.natCast_dvd_natCast.mpr hg
  obtain ⟨k, hk⟩ := hgc
  exact ⟨k, by linarith⟩


/-- Every positive-first odd direction is dominated by a canonical pair at its FINAL actual gcd. -/
theorem positive_odd_direction_has_canonical
    (m R H a b alpha beta : ℤ) (hm : m ≠ 0) (hme : Even m)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hαpos : 0 < alpha) (hαodd : Odd alpha) (hβodd : Odd beta) :
    ∃ (negative : Bool) (alpha' beta' : ℤ), Odd beta' ∧
      Canonical negative (Int.gcd m (alpha' * R - beta')) R alpha' beta' ∧
      directionCount m R H a b alpha' beta' ≤ directionCount m R H a b alpha beta := by
  let D : ℤ := Int.gcd m (alpha * R - beta)
  have hD : 0 < D := gcd_modulus_pos m _ hm
  have hDe : Even D := odd_direction_gcd_even m R alpha beta hme hR hαodd hβodd
  have hαb := positive_odd_remainder_bounds alpha D hαpos hαodd hD hDe
  have hαo := odd_emod_even alpha D hαodd hDe
  have hαmod : D ∣ alpha - alpha % D := Int.dvd_self_sub_emod
  by_cases hβpos : 0 < beta
  · have hβb := positive_odd_remainder_bounds beta D hβpos hβodd hD hDe
    have hβo := odd_emod_even beta D hβodd hDe
    have hβmod : D ∣ beta - beta % D := Int.dvd_self_sub_emod
    have hred := coefficient_reduction_properties m R H a b alpha beta (alpha % D) (beta % D)
      hm ha hb (Or.inl ⟨le_of_lt hαb.1, hαb.2.2⟩)
      (Or.inl ⟨le_of_lt hβb.1, hβb.2.2⟩) hαmod hβmod
    have hG : 0 < (Int.gcd m ((alpha % D) * R - beta % D) : ℤ) := gcd_modulus_pos m _ hm
    have hDG : D ≤ (Int.gcd m ((alpha % D) * R - beta % D) : ℤ) :=
      Int.le_of_dvd hG (Int.natCast_dvd_natCast.mpr hred.1)
    refine ⟨false, alpha % D, beta % D, hβo, ?_, hred.2⟩
    refine ⟨by omega, by omega, ?_, hαo, ?_⟩
    · change 1 ≤ beta % D ∧ beta % D ≤ _
      constructor <;> omega
    · simpa only [mul_comm] using Int.gcd_dvd_right m ((alpha % D) * R - beta % D)
  · have hβne : beta ≠ 0 := by obtain ⟨k, hk⟩ := hβodd; omega
    have hβneg : beta < 0 := by omega
    have hβo₀ := odd_neg_of_odd beta hβodd
    have hβb := positive_odd_remainder_bounds (-beta) D (by omega) hβo₀ hD hDe
    have hβo := odd_neg_of_odd ((-beta) % D) (odd_emod_even (-beta) D hβo₀ hDe)
    have hβmod : D ∣ beta - (-((-beta) % D)) := by
      obtain ⟨k, hk⟩ := (Int.dvd_self_sub_emod : D ∣ (-beta) - (-beta) % D)
      exact ⟨-k, by nlinarith [hk]⟩
    have hred := coefficient_reduction_properties m R H a b alpha beta (alpha % D) (-((-beta) % D))
      hm ha hb (Or.inl ⟨le_of_lt hαb.1, hαb.2.2⟩)
      (Or.inr ⟨by omega, by omega⟩) hαmod hβmod
    have hG : 0 < (Int.gcd m ((alpha % D) * R - (-((-beta) % D))) : ℤ) := gcd_modulus_pos m _ hm
    have hDG : D ≤ (Int.gcd m ((alpha % D) * R - (-((-beta) % D))) : ℤ) :=
      Int.le_of_dvd hG (Int.natCast_dvd_natCast.mpr hred.1)
    refine ⟨true, alpha % D, -((-beta) % D), hβo, ?_, hred.2⟩
    refine ⟨by omega, by omega, ?_, hαo, ?_⟩
    · change -(_ - 1) ≤ -((-beta) % D) ∧ -((-beta) % D) ≤ -1
      constructor <;> omega
    · simpa only [mul_comm] using Int.gcd_dvd_right m ((alpha % D) * R - (-((-beta) % D)))

/-- Nonnegative integer-valued objectives have an attained odd-direction minimum. This is not a runtime bound. -/
theorem odd_minimum_exists (m R H a b : ℤ) (hm : m ≠ 0) :
    ∃ alpha₀ beta₀ : ℤ, Odd alpha₀ ∧ Odd beta₀ ∧
      ∀ alpha beta : ℤ, Odd alpha → Odd beta →
        directionCount m R H a b alpha₀ beta₀ ≤ directionCount m R H a b alpha beta := by
  classical
  let P : ℕ → Prop := fun k => ∃ alpha beta : ℤ,
    Odd alpha ∧ Odd beta ∧ directionCount m R H a b alpha beta = k
  have hex : ∃ k : ℕ, P k := by
    have hn := directionCount_nonneg m R H a b 1 1 hm
    exact ⟨(directionCount m R H a b 1 1).toNat, 1, 1, by decide, by decide, by omega⟩
  obtain ⟨alpha₀, beta₀, hα₀, hβ₀, hval⟩ := Nat.find_spec hex
  refine ⟨alpha₀, beta₀, hα₀, hβ₀, ?_⟩
  intro alpha beta hα hβ
  have hn := directionCount_nonneg m R H a b alpha beta hm
  have hP : P (directionCount m R H a b alpha beta).toNat :=
    ⟨alpha, beta, hα, hβ, by omega⟩
  have hle := Nat.find_le (h := hex) hP
  omega


theorem min_zero_neg (x : ℤ) : min 0 (-x) = -max 0 x := by
  by_cases hx : 0 ≤ x
  · rw [min_eq_right (by omega : -x ≤ 0), max_eq_right hx]
  · rw [min_eq_left (by omega : 0 ≤ -x), max_eq_left (by omega : x ≤ 0)]
    rfl

theorem max_zero_neg (x : ℤ) : max 0 (-x) = -min 0 x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (by omega : -x ≤ 0), min_eq_left hx]
    rfl
  · rw [max_eq_right (by omega : 0 ≤ -x), min_eq_right (by omega : x ≤ 0)]

theorem enclosingLo_neg (a b alpha beta : ℤ) :
    enclosingLo a b (-alpha) (-beta) = -enclosingHi a b alpha beta := by
  unfold enclosingLo enclosingHi
  rw [neg_mul, neg_mul, min_zero_neg, min_zero_neg]
  ring

theorem enclosingHi_neg (a b alpha beta : ℤ) :
    enclosingHi a b (-alpha) (-beta) = -enclosingLo a b alpha beta := by
  unfold enclosingLo enclosingHi
  rw [neg_mul, neg_mul, max_zero_neg, max_zero_neg]
  ring

theorem alignedValues_neg_card (D phase lo hi : ℤ) :
    (alignedValues D phase lo hi).card = (alignedValues D (-phase) (-hi) (-lo)).card := by
  apply Finset.card_bij (fun J _ => -J)
  · intro J hJ
    obtain ⟨hl, hu, hA⟩ := (mem_alignedValues D phase lo hi J).mp hJ
    apply (mem_alignedValues D (-phase) (-hi) (-lo) (-J)).mpr
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨k, hk⟩ := hA
    exact ⟨-k, by nlinarith [hk]⟩
  · intro i hi j hj hij
    omega
  · intro J hJ
    obtain ⟨hl, hu, hA⟩ := (mem_alignedValues D (-phase) (-hi) (-lo) J).mp hJ
    refine ⟨-J, ?_, by omega⟩
    apply (mem_alignedValues D phase lo hi (-J)).mpr
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨k, hk⟩ := hA
    exact ⟨-k, by nlinarith [hk]⟩

theorem alignedCount_neg (D phase lo hi : ℤ) (hD : 0 < D) (hbox : lo ≤ hi) :
    alignedCount D (-phase) (-hi) (-lo) = alignedCount D phase lo hi := by
  have hc := alignedValues_neg_card D phase lo hi
  rw [alignedValues_card _ _ _ _ hD, alignedValues_card _ _ _ _ hD] at hc
  have hn₁ := alignedCount_nonneg D phase lo hi hD hbox
  have hn₂ := alignedCount_nonneg D (-phase) (-hi) (-lo) hD (by omega)
  omega

/-- Simultaneous coefficient negation preserves the exact objective. -/
theorem directionCount_neg (m R H a b alpha beta : ℤ) (hm : m ≠ 0) :
    directionCount m R H a b (-alpha) (-beta) = directionCount m R H a b alpha beta := by
  unfold directionCount
  rw [enclosingLo_neg, enclosingHi_neg]
  have hF : (-alpha) * R - (-beta) = -(alpha * R - beta) := by ring
  have hP : (-alpha) * H = -(alpha * H) := by ring
  rw [hF, hP, Int.gcd_neg]
  exact alignedCount_neg _ _ _ _ (gcd_modulus_pos m _ hm)
    (le_trans (enclosingLo_le_zero _ _ _ _) (enclosingHi_nonneg _ _ _ _))

/-- Full canonical representative completeness for both signs of the first coefficient. -/
theorem odd_direction_has_canonical
    (m R H a b alpha beta : ℤ) (hm : m ≠ 0) (hme : Even m)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hαodd : Odd alpha) (hβodd : Odd beta) :
    ∃ (negative : Bool) (alpha' beta' : ℤ), Odd beta' ∧
      Canonical negative (Int.gcd m (alpha' * R - beta')) R alpha' beta' ∧
      directionCount m R H a b alpha' beta' ≤ directionCount m R H a b alpha beta := by
  by_cases hαpos : 0 < alpha
  · exact positive_odd_direction_has_canonical m R H a b alpha beta hm hme hR ha hb hαpos hαodd hβodd
  · have hαne : alpha ≠ 0 := by obtain ⟨k, hk⟩ := hαodd; omega
    obtain ⟨negative, alpha', beta', hb', hc, hval⟩ :=
      positive_odd_direction_has_canonical m R H a b (-alpha) (-beta) hm hme hR ha hb
        (by omega) (odd_neg_of_odd alpha hαodd) (odd_neg_of_odd beta hβodd)
    rw [directionCount_neg m R H a b alpha beta hm] at hval
    exact ⟨negative, alpha', beta', hb', hc, hval⟩

/-- An attained odd optimum can be chosen canonical at its actual gcd modulus. -/
theorem canonical_odd_minimum_exists (m R H a b : ℤ) (hm : m ≠ 0) (hme : Even m)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (negative : Bool) (alpha₀ beta₀ : ℤ), Odd beta₀ ∧
      Canonical negative (Int.gcd m (alpha₀ * R - beta₀)) R alpha₀ beta₀ ∧
      ∀ alpha beta : ℤ, Odd alpha → Odd beta →
        directionCount m R H a b alpha₀ beta₀ ≤ directionCount m R H a b alpha beta := by
  obtain ⟨alpha, beta, hα, hβ, hmin⟩ := odd_minimum_exists m R H a b hm
  obtain ⟨negative, alpha₀, beta₀, hβ₀, hcanonical, hle⟩ :=
    odd_direction_has_canonical m R H a b alpha beta hm hme hR ha hb hα hβ
  refine ⟨negative, alpha₀, beta₀, hβ₀, hcanonical, ?_⟩
  intro alpha' beta' hα' hβ'
  exact le_trans hle (hmin alpha' beta' hα' hβ')


theorem dyadic_succ_even (r : ℕ) : Even ((2 : ℤ) ^ (r + 1)) := by
  refine ⟨(2 : ℤ) ^ r, ?_⟩
  rw [pow_succ]
  ring

theorem dyadic_gcd_power (r : ℕ) (F : ℤ) :
    ∃ j ≤ r, (Int.gcd ((2 : ℤ) ^ r) F : ℤ) = (2 : ℤ) ^ j := by
  have hn : Int.gcd ((2 : ℤ) ^ r) F ∣ (2 : ℕ) ^ r := by
    exact_mod_cast Int.gcd_dvd_left ((2 : ℤ) ^ r) F
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
  refine ⟨j, hj, ?_⟩
  exact_mod_cast he

theorem odd_beta_of_canonical (negative : Bool) (D R alpha beta : ℤ)
    (hD : Even D) (hR : Odd R) (hc : Canonical negative D R alpha beta) : Odd beta := by
  obtain ⟨d, hd⟩ := hD
  obtain ⟨r, hr⟩ := hR
  obtain ⟨a, ha⟩ := hc.2.2.2.1
  obtain ⟨k, hk⟩ := hc.2.2.2.2
  have hbeta : beta = R * alpha - D * k := by linarith
  refine ⟨2 * r * a + r + a - d * k, ?_⟩
  rw [hbeta, hr, ha, hd]
  ring

theorem actual_count_le_coarse_count (m D R H a b alpha beta : ℤ)
    (hm : m ≠ 0) (hD : 0 < D) (hDm : D ∣ m) (hDF : D ∣ alpha * R - beta) :
    directionCount m R H a b alpha beta ≤
      alignedCount D (alpha * H) (enclosingLo a b alpha beta) (enclosingHi a b alpha beta) := by
  have hDg : D ∣ (Int.gcd m (alpha * R - beta) : ℤ) := by
    rw [Int.gcd_eq_gcd_ab]
    exact Int.dvd_add (dvd_mul_of_dvd_left hDm _) (dvd_mul_of_dvd_left hDF _)
  have hc := alignedValues_card_mono D (Int.gcd m (alpha * R - beta))
    (alpha * H) (alpha * H) (enclosingLo a b alpha beta) (enclosingLo a b alpha beta)
    (enclosingHi a b alpha beta) (enclosingHi a b alpha beta) (le_refl _) (le_refl _)
    hDg (by simp)
  rw [alignedValues_card _ _ _ _ (gcd_modulus_pos m _ hm), alignedValues_card _ _ _ _ hD] at hc
  have hn₁ := directionCount_nonneg m R H a b alpha beta hm
  have hn₂ := alignedCount_nonneg D (alpha * H) (enclosingLo a b alpha beta)
    (enclosingHi a b alpha beta) hD
    (le_trans (enclosingLo_le_zero _ _ _ _) (enclosingHi_nonneg _ _ _ _))
  change (directionCount m R H a b alpha beta).toNat ≤ _ at hc
  omega

theorem canonical_branch_endpoints (negative : Bool) (D R a b alpha beta : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : Canonical negative D R alpha beta) :
    enclosingLo a b alpha beta = branchLo negative b beta ∧
    enclosingHi a b alpha beta = branchHi negative a b alpha beta := by
  have hα : 0 ≤ alpha := by have h := hc.1; omega
  have hαa := mul_nonneg hα ha
  cases negative with
  | false =>
    have hβ : 0 ≤ beta := by have h := hc.2.2.1; change 1 ≤ beta ∧ beta ≤ D - 1 at h; omega
    have hβb := mul_nonneg hβ hb
    simp only [enclosingLo, enclosingHi, branchLo, branchHi, Bool.false_eq_true, ↓reduceIte,
      min_eq_left hαa, min_eq_left hβb, max_eq_right hαa, max_eq_right hβb, zero_add]
    trivial
  | true =>
    have hβ : beta ≤ 0 := by have h := hc.2.2.1; change -(D - 1) ≤ beta ∧ beta ≤ -1 at h; omega
    have hβb := mul_nonpos_of_nonpos_of_nonneg hβ hb
    simp only [enclosingLo, enclosingHi, branchLo, branchHi, ↓reduceIte,
      min_eq_left hαa, min_eq_right hβb, max_eq_right hαa, max_eq_left hβb, zero_add, add_zero]
    trivial

/-- Complete exact odd-direction cutoff reduction to at most two three-variable programs per dyadic level. -/
theorem odd_cutoff_iff_dyadic_three_variable
    (r : ℕ) (R H a b K : ℤ) (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ alpha beta : ℤ, Odd alpha ∧ Odd beta ∧
      directionCount ((2 : ℤ) ^ (r + 1)) R H a b alpha beta ≤ K) ↔
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r + 1 ∧ ∃ (negative : Bool) (A k z : ℤ),
      ThreeVariableCutoff negative ((2 : ℤ) ^ j) R H a b K A k z := by
  have hm : (2 : ℤ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (by decide)
  have hme := dyadic_succ_even r
  constructor
  · rintro ⟨alpha, beta, hα, hβ, hcut⟩
    obtain ⟨negative, alpha', beta', hβ', hc, hle⟩ :=
      odd_direction_has_canonical ((2 : ℤ) ^ (r + 1)) R H a b alpha beta hm hme hR ha hb hα hβ
    obtain ⟨j, hj, hgj⟩ := dyadic_gcd_power (r + 1) (alpha' * R - beta')
    have hjpos : 1 ≤ j := by
      have he := odd_direction_gcd_even ((2 : ℤ) ^ (r + 1)) R alpha' beta' hme hR hc.2.2.2.1 hβ'
      by_contra hbad
      have hz : j = 0 := by omega
      have hg1 : (Int.gcd ((2 : ℤ) ^ (r + 1)) (alpha' * R - beta') : ℤ) = 1 := by simpa [hz] using hgj
      rw [hg1] at he
      exact (by decide : ¬Even (1 : ℤ)) he
    have hc' : Canonical negative ((2 : ℤ) ^ j) R alpha' beta' := by rwa [hgj] at hc
    have hbranch := canonical_branch_endpoints negative ((2 : ℤ) ^ j) R a b alpha' beta' ha hb hc'
    have hval := le_trans hle hcut
    unfold directionCount at hval
    rw [hgj, hbranch.1, hbranch.2] at hval
    obtain ⟨A, k, z, hilp⟩ :=
      (three_variable_cutoff_iff negative ((2 : ℤ) ^ j) R H a b K (by positivity)).mp
        ⟨alpha', beta', hc', hval⟩
    exact ⟨j, hjpos, hj, negative, A, k, z, hilp⟩
  · rintro ⟨j, hjpos, hj, negative, A, k, z, hilp⟩
    obtain ⟨alpha, beta, hc, hval⟩ :=
      (three_variable_cutoff_iff negative ((2 : ℤ) ^ j) R H a b K (by positivity)).mpr
        ⟨A, k, z, hilp⟩
    have hDe : Even ((2 : ℤ) ^ j) := by
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hj']
      exact dyadic_succ_even j'
    have hβ : Odd beta := odd_beta_of_canonical negative ((2 : ℤ) ^ j) R alpha beta hDe hR hc
    have hDm : (2 : ℤ) ^ j ∣ (2 : ℤ) ^ (r + 1) := by
      refine ⟨(2 : ℤ) ^ (r + 1 - j), ?_⟩
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hDF : (2 : ℤ) ^ j ∣ alpha * R - beta := by simpa only [mul_comm] using hc.2.2.2.2
    have hcoarse := actual_count_le_coarse_count ((2 : ℤ) ^ (r + 1)) ((2 : ℤ) ^ j)
      R H a b alpha beta hm (by positivity) hDm hDF
    have hbranch := canonical_branch_endpoints negative ((2 : ℤ) ^ j) R a b alpha beta ha hb hc
    rw [hbranch.1, hbranch.2] at hcoarse
    exact ⟨alpha, beta, hc.2.2.2.1, hβ, le_trans hcoarse hval⟩

/-- The complete all-integer decision problem is two axis checks plus a dyadic
family of fixed-three-variable integer feasibility problems. This is an exact
arithmetic reduction, not a formal machine-runtime theorem for Lenstra. -/
theorem all_integer_cutoff_iff_dyadic_three_variable
    (r : ℕ) (R H a b K : ℤ) (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ alpha beta : ℤ, (alpha ≠ 0 ∨ beta ≠ 0) ∧
      directionCount ((2 : ℤ) ^ (r + 1)) R H a b alpha beta ≤ K) ↔
    a + 1 ≤ K ∨ b + 1 ≤ K ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ r + 1 ∧ ∃ (negative : Bool) (A k z : ℤ),
        ThreeVariableCutoff negative ((2 : ℤ) ^ j) R H a b K A k z := by
  constructor
  · rintro ⟨alpha, beta, hne, hcut⟩
    by_cases hleft : a + 1 ≤ K
    · exact Or.inl hleft
    by_cases hright : b + 1 ≤ K
    · exact Or.inr (Or.inl hright)
    have hodd : ∃ alpha beta : ℤ, Odd alpha ∧ Odd beta ∧
        directionCount ((2 : ℤ) ^ (r + 1)) R H a b alpha beta ≤ K := by
      by_contra hnone
      have hlower : ∀ alpha beta : ℤ, Odd alpha → Odd beta →
          K + 1 ≤ directionCount ((2 : ℤ) ^ (r + 1)) R H a b alpha beta := by
        intro alpha' beta' ha' hb'
        by_contra hbad
        apply hnone
        exact ⟨alpha', beta', ha', hb', by omega⟩
      have hall := (all_integer_lower_bound_iff (r + 1) R H a b (K + 1) hR ha hb).mpr
        ⟨hlower, by omega, by omega⟩
      have impossible := hall alpha beta hne
      omega
    exact Or.inr (Or.inr ((odd_cutoff_iff_dyadic_three_variable r R H a b K hR ha hb).mp hodd))
  · rintro (hleft | hright | hilp)
    · refine ⟨1, 0, Or.inl (by decide), ?_⟩
      rwa [positive_axis_left_count (r + 1) R H a b hR ha hb]
    · refine ⟨0, 1, Or.inr (by decide), ?_⟩
      rwa [positive_axis_right_count _ R H a b ha hb]
    · obtain ⟨alpha, beta, hα, hβ, hcut⟩ :=
        (odd_cutoff_iff_dyadic_three_variable r R H a b K hR ha hb).mpr hilp
      have hane : alpha ≠ 0 := by obtain ⟨k, hk⟩ := hα; omega
      exact ⟨alpha, beta, Or.inl hane, hcut⟩

/-- The all-integer objective has an attained minimum within the explicit axis
upper bounds. Existence alone does not supply a polynomial algorithm. -/
theorem all_integer_minimum_exists (r : ℕ) (R H a b : ℤ)
    (hR : Odd R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ alpha₀ beta₀ : ℤ, (alpha₀ ≠ 0 ∨ beta₀ ≠ 0) ∧
      (∀ alpha beta : ℤ, alpha ≠ 0 ∨ beta ≠ 0 →
        directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀ ≤
          directionCount ((2 : ℤ) ^ r) R H a b alpha beta) ∧
      0 ≤ directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀ ∧
      directionCount ((2 : ℤ) ^ r) R H a b alpha₀ beta₀ ≤ min (a + 1) (b + 1) := by
  have hm : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero _ (by decide)
  obtain ⟨alpha, beta, hα, hβ, hmin⟩ := odd_minimum_exists ((2 : ℤ) ^ r) R H a b hm
  obtain ⟨hlower, alpha₀, beta₀, hne, hvalue⟩ :=
    all_integer_minimum_from_odd_minimum r R H a b alpha beta hR ha hb hα hβ hmin
  refine ⟨alpha₀, beta₀, hne, ?_, directionCount_nonneg _ R H a b alpha₀ beta₀ hm, ?_⟩
  · intro alpha' beta' hne'
    rw [hvalue]
    exact hlower alpha' beta' hne'
  · rw [hvalue]
    exact min_le_right _ _

end PrimeGraph.Projection
