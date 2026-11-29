import Solution
import Mathlib.Tactic.FieldSimp

/-! Quantitative terminal-width bounds for the sixth-power variant of Rudich and Rousseau's uniform factoring program. -/

namespace Factoring.Convergence

open Factoring.Aux

abbrev groups (d : ℕ) := Kb K0u d
abbrev grid (d : ℕ) := Gs K0u d
def rho : ℚ := 11 / 12
def scale (K : ℚ) : ℚ := 1 + 6 / (5 * K)
def slope (K G : ℚ) : ℚ := rho + 1 / K + 1 / G

/-- In a transition from a grid of side G to K groups the two integer floors have
    total loss smaller than K² + 1, which is covered by the additive padding. -/
theorem oneStepNat (K G L : ℕ) (hK : 0 < K) (hG : K ≤ G) :
    11 * (G ^ 4 * L) ≤ 12 * (K ^ 2 * Lnext K G L) ∧
    12 * K * G * (K ^ 2 * Lnext K G L) ≤
      (11 * K * G + 12 * K + 12 * G) * (G ^ 4 * L) + 24 * K * G * G ^ 4 := by
  let U := Umax G L
  let l' := Lnext K G L
  have hUlo : 12 * G ^ 3 * L + 11 * G ^ 4 * L + 24 * G ^ 4 < 12 * (U + 1) :=
    Nat.lt_mul_div_succ _ (by decide)
  have hUup : 12 * U ≤ 12 * G ^ 3 * L + 11 * G ^ 4 * L + 24 * G ^ 4 := Nat.mul_div_le _ _
  have hLlo : K * U + G * (G ^ 3 * L) < K ^ 3 * (l' + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have hLup : K ^ 3 * l' ≤ K * U + G * (G ^ 3 * L) := Nat.mul_div_le _ _
  have hU : U < K ^ 2 * l' + K ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    calc K * U ≤ K * U + G * (G ^ 3 * L) := Nat.le_add_right _ _
      _ < K ^ 3 * (l' + 1) := hLlo
      _ = K * (K ^ 2 * l' + K ^ 2) := by ring
  have hg : 0 < G := by omega
  have hsq : K ^ 2 ≤ G ^ 4 := le_trans (Nat.pow_le_pow_left hG 2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have h1 : 1 ≤ G ^ 4 := Nat.one_le_pow _ _ hg
  change 11 * (G ^ 4 * L) ≤ 12 * (K ^ 2 * l') ∧ _
  constructor
  · nlinarith only [hUlo, hU, hsq, h1, Nat.zero_le (G ^ 3 * L)]
  · change 12 * K * G * (K ^ 2 * l') ≤ _
    calc 12 * K * G * (K ^ 2 * l') = 12 * G * (K ^ 3 * l') := by ring
      _ ≤ 12 * G * (K * U + G * (G ^ 3 * L)) := Nat.mul_le_mul_left _ hLup
      _ = (K * G) * (12 * U) + 12 * G * (G ^ 4 * L) := by ring
      _ ≤ (K * G) * (12 * G ^ 3 * L + 11 * G ^ 4 * L + 24 * G ^ 4) +
          12 * G * (G ^ 4 * L) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hUup) _
      _ = _ := by ring

theorem oneStep (K G L : ℕ) (hK : 0 < K) (hG : K ≤ G) :
    rho * ((G : ℚ) ^ 4 * L) ≤ (K : ℚ) ^ 2 * Lnext K G L ∧
    (K : ℚ) ^ 2 * Lnext K G L ≤ slope K G * ((G : ℚ) ^ 4 * L) + 2 * (G : ℚ) ^ 4 := by
  obtain ⟨lo, hi⟩ := oneStepNat K G L hK hG
  have hk : 0 < (K : ℚ) := by exact_mod_cast hK
  have hg : 0 < (G : ℚ) := by exact_mod_cast (lt_of_lt_of_le hK hG)
  constructor
  · have h : 11 * ((G : ℚ) ^ 4 * L) ≤ 12 * ((K : ℚ) ^ 2 * Lnext K G L) := by exact_mod_cast lo
    unfold rho
    linarith
  · have h : 12 * (K : ℚ) * G * ((K : ℚ) ^ 2 * Lnext K G L) ≤
        (11 * (K : ℚ) * G + 12 * K + 12 * G) * ((G : ℚ) ^ 4 * L) +
        24 * K * G * (G : ℚ) ^ 4 := by exact_mod_cast hi
    unfold slope rho
    field_simp
    apply (mul_le_mul_iff_of_pos_right hg).mp
    nlinarith only [h]

/-- The weights telescope along the actual schedule K_next = G². -/
theorem weightedSlope {K G : ℚ} (hk : 48 ≤ K) (hg : 100 * K ≤ G) :
    slope K G * scale (G ^ 2) ≤ rho * scale K := by
  have kpos : 0 < K := by linarith
  have gpos : 0 < G := by linarith
  have g1 : 1 ≤ G := by linarith
  have hg2 : 100 * K ≤ G ^ 2 := by nlinarith
  have hrec := one_div_le_one_div_of_le (by positivity : 0 < 100 * K) hg
  have hrec2 := one_div_le_one_div_of_le (by positivity : 0 < 100 * K) hg2
  have hk48 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 48) hk
  have hupper : slope K G ≤ rho + (101 / 100) * (1 / K) := by
    unfold slope
    rw [show 1 / (100 * K) = (1 / 100) * (1 / K) by ring] at hrec
    linarith
  have slope1 : slope K G ≤ 1 := by unfold rho at hupper; linarith
  have invPos : 0 ≤ 1 / G ^ 2 := by positivity
  have hprod := mul_le_mul_of_nonneg_right slope1 invPos
  unfold scale
  rw [show 1 / (100 * K) = (1 / 100) * (1 / K) by ring] at hrec2
  rw [show 6 / (5 * G ^ 2) = (6 / 5) * (1 / G ^ 2) by ring,
      show 6 / (5 * K) = (6 / 5) * (1 / K) by ring]
  unfold rho at hupper ⊢
  nlinarith only [hprod, hrec2, hupper, (show 0 ≤ 1 / K by positivity)]

def width (d L : ℕ) : ℚ := (groups d : ℚ) ^ 2 * L

/-- Padded label width actually passed to the bottom clique. -/
def terminal : ℕ → ℕ → ℕ
  | 0, L => L
  | d + 1, L => terminal d (Lnext (groups d) (grid d) L)

theorem gridLarge (d : ℕ) : 100 * groups d ≤ grid d := by
  have hk : 48 ≤ groups d := Kb48_ge48 d
  change 100 * groups d ≤ 3 * groups d ^ 6
  have h8 : groups d ^ 2 ≤ groups d ^ 6 :=
    Nat.pow_le_pow_right (by omega : 0 < groups d) (by decide)
  have hmul := Nat.mul_le_mul_right (groups d) hk
  nlinarith only [hmul, h8]

theorem groupNext (d : ℕ) : groups (d + 1) = grid d ^ 2 := by
  change (grid d) * (grid d) = (grid d) ^ 2
  ring

theorem scaleBounds (d : ℕ) : 1 ≤ scale (groups d) ∧ scale (groups d) ≤ 41 / 40 := by
  have h : (48 : ℚ) ≤ groups d := by exact_mod_cast Kb48_ge48 d
  have hpos : 0 < (groups d : ℚ) := by linarith
  unfold scale
  constructor
  · linarith [show (0 : ℚ) ≤ 6 / (5 * (groups d : ℚ)) by positivity]
  · have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 48) h
    rw [show 6 / (5 * (groups d : ℚ)) = (6 / 5) * (1 / (groups d : ℚ)) by ring]
    linarith

theorem stepAt (d L : ℕ) :
    rho * width (d + 1) L ≤ width d (Lnext (groups d) (grid d) L) ∧
    width d (Lnext (groups d) (grid d) L) / scale (groups d) ≤
      rho * (width (d + 1) L / scale (groups (d + 1))) + 2 * (grid d : ℚ) ^ 4 := by
  have hk : 48 ≤ groups d := Kb48_ge48 d
  have hkg := gridLarge d
  have h := oneStep (groups d) (grid d) L (by omega) (by omega)
  have weq : width (d + 1) L = (grid d : ℚ) ^ 4 * L := by
    unfold width
    rw [groupNext, Nat.cast_pow]
    ring
  rw [← weq] at h
  change _ ≤ width d (Lnext (groups d) (grid d) L) ∧ width d (Lnext (groups d) (grid d) L) ≤ _ at h
  have sc := weightedSlope (K := (groups d : ℚ)) (G := (grid d : ℚ))
    (by exact_mod_cast hk) (by exact_mod_cast hkg)
  rw [← Nat.cast_pow, ← groupNext] at sc
  have hp : 0 < scale (groups d) := lt_of_lt_of_le zero_lt_one (scaleBounds d).1
  have hn : 0 < scale (groups (d + 1)) := lt_of_lt_of_le zero_lt_one (scaleBounds _).1
  have hcoef := (le_div_iff₀ hn).mpr sc
  have hw : 0 ≤ width (d + 1) L := by rw [weq]; positivity
  have hwidth := mul_le_mul_of_nonneg_right hcoef hw
  have hpad := mul_le_mul_of_nonneg_right (scaleBounds d).1
    (by positivity : (0:ℚ) ≤ 2 * (grid d : ℚ) ^ 4)
  refine ⟨h.1, (div_le_iff₀ hp).mpr ?_⟩
  calc width d (Lnext (groups d) (grid d) L)
      ≤ slope (groups d) (grid d) * width (d + 1) L + 2 * (grid d : ℚ) ^ 4 := h.2
    _ ≤ (rho * scale (groups d) / scale (groups (d+1))) * width (d+1) L +
        scale (groups d) * (2 * (grid d : ℚ) ^ 4) := by linarith
    _ = _ := by ring

def leading : ℕ → ℚ
  | 0 => 1
  | d + 1 => leading d * slope (groups d) (grid d)

private theorem slopeLower (d : ℕ) : rho ≤ slope (groups d) (grid d) := by
  unfold slope
  linarith [show (0:ℚ) ≤ 1 / (groups d : ℚ) by positivity,
            show (0:ℚ) ≤ 1 / (grid d : ℚ) by positivity]

private theorem leadingWeighted (r : ℕ) : 0 ≤ leading r ∧
    leading r * scale (groups r) ≤ scale (groups 0) * rho ^ r := by
  induction r with
  | zero => simp [leading]
  | succ d ih =>
    have hk : (48:ℚ) ≤ groups d := by exact_mod_cast Kb48_ge48 d
    have hg : 100 * (groups d : ℚ) ≤ grid d := by exact_mod_cast gridLarge d
    have hs := weightedSlope hk hg
    rw [← Nat.cast_pow, ← groupNext] at hs
    have hn : 0 ≤ rho := by norm_num [rho]
    constructor
    · exact mul_nonneg ih.1 (le_trans hn (slopeLower d))
    · calc leading (d+1) * scale (groups (d+1)) =
              leading d * (slope (groups d) (grid d) * scale (groups (d+1))) := by
                rw [leading]; ring
        _ ≤ leading d * (rho * scale (groups d)) := mul_le_mul_of_nonneg_left hs ih.1
        _ = (leading d * scale (groups d)) * rho := by ring
        _ ≤ (scale (groups 0) * rho ^ d) * rho := mul_le_mul_of_nonneg_right ih.2 hn
        _ = _ := by ring

/-- Every positive depth has a leading coefficient between two fixed multiples of (11/12)^r. -/
theorem leadingEnvelope (r : ℕ) (hr : 1 ≤ r) :
    (45 / 44) * rho ^ r ≤ leading r ∧ leading r ≤ (41 / 40) * rho ^ r := by
  constructor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    induction d with
    | zero => norm_num [leading, groups, grid, slope, Kb, Gs, rho, K0u]
    | succ d ih =>
      have base := ih (by omega)
      have prod := mul_le_mul_of_nonneg_right base (by norm_num [rho] : 0 ≤ rho)
      have grow := mul_le_mul_of_nonneg_left (slopeLower (d+1)) (leadingWeighted (d+1)).1
      rw [leading, pow_succ rho (d + 1)]
      linarith only [show (45/44) * rho ^ (d+1) * rho ≤ leading (d+1) * rho from prod, grow]
  · have h := leadingWeighted r
    have hle := mul_le_mul_of_nonneg_left (scaleBounds r).1 h.1
    have h0 : scale (groups 0) = 41/40 := by norm_num [scale, groups, Kb, K0u]
    rw [h0] at h
    linarith

/-- All floor errors and additive padding included, for any upper bound on the grids used. -/
theorem terminalNormalized (r : ℕ) (L : ℕ) (H : ℚ)
    (budget : ∀ i < r, (grid i : ℚ) ^ 4 ≤ H) :
    rho ^ r * width r L ≤ width 0 (terminal r L) ∧
    width 0 (terminal r L) / scale (groups 0) ≤
      rho ^ r * (width r L / scale (groups r)) + 24 * H * (1 - rho ^ r) := by
  induction r generalizing L with
  | zero => simp [terminal]
  | succ d ih =>
    let l' := Lnext (groups d) (grid d) L
    have prev := ih l' (fun i hi => budget i (by omega))
    have now := stepAt d L
    have hr : 0 ≤ rho ^ d := pow_nonneg (by norm_num [rho]) _
    change _ ≤ width 0 (terminal d l') ∧ width 0 (terminal d l') / _ ≤ _
    constructor
    · calc rho ^ (d + 1) * width (d + 1) L = rho ^ d * (rho * width (d + 1) L) := by ring
        _ ≤ rho ^ d * width d l' := mul_le_mul_of_nonneg_left now.1 hr
        _ ≤ _ := prev.1
    · have hstep : width d l' / scale (groups d) ≤
          rho * (width (d + 1) L / scale (groups (d + 1))) + 2 * H := by
        linarith [now.2, budget d (by omega)]
      calc width 0 (terminal d l') / scale (groups 0)
          ≤ rho ^ d * (width d l' / scale (groups d)) + 24 * H * (1 - rho ^ d) := prev.2
        _ ≤ rho ^ d * (rho * (width (d + 1) L / scale (groups (d + 1))) + 2 * H) +
            24 * H * (1 - rho ^ d) := by gcongr
        _ = _ := by rw [pow_succ]; unfold rho; ring

/-- The maximum G⁴ actually used is bounded by the square of the starting group count. -/
theorem terminalSandwich (r L : ℕ) :
    rho ^ r * width r L ≤ width 0 (terminal r L) ∧
    width 0 (terminal r L) ≤ (41 / 40) * rho ^ r * width r L +
      (123 / 5) * (groups r : ℚ) ^ 2 := by
  have budget : ∀ i < r, (grid i : ℚ) ^ 4 ≤ (groups r : ℚ) ^ 2 := by
    intro i hi
    have hmono := Kb48_mono (show i + 1 ≤ r by omega)
    have hs := Nat.pow_le_pow_left hmono 2
    change groups (i + 1) ^ 2 ≤ groups r ^ 2 at hs
    rw [groupNext, ← pow_mul] at hs
    exact_mod_cast hs
  obtain ⟨lo, hi⟩ := terminalNormalized r L _ budget
  have h0 : scale (groups 0) = 41 / 40 := by norm_num [scale, groups, Kb]
  rw [h0] at hi
  have hi' := (div_le_iff₀ (by norm_num : (0:ℚ) < 41 / 40)).mp hi
  have hw : 0 ≤ width r L := by unfold width; positivity
  have hsc : 0 < scale (groups r) := lt_of_lt_of_le zero_lt_one (scaleBounds r).1
  have hdiv : width r L / scale (groups r) ≤ width r L :=
    (div_le_iff₀ hsc).mpr (by linarith [mul_le_mul_of_nonneg_left (scaleBounds r).1 hw])
  have hr : 0 ≤ rho ^ r := pow_nonneg (by norm_num [rho]) _
  have hmul := mul_le_mul_of_nonneg_left hdiv hr
  have nonneg : 0 ≤ (groups r : ℚ) ^ 2 * rho ^ r := mul_nonneg (sq_nonneg _) hr
  exact ⟨lo, by nlinarith only [hi', hmul, nonneg]⟩

theorem sixthAtTwentyOne :
    1 / 6 < rho ^ 20 ∧ (41 / 40) * rho ^ 21 < 1 / 6 := by norm_num [rho]

/-- Exact closed form of the group schedule, with no fractional powers. -/
theorem groupClosed (r : ℕ) :
    9 * groups r ^ 11 = (9 * 48 ^ 11) ^ (12 ^ r) := by
  induction r with
  | zero => norm_num [groups, Kb, K0u]
  | succ d ih =>
    rw [show groups (d + 1) = 9 * groups d ^ 12 from Kb_succ _ _, pow_succ 12 d, pow_mul, ← ih]
    ring

theorem roundThreshold (b r : ℕ) (hr : 1 ≤ r) :
    r ≤ ellOf b ↔ groups r ^ 40 ≤ b := by
  constructor
  · intro h
    exact le_trans (Nat.pow_le_pow_left (Kb48_mono h) 40) (Kb_ellOf_le (le_trans hr h))
  · exact le_ellOf

/-- On an admissible depth the initial padded width is linear in the input bit length. -/
theorem topWidth (b r : ℕ) (hb : groups r ^ 40 ≤ b) :
    79 * b ≤ groups r ^ 2 * Ltop (groups r) (grid r) (sOf b) ∧
    groups r ^ 2 * Ltop (groups r) (grid r) (sOf b) ≤ 13104 * b := by
  let K := groups r
  let G := grid r
  let s := sOf b
  let S := 2 ^ s
  let L := Ltop K G s
  have hk : 48 ≤ K := Kb48_ge48 r
  have hkpos : 0 < K := by omega
  have hbit : b ≤ 4 * S ^ 4 := n_le_S b
  have hbit' : S ^ 4 ≤ 4 * b + 4 := S_le_n b
  have h40 : K ^ 40 ≤ b := hb
  have h2 : K ^ 2 ≤ b := le_trans (Nat.pow_le_pow_right hkpos (by decide : 2 ≤ 40)) h40
  have hbase : 0 < b := lt_of_lt_of_le (by positivity : 0 < K ^ 40) h40
  have h9 : K ^ 9 ≤ S := by
    have h4 : 4 ≤ K ^ 4 := le_trans (by omega : 4 ≤ K) (Nat.le_self_pow (by decide) _)
    have ha : 4 * (K ^ 9) ^ 4 ≤ K ^ 40 := by
      calc 4 * (K ^ 9) ^ 4 ≤ K ^ 4 * (K ^ 9) ^ 4 := Nat.mul_le_mul_right _ h4
        _ = K ^ 40 := by ring
    by_contra! h
    have hf := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    omega
  have h8 : K ^ 6 ≤ S := le_trans (Nat.pow_le_pow_right hkpos (by decide : 6 ≤ 9)) h9
  have hLlo : K * (10 * (pA s * pA s) * fw s) + G * clP s G < K ^ 3 * (L + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have hfloor : 10 * (pA s * pA s) * fw s < K ^ 2 * L + K ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    calc _ ≤ K * (10 * (pA s * pA s) * fw s) + G * clP s G := Nat.le_add_right _ _
      _ < _ := hLlo
      _ = _ := by ring
  have hnative : 80 * b ≤ 10 * (pA s * pA s) * fw s := by
    rw [pA_S, fw_S]
    change 80 * b ≤ 10 * ((2 * S) * (2 * S)) * (8 * S ^ 2 + 1)
    nlinarith only [hbit, Nat.zero_le (S ^ 2)]
  have htop : K ^ 2 * L ≤ 720 * S ^ 4 + 306 * (G * S ^ 3) := Ntop_S K G s hkpos
  have hg : G = 3 * K ^ 6 := rfl
  have hgs : G * S ^ 3 ≤ 3 * S ^ 4 := by
    rw [hg]
    calc 3 * K ^ 6 * S ^ 3 ≤ 3 * S * S ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h8)
      _ = 3 * S ^ 4 := by ring
  change _ ≤ K ^ 2 * L ∧ K ^ 2 * L ≤ _
  omega

/-- Complete terminal-width comparison with the input bit length including every floor and
    every transition's padding; the threshold holds at the scheduled depth whenever it is positive. -/
theorem terminalInBits (b r : ℕ) (hb : groups r ^ 40 ≤ b) :
    rho ^ r * (79 * (b : ℚ)) ≤ width 0 (terminal r (Ltop (groups r) (grid r) (sOf b))) ∧
    width 0 (terminal r (Ltop (groups r) (grid r) (sOf b))) ≤
      (41 / 40) * rho ^ r * (13104 * b) + (123 / 5) * (groups r : ℚ) ^ 2 := by
  obtain ⟨lo, hi⟩ := topWidth b r hb
  have hrl : 79 * (b : ℚ) ≤ width r (Ltop (groups r) (grid r) (sOf b)) := by
    unfold width; exact_mod_cast lo
  have hrh : width r (Ltop (groups r) (grid r) (sOf b)) ≤ 13104 * (b : ℚ) := by
    unfold width; exact_mod_cast hi
  have res := terminalSandwich r (Ltop (groups r) (grid r) (sOf b))
  have hr : 0 ≤ rho ^ r := pow_nonneg (by norm_num [rho]) _
  refine ⟨le_trans (mul_le_mul_of_nonneg_left hrl hr) res.1, res.2.trans ?_⟩
  gcongr

/-- The remaining logarithmic and parameter terms in the largest per-level exponent. -/
def overhead (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2 * (Nat.log 2 (m + groups 0 + 64) + 1)
  | d + 1, L => max (7 + ePolyL (groups d) (grid d) L m)
      (overhead m d (Lnext (groups d) (grid d) L))

private theorem groupDiscount (d : ℕ) : 44 ≤ rho ^ (d + 1) * (groups d : ℚ) := by
  have h : (48:ℚ) * 2 ^ d ≤ (groups d : ℚ) := by exact_mod_cast Kb48_ge d
  have hr : 0 ≤ rho ^ (d + 1) := pow_nonneg (by norm_num [rho]) _
  have hr2 : 1 ≤ (2 * rho) ^ d := one_le_pow₀ (by norm_num [rho])
  calc (44:ℚ) ≤ 44 * (2 * rho) ^ d := by linarith
    _ = rho ^ (d + 1) * (48 * 2 ^ d) := by rw [pow_succ, mul_pow]; unfold rho; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hr

private theorem levelDiscount (d : ℕ) (w h : ℚ) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    14 * (w + 2 * h) / (groups d : ℚ) ≤
      2 * rho ^ (d + 1) * (w / scale (groups (d + 1))) + h := by
  have hk : (48:ℚ) ≤ groups d := by exact_mod_cast Kb48_ge48 d
  have hpos : 0 < (groups d : ℚ) := by linarith
  have hsc := scaleBounds (d + 1)
  have hspos : 0 < scale (groups (d + 1)) := by linarith
  have hc : 14 / (groups d : ℚ) ≤ 2 * rho ^ (d + 1) / scale (groups (d + 1)) :=
    (div_le_div_iff₀ hpos hspos).mpr (by linarith [groupDiscount d])
  have hp : 28 / (groups d : ℚ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  calc 14 * (w + 2 * h) / (groups d : ℚ) = 14 / (groups d : ℚ) * w + 28 / (groups d : ℚ) * h := by ring
    _ ≤ _ * w + 1 * h := add_le_add (mul_le_mul_of_nonneg_right hc hw) (mul_le_mul_of_nonneg_right hp hh)
    _ = _ := by ring

/-- Quantitative upper bound for the full recursive chain's maximum charged exponent,
    including every interior level and the terminal enumeration. -/
theorem chainExponent (m d L H : ℕ) (hG : ∀ i < d, grid i ^ 4 ≤ H) :
    (chainMax m K0u d L : ℚ) ≤ 2 * rho ^ d * (width d L / scale (groups d)) +
      (overhead m d L : ℚ) + (4 * (d : ℚ) + 1) * H := by
  induction d generalizing L with
  | zero =>
    have hs : scale (groups 0) = 41 / 40 := by norm_num [scale, groups, Kb, K0u]
    simp only [chainMax, eBr, overhead, pow_zero, mul_one, hs, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_add, one_mul]
    unfold width
    push_cast
    change _ ≤ 2 * ((groups 0 : ℚ) ^ 2 * L / (41 / 40)) + _ + _
    have hw : 0 ≤ (groups 0 : ℚ) ^ 2 * L := by positivity
    nlinarith [show 0 ≤ (H : ℚ) by positivity]
  | succ d ih =>
    let K := groups d
    let G := grid d
    let l' := Lnext K G L
    let V := G ^ 4 * L + 2 * H
    have hk : 48 ≤ K := Kb48_ge48 d
    have hg : K ≤ G := K_le_G K
    have hw : width (d+1) L = (G : ℚ) ^ 4 * L := by
      unfold width; rw [groupNext, Nat.cast_pow]; ring
    have gbound : G ^ 4 ≤ H := hG d (by omega)
    have hpow : G * G * (G * G) = G ^ 4 := by ring
    have hstep := N_step K G L hk hg
    rw [hpow] at hstep
    have hV : K ^ 2 * l' ≤ V := by
      change K ^ 2 * Lnext K G L ≤ G ^ 4 * L + 2 * H
      omega
    have hlev := eLev_le K K G L m V (by omega) le_rfl hg (by rw [hpow]; dsimp [V]; omega) hV
    have hlev' : (eLev K G L m : ℚ) ≤ ((14 * V / K : ℕ) : ℚ) +
        7 + (ePolyL K G L m : ℚ) := by exact_mod_cast hlev
    have hdiv : ((14 * V / K : ℕ) : ℚ) ≤ 14 * (V : ℚ) / K := by
      simpa using (Nat.cast_div_le (m := 14 * V) (n := K) (α := ℚ))
    have hVcast : (V : ℚ) = width (d+1) L + 2 * H := by rw [hw]; dsimp [V]; push_cast; ring
    rw [hVcast] at hdiv
    have wc : 0 ≤ width (d+1) L := by rw [hw]; positivity
    have hdisc := levelDiscount d _ H wc (Nat.cast_nonneg _)
    have hOverL : 7 + (ePolyL K G L m : ℚ) ≤ overhead m (d+1) L := by
      exact_mod_cast (le_max_left (7 + ePolyL K G L m) (overhead m d l'))
    have hOverR : (overhead m d l' : ℚ) ≤ overhead m (d+1) L := by
      exact_mod_cast (le_max_right (7 + ePolyL K G L m) (overhead m d l'))
    have rhs := ih l' (fun i hi => hG i (by omega))
    have updated : width d l' / scale (groups d) ≤
        rho * (width (d+1) L / scale (groups (d+1))) + 2 * H := by
      have hcast : (G : ℚ) ^ 4 ≤ H := by exact_mod_cast gbound
      have hh := (stepAt d L).2
      change width d l' / scale (groups d) ≤ _ + 2 * (G : ℚ) ^ 4 at hh
      linarith
    have hr : 0 ≤ 2 * rho ^ d := mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rho]) _)
    have hdterm := mul_le_mul_of_nonneg_left updated hr
    have hrr : rho ^ d ≤ 1 := pow_le_one₀ (by norm_num [rho]) (by norm_num [rho])
    have hpad := mul_le_mul_of_nonneg_right hrr (by positivity : (0:ℚ) ≤ H)
    change ((max (eLev K G L m) (chainMax m K0u d l') : ℕ) : ℚ) ≤ _
    rw [Nat.cast_max]
    apply max_le
    · change ((14 * V / K : ℕ) : ℚ) ≤ 14 * (width (d+1) L + 2 * H) / (groups d : ℚ) at hdiv
      have dpos : 0 ≤ ((d : ℚ) + 1) * H := by positivity
      push_cast
      linarith
    · push_cast
      rw [pow_succ]
      nlinarith only [rhs, hdterm, hpad, hOverR]

theorem depth2048 : ellOf 2048 = 0 := by
  have h : ¬ groups 1 ^ 40 ≤ 2048 := by decide
  have h' := roundThreshold 2048 1 (by decide)
  omega

theorem transform2048 : sOf 2048 = 3 := by
  have hlo : 3 ≤ sOf 2048 := by
    by_contra! h
    have hsmall : 2 ^ sOf 2048 ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show sOf 2048 ≤ 2 by omega)
    have := Nat.pow_le_pow_left hsmall 4
    have := n_le_S 2048
    omega
  let j := sOf 2048 - 1
  have hj : sOf 2048 = j + 1 := by dsimp [j]; omega
  have hmin := sIter_min 2048 2048 j hj
  by_contra! h
  have ht : 16384 ≤ 2 ^ (4 * j + 2) := Nat.pow_le_pow_right
    (by decide : 0 < 2) (show 14 ≤ 4 * j + 2 by omega)
  omega

/-- The actual number of Boolean labels at the terminal enumeration for a b-bit input. -/
def terminalBits (b : ℕ) : ℕ :=
  let r := ellOf b
  groups 0 ^ 2 * terminal r (Ltop (groups r) (grid r) (sOf b))

set_option maxRecDepth 32768 in
theorem terminal2048 : terminalBits 2048 = 90192961866240 := by
  unfold terminalBits
  rw [depth2048, transform2048]
  norm_num [terminal, Ltop, clP, pA_S, fw_S, groups, grid, Kb, Gs]

#print axioms Factoring.Convergence.terminalSandwich
#print axioms Factoring.Convergence.leadingEnvelope
#print axioms Factoring.Convergence.chainExponent
#print axioms Factoring.Convergence.terminalInBits
#print axioms Factoring.Convergence.groupClosed
#print axioms Factoring.Convergence.terminal2048

end Factoring.Convergence
