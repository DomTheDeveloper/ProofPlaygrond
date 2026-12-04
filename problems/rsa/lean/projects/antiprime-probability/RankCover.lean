import Lean.Elab.Tactic.Omega

/-! A ranked interval cover for arbitrary natural-number centers. -/
namespace Antiprime.RankCover

def dist (c q : Nat) : Nat := (q - c) + (c - q)

def rows (W U : Nat) : List Nat := List.range (min W U)

def tileStart (U w j : Nat) : Nat := min (1 + j * w) (U + 1 - w)

def starts (U w L H : Nat) : List Nat :=
  if L ≤ H then
    let first := (L - 1) / w
    let last := (H - 1) / w
    (List.range (last - first + 1)).map (fun t => tileStart U w (first + t))
  else []

def rankColumns (B W U i c : Nat) : List Nat :=
  let r := B ^ 2 / i
  starts U (min W U) (max 1 (c - r)) (min U (c + r))

def columnsWith (B W U : Nat) (center : Nat → Nat) : List Nat :=
  (List.range B).flatMap (fun z => rankColumns B W U (z + 1) (center (z + 1)))

def columns (B U : Nat) (center : Nat → Nat) : List Nat :=
  columnsWith B B U center

private theorem div_upper (n w : Nat) (hw : 0 < w) :
    n < (n / w) * w + w := by
  simpa [Nat.mul_add, Nat.mul_comm] using Nat.lt_mul_div_succ n hw

theorem mem_starts {w L H U q : Nat} (hw : 0 < w) (hpos : 0 < q)
    (hL : L ≤ q) (hH : q ≤ H) (hU : q ≤ U) :
    ∃ a < w, ∃ b ∈ starts U w L H, a + b = q := by
  let j := (q - 1) / w
  let f := (L - 1) / w
  let g := (H - 1) / w
  have hfj : f ≤ j := Nat.div_le_div_right (by omega)
  have hjg : j ≤ g := Nat.div_le_div_right (by omega)
  have hm : tileStart U w j ∈ starts U w L H := by
    simp only [starts, ite_eq_left (Nat.le_trans hL hH), List.mem_map, List.mem_range]
    refine ⟨j - f, ?_, ?_⟩
    · change j - f < g - f + 1
      omega
    · congr 1
      change f + (j - f) = j
      omega
  have hj0 : j * w ≤ q - 1 := Nat.div_mul_le_self _ _
  have hj1 : q - 1 < j * w + w := div_upper _ _ hw
  refine ⟨q - tileStart U w j, ?_, tileStart U w j, hm, ?_⟩ <;>
    unfold tileStart <;> omega

theorem coverWith {B W U i q : Nat} (center : Nat → Nat) (hW : 0 < W)
    (hpos : 0 < q) (hU : q ≤ U) (hi : 0 < i) (hir : i ≤ B)
    (budget : i * dist (center i) q ≤ B ^ 2) :
    ∃ a ∈ rows W U, ∃ b ∈ columnsWith B W U center, a + b = q := by
  have dr : dist (center i) q ≤ B ^ 2 / i :=
    (Nat.le_div_iff_mul_le hi).2 (by simpa [Nat.mul_comm] using budget)
  unfold dist at dr
  have hL : max 1 (center i - B ^ 2 / i) ≤ q := by omega
  have hH : q ≤ min U (center i + B ^ 2 / i) := by omega
  obtain ⟨a, ha, b, hb, eq⟩ :=
    mem_starts (w := min W U) (by omega) hpos hL hH hU
  refine ⟨a, List.mem_range.mpr ha, b, List.mem_flatMap.mpr ?_, eq⟩
  refine ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
  have hz : i - 1 + 1 = i := by omega
  simpa only [hz, rankColumns] using hb

theorem sum_boundsWith {B W U a b : Nat} {center : Nat → Nat}
    (ha : a ∈ rows W U) (hb : b ∈ columnsWith B W U center) :
    1 ≤ a + b ∧ a + b ≤ U := by
  have har : a < min W U := List.mem_range.mp ha
  obtain ⟨z, _, hz⟩ := List.mem_flatMap.mp hb
  unfold rankColumns starts at hz
  dsimp only at hz
  split at hz
  · obtain ⟨t, _, ht⟩ := List.mem_map.mp hz
    unfold tileStart at ht
    omega
  · simp at hz

theorem cover {B U i q : Nat} (center : Nat → Nat)
    (hpos : 0 < q) (hU : q ≤ U) (hi : 0 < i) (hir : i ≤ B)
    (budget : i * dist (center i) q ≤ B ^ 2) :
    ∃ a ∈ rows B U, ∃ b ∈ columns B U center, a + b = q :=
  coverWith center (by omega) hpos hU hi hir budget

theorem sum_bounds {B U a b : Nat} {center : Nat → Nat}
    (ha : a ∈ rows B U) (hb : b ∈ columns B U center) :
    1 ≤ a + b ∧ a + b ≤ U := sum_boundsWith ha hb

private theorem blockCount {L H w : Nat} (hw : 0 < w) (hL : 0 < L) (hLH : L ≤ H) :
    (H - 1) / w - (L - 1) / w + 1 ≤ 2 + (H - L) / w := by
  let j := (H - 1) / w
  let f := (L - 1) / w
  let n := (H - L) / w
  have hj : j * w ≤ H - 1 := Nat.div_mul_le_self _ _
  have hf : L - 1 < f * w + w := div_upper _ _ hw
  have hn : H - L < n * w + w := div_upper _ _ hw
  have hprod : j * w < (f + n + 2) * w := by
    rw [Nat.add_mul, Nat.add_mul, Nat.two_mul]
    omega
  have hq : j < f + n + 2 := Nat.lt_of_mul_lt_mul_right hprod
  have hfj : f ≤ j := Nat.div_le_div_right (by omega)
  change j - f + 1 ≤ 2 + n
  omega

theorem starts_length_le {U w L H : Nat} (hw : 0 < w) (hL : 0 < L) :
    (starts U w L H).length ≤ 2 + (H - L) / w := by
  unfold starts
  split
  · rename_i hLH
    simpa only [List.length_map, List.length_range] using blockCount hw hL hLH
  · simp

theorem rankColumns_length_le {B W U i c : Nat} (hw : 0 < min W U) :
    (rankColumns B W U i c).length ≤ 2 + (2 * (B ^ 2 / i)) / (min W U) := by
  let r := B ^ 2 / i
  have hspan : min U (c + r) - max 1 (c - r) ≤ 2 * r := by omega
  exact Nat.le_trans (starts_length_le hw (by omega))
    (Nat.add_le_add_left (Nat.div_le_div_right hspan) _)

/-- Each rank contributes at most two boundary blocks plus its weighted share. -/
theorem rankColumns_harmonic {B W U i c : Nat} (hW : 0 < W) (hU : 0 < U)
    (hi : 0 < i) :
    (rankColumns B W U i c).length ≤ 2 + (2 * B ^ 2) / (i * W) := by
  by_cases hWU : W ≤ U
  · let r := B ^ 2 / i
    let t := (2 * r) / W
    have ht : t * W ≤ 2 * r := Nat.div_mul_le_self _ _
    have hr : r * i ≤ B ^ 2 := Nat.div_mul_le_self _ _
    have htw : t * (i * W) ≤ 2 * B ^ 2 := calc
      t * (i * W) = t * W * i := by rw [Nat.mul_comm i W, Nat.mul_assoc]
      _ ≤ (2 * r) * i := Nat.mul_le_mul_right _ ht
      _ = 2 * (r * i) := Nat.mul_assoc _ _ _
      _ ≤ 2 * B ^ 2 := Nat.mul_le_mul_left _ hr
    have hdiv := (Nat.le_div_iff_mul_le (Nat.mul_pos hi hW)).2 htw
    have hc := rankColumns_length_le (B := B) (W := W) (U := U) (i := i) (c := c)
      (by omega)
    rw [Nat.min_eq_left hWU] at hc
    exact Nat.le_trans hc (Nat.add_le_add_left hdiv _)
  · have hwu : min W U = U := by omega
    unfold rankColumns starts
    rw [hwu]
    dsimp only
    split
    · rename_i hLH
      simp only [List.length_map, List.length_range]
      have hl : min U (c + B ^ 2 / i) - 1 < U := by omega
      rw [Nat.div_eq_of_lt hl, Nat.zero_sub, Nat.zero_add]
      exact Nat.le_add_right_of_le (by decide : 1 ≤ 2)
    · simp

private theorem sumMap_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem columnsWith_length_le {B W U : Nat} (center : Nat → Nat)
    (hW : 0 < W) (hU : 0 < U) :
    (columnsWith B W U center).length ≤
      ((List.range B).map (fun z => 2 + (2 * B ^ 2) / ((z + 1) * W))).sum := by
  unfold columnsWith
  rw [List.length_flatMap]
  exact sumMap_mono _ _ _ (fun _ => rankColumns_harmonic hW hU (by omega))

/-- The weighted displacement condition describes the clipped interval exactly. -/
theorem budget_iff_interval {B U c i q : Nat} (hi : 0 < i)
    (hq : 0 < q) (hu : q ≤ U) :
    i * dist c q ≤ B ^ 2 ↔
      max 1 (c - B ^ 2 / i) ≤ q ∧ q ≤ min U (c + B ^ 2 / i) := by
  rw [Nat.mul_comm i (dist c q), ← Nat.le_div_iff_mul_le hi]
  unfold dist
  omega

end Antiprime.RankCover
