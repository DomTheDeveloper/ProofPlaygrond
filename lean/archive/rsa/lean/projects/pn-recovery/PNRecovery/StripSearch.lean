module

public import PNRecovery.EuclideanFloorSum
public import PNRecovery.PrefixSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact strip candidates obtained from Euclidean counts and binary prefix search.
By Dom the Developer. -/
namespace PNRecovery.StripSearch
open Finset PNRecovery.FloorSum PNRecovery.PrefixSearch

/-- The integer ordinates in one rational strip column. -/
def linearColumn (a lo hi : ℤ) (m j : ℕ) : Finset ℤ :=
  columnPoints (((a * (j : ℤ) + lo : ℤ) : ℚ) / (m : ℤ))
    (((a * (j : ℤ) + hi : ℤ) : ℚ) / (m : ℤ))

/-- Rational bounds are exactly the original integer strip inequalities. -/
theorem mem_linearColumn (a lo hi : ℤ) (m j : ℕ) (k : ℤ) (hm : 0 < m) :
    k ∈ linearColumn a lo hi m j ↔
      lo ≤ (m : ℤ) * k - a * (j : ℤ) ∧
      (m : ℤ) * k - a * (j : ℤ) ≤ hi := by
  rw [linearColumn, mem_columnPoints]
  have hmQ : (0 : ℚ) < (m : ℤ) := by exact_mod_cast hm
  constructor
  · rintro ⟨hl, hu⟩
    have hl' := (div_le_iff₀ hmQ).mp hl
    have hu' := (le_div_iff₀ hmQ).mp hu
    have hlZ : a * (j : ℤ) + lo ≤ k * (m : ℤ) := by exact_mod_cast hl'
    have huZ : k * (m : ℤ) ≤ a * (j : ℤ) + hi := by exact_mod_cast hu'
    constructor <;> nlinarith
  · rintro ⟨hl, hu⟩
    have hlZ : a * (j : ℤ) + lo ≤ k * (m : ℤ) := by nlinarith
    have huZ : k * (m : ℤ) ≤ a * (j : ℤ) + hi := by nlinarith
    constructor
    · apply (div_le_iff₀ hmQ).mpr
      exact_mod_cast hlZ
    · apply (le_div_iff₀ hmQ).mpr
      exact_mod_cast huZ

/-- The exact signed-floor count, including empty columns. -/
theorem linearColumn_count (a lo hi : ℤ) (m j : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) :
    ((linearColumn a lo hi m j).card : ℤ) =
      (a * (j : ℤ) + hi) / m + ((-a) * (j : ℤ) + (-lo)) / m + 1 := by
  have hmQ : (0 : ℚ) < (m : ℤ) := by exact_mod_cast hm
  have hmZ : (0 : ℤ) ≤ m := by omega
  have hbounds : (((a * (j : ℤ) + lo : ℤ) : ℚ) / (m : ℤ)) ≤
      (((a * (j : ℤ) + hi : ℤ) : ℚ) / (m : ℤ)) := by
    apply div_le_div_of_nonneg_right _ hmQ.le
    exact_mod_cast (show a * (j : ℤ) + lo ≤ a * (j : ℤ) + hi by omega)
  have hneg : - (((a * (j : ℤ) + lo : ℤ) : ℚ) / (m : ℤ)) =
      ((((-a) * (j : ℤ) + (-lo) : ℤ) : ℚ) / (m : ℤ)) := by
    push_cast
    ring
  rw [linearColumn, column_count _ _ hbounds, hneg]
  simp only [Int.floor_div_cast_of_nonneg hmZ, Int.floor_intCast]

/-- Prefix cardinality expressed by two proved Euclidean floor sums. -/
theorem prefix_count_formula (a lo hi : ℤ) (m n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) :
    (∑ j ∈ range n, ((linearColumn a lo hi m j).card : ℤ)) =
      signedEuclideanSum n m a hi + signedEuclideanSum n m (-a) (-lo) + n := by
  rw [signed_euclidean_correct _ _ _ _ hm, signed_euclidean_correct _ _ _ _ hm]
  unfold affineFloorSum
  calc
    _ = ∑ j ∈ range n,
        ((a * (j : ℤ) + hi) / m + ((-a) * (j : ℤ) + (-lo)) / m + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact linearColumn_count a lo hi m j hm hlohi
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Computable count; only the Euclidean algorithms are evaluated. -/
def fastPrefix (a lo hi : ℤ) (m n : ℕ) : ℕ :=
  (signedEuclideanSum n m a hi + signedEuclideanSum n m (-a) (-lo) + n).toNat

theorem fastPrefix_correct (a lo hi : ℤ) (m n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) :
    fastPrefix a lo hi m n = ∑ j ∈ range n, (linearColumn a lo hi m j).card := by
  unfold fastPrefix
  rw [← prefix_count_formula a lo hi m n hm hlohi, ← Nat.cast_sum]
  exact Int.toNat_natCast _

theorem fastPrefix_monotone (a lo hi : ℤ) (m : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) : Monotone (fastPrefix a lo hi m) := by
  intro x y hxy
  rw [fastPrefix_correct a lo hi m x hm hlohi, fastPrefix_correct a lo hi m y hm hlohi]
  exact column_prefix_monotone _ hxy

theorem fastPrefix_zero (a lo hi : ℤ) (m : ℕ) (hm : 0 < m) (hlohi : lo ≤ hi) :
    fastPrefix a lo hi m 0 = 0 := by
  rw [fastPrefix_correct a lo hi m 0 hm hlohi]
  simp

theorem fastPrefix_step (a lo hi : ℤ) (m n : ℕ) (hm : 0 < m) (hlohi : lo ≤ hi) :
    fastPrefix a lo hi m (n + 1) =
      fastPrefix a lo hi m n + (linearColumn a lo hi m n).card := by
  rw [fastPrefix_correct a lo hi m (n + 1) hm hlohi,
    fastPrefix_correct a lo hi m n hm hlohi, Finset.sum_range_succ]

/-- Binary search locates the column containing a requested positive rank.
The result certifies a strict count step, hence an actual nonempty column. -/
def rankColumn (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m) (hlohi : lo ≤ hi)
    (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n) :
    {j : ℕ // j < n ∧ fastPrefix a lo hi m j < k ∧
      k ≤ fastPrefix a lo hi m (j + 1) ∧ (linearColumn a lo hi m j).Nonempty} := by
  obtain ⟨r, hrn, hrank, hfirst⟩ :=
    kthPrefix (fastPrefix a lo hi m) (fastPrefix_monotone a lo hi m hm hlohi)
      k n hk hcount
  have hrpos : 0 < r := by
    by_contra h
    have hrzero : r = 0 := by omega
    rw [hrzero, fastPrefix_zero a lo hi m hm hlohi] at hrank
    omega
  have hrpred : r - 1 + 1 = r := by omega
  have hbefore := hfirst (r - 1) (by omega)
  have hstep := fastPrefix_step a lo hi m (r - 1) hm hlohi
  rw [hrpred] at hstep
  have hcard : 0 < (linearColumn a lo hi m (r - 1)).card := by omega
  exact ⟨r - 1, by omega, hbefore, by simpa only [hrpred] using hrank,
    Finset.card_pos.mp hcard⟩

theorem rankColumn_correct (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n) :
    let j := (rankColumn a lo hi m k n hm hlohi hk hcount).val
    j < n ∧ fastPrefix a lo hi m j < k ∧
      k ≤ fastPrefix a lo hi m (j + 1) ∧ (linearColumn a lo hi m j).Nonempty :=
  (rankColumn a lo hi m k n hm hlohi hk hcount).property

/-- The least integer satisfying the lower rational bound; no point enumeration
is required to calculate this ordinate. -/
def lowerOrdinate (a lo : ℤ) (m j : ℕ) : ℤ :=
  ⌈(((a * (j : ℤ) + lo : ℤ) : ℚ) / (m : ℤ))⌉

theorem lowerOrdinate_mem (a lo hi : ℤ) (m j : ℕ)
    (hne : (linearColumn a lo hi m j).Nonempty) :
    lowerOrdinate a lo m j ∈ linearColumn a lo hi m j := by
  obtain ⟨k, hk⟩ := hne
  simp only [linearColumn, columnPoints, Finset.mem_Icc] at hk ⊢
  exact ⟨le_rfl, hk.1.trans hk.2⟩

/-- A concrete candidate point, obtained from binary prefix search and one ceiling.
Its ordinate is the lowest in the selected rank's column. -/
def candidateAtRank (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n) :
    {z : ℕ × ℤ // z.1 < n ∧ lo ≤ (m : ℤ) * z.2 - a * (z.1 : ℤ) ∧
      (m : ℤ) * z.2 - a * (z.1 : ℤ) ≤ hi} := by
  let c := rankColumn a lo hi m k n hm hlohi hk hcount
  let y := lowerOrdinate a lo m c.val
  have hmem : y ∈ linearColumn a lo hi m c.val :=
    lowerOrdinate_mem a lo hi m c.val c.property.2.2.2
  exact ⟨(c.val, y), c.property.1,
    (mem_linearColumn a lo hi m c.val y hm).mp hmem⟩

theorem candidateAtRank_correct (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n) :
    let z := (candidateAtRank a lo hi m k n hm hlohi hk hcount).val
    z.1 < n ∧ lo ≤ (m : ℤ) * z.2 - a * (z.1 : ℤ) ∧
      (m : ℤ) * z.2 - a * (z.1 : ℤ) ≤ hi :=
  (candidateAtRank a lo hi m k n hm hlohi hk hcount).property

/-- Narrow columns contain at most one grid point. -/
theorem linearColumn_count_le_one (a lo hi : ℤ) (m j : ℕ) (hm : 0 < m)
    (hwidth : hi - lo < (m : ℤ)) : (linearColumn a lo hi m j).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  rw [mem_linearColumn a lo hi m j x hm] at hx
  rw [mem_linearColumn a lo hi m j y hm] at hy
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · have hgap : x + 1 ≤ y := by omega
    nlinarith
  · have hgap : y + 1 ≤ x := by omega
    nlinarith

/-- Substituting a rectangular affine grid converts a geometric strip to exactly
the integer inequalities counted and searched above. Here B may be Q*h. -/
theorem grid_strip_membership (B r C J x0 y0 a0 b : ℤ) (m j : ℕ) (k : ℤ)
    (hm : 0 < m) (hmcoeff : (m : ℤ) = B * b) :
    k ∈ linearColumn (r * a0) (C - B * y0 + r * x0)
        (J - B * y0 + r * x0) m j ↔
      C ≤ B * (y0 + b * k) - r * (x0 + a0 * (j : ℤ)) ∧
      B * (y0 + b * k) - r * (x0 + a0 * (j : ℤ)) ≤ J := by
  rw [mem_linearColumn _ _ _ _ _ _ hm, hmcoeff]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> nlinarith

/-- When columns contain at most one point, the selected column has exactly
one new point and the requested rank is its full prefix rank. -/
theorem rankColumn_exact_rank (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n)
    (hwidth : hi - lo < (m : ℤ)) :
    let j := (rankColumn a lo hi m k n hm hlohi hk hcount).val
    fastPrefix a lo hi m j + 1 = k := by
  let c := rankColumn a lo hi m k n hm hlohi hk hcount
  change fastPrefix a lo hi m c.val + 1 = k
  have hc := c.property
  have hs := fastPrefix_step a lo hi m c.val hm hlohi
  have hw := linearColumn_count_le_one a lo hi m c.val hm hwidth
  omega

/-- Distinct positive ranks locate distinct columns in a narrow strip. -/
theorem rankColumn_ne (a lo hi : ℤ) (m k₁ k₂ n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hc₁ : k₁ ≤ fastPrefix a lo hi m n) (hc₂ : k₂ ≤ fastPrefix a lo hi m n)
    (hwidth : hi - lo < (m : ℤ)) (hne : k₁ ≠ k₂) :
    (rankColumn a lo hi m k₁ n hm hlohi hk₁ hc₁).val ≠
      (rankColumn a lo hi m k₂ n hm hlohi hk₂ hc₂).val := by
  intro heq
  have h₁ := rankColumn_exact_rank a lo hi m k₁ n hm hlohi hk₁ hc₁ hwidth
  have h₂ := rankColumn_exact_rank a lo hi m k₂ n hm hlohi hk₂ hc₂ hwidth
  dsimp only at h₁ h₂
  rw [heq] at h₁
  omega

/-- The point-producing algorithm retains the searched column. -/
theorem candidateAtRank_fst (a lo hi : ℤ) (m k n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk : 0 < k) (hcount : k ≤ fastPrefix a lo hi m n) :
    (candidateAtRank a lo hi m k n hm hlohi hk hcount).val.1 =
      (rankColumn a lo hi m k n hm hlohi hk hcount).val := rfl

/-- The first two ranks, or any two distinct ranks, return distinct concrete
strip points whenever every column has width less than one lattice spacing. -/
theorem candidateAtRank_ne (a lo hi : ℤ) (m k₁ k₂ n : ℕ) (hm : 0 < m)
    (hlohi : lo ≤ hi) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hc₁ : k₁ ≤ fastPrefix a lo hi m n) (hc₂ : k₂ ≤ fastPrefix a lo hi m n)
    (hwidth : hi - lo < (m : ℤ)) (hne : k₁ ≠ k₂) :
    (candidateAtRank a lo hi m k₁ n hm hlohi hk₁ hc₁).val ≠
      (candidateAtRank a lo hi m k₂ n hm hlohi hk₂ hc₂).val := by
  intro heq
  have hfst := congrArg Prod.fst heq
  rw [candidateAtRank_fst, candidateAtRank_fst] at hfst
  exact rankColumn_ne a lo hi m k₁ k₂ n hm hlohi hk₁ hk₂ hc₁ hc₂ hwidth hne hfst

end PNRecovery.StripSearch
