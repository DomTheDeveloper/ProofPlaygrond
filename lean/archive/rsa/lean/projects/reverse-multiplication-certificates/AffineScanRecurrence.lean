import AffineScan

/-!
# Exact iteration of additive affine-product updates

By Dom the Developer.

The one-step algebra in `AffineScan` is lifted to every prefix of an
iteration.  The input is an already specified affine row.  These theorems
verify its residue and product accumulators; they do not choose a factor
row, bound the number of rows searched, or prove a runtime bound.
-/

namespace ReverseRoutes.AffineScan

/-- An arithmetic state for evaluating a supplied affine row. -/
structure RowState where
  residue : Int
  first : Int
  second : Int
  product : Int
  difference : Int
  correction : Int
  deriving Repr, DecidableEq

/-- All arithmetic meanings of the six state components. -/
def RowInvariant (M B b : Int) (s : RowState) : Prop :=
  0 ≤ s.residue ∧ s.residue < M ∧
  s.second = b + M * s.residue ∧
  s.product = s.first * s.second ∧
  s.difference = M * s.second + M * B * s.first + M * M * B ∧
  s.correction = M * M * (s.first + M)

def initialRow (M B b q v : Int) : RowState :=
  let p := b + M * v
  ⟨v, q, p, q * p, M * p + M * B * q + M * M * B,
    M * M * (q + M)⟩

/-- A step uses a binary wrap correction and additive accumulator updates. -/
def advanceRow (M B : Int) (s : RowState) : RowState :=
  let e := wrapBit M B s.residue
  ⟨s.residue + B - e * M,
    s.first + M,
    s.second + M * B - e * M * M,
    s.product + s.difference - e * s.correction,
    s.difference + 2 * M * M * B - e * M * M * M,
    s.correction + M * M * M⟩

def iterateRow (M B : Int) (s : RowState) : Nat → RowState
  | 0 => s
  | n + 1 => advanceRow M B (iterateRow M B s n)

theorem initialRow_invariant (M B b q v : Int)
    (hv0 : 0 ≤ v) (hvM : v < M) :
    RowInvariant M B b (initialRow M B b q v) := by
  exact ⟨hv0, hvM, rfl, rfl, rfl, rfl⟩

/-- The wrap multiplier is always exactly zero or one. -/
theorem wrapBit_binary (M B v : Int) :
    wrapBit M B v = 0 ∨ wrapBit M B v = 1 := by
  simp only [wrapBit]
  split <;> simp

/-- The modular residue interpretation is valid at every invariant state. -/
theorem advanceRow_residue (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) :
    (advanceRow M B s).residue = (s.residue + B) % M := by
  exact (canonical_residue_step M B s.residue hM hB0 hBM hs.1 hs.2.1).symm

/-- Every step preserves all six exact arithmetic meanings. -/
theorem advanceRow_invariant (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) :
    RowInvariant M B b (advanceRow M B s) := by
  obtain ⟨hv0, hvM, hp, hF, hD, hW⟩ := hs
  have hv := canonical_residue_step M B s.residue hM hB0 hBM hv0 hvM
  have hi := simultaneous_step s.first s.second M B
    (wrapBit M B s.residue) s.product s.difference s.correction hF hD hW
  refine ⟨?_, ?_, ?_, hi.1, hi.2.1, hi.2.2⟩
  · change 0 ≤ s.residue + B - wrapBit M B s.residue * M
    rw [← hv]
    exact Int.emod_nonneg _ (by omega)
  · change s.residue + B - wrapBit M B s.residue * M < M
    rw [← hv]
    exact Int.emod_lt_of_pos _ hM
  · change s.second + M * B - wrapBit M B s.residue * M * M =
      b + M * (s.residue + B - wrapBit M B s.residue * M)
    rw [hp]
    exact (operand_step b M s.residue B (wrapBit M B s.residue)).symm

/-- Every finite prefix preserves the exact product and all update invariants. -/
theorem iterateRow_invariant (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat) :
    RowInvariant M B b (iterateRow M B s n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact advanceRow_invariant M B b _ hM hB0 hBM ih

/-- The first operand is an arithmetic progression at every prefix. -/
theorem iterateRow_first (M B : Int) (s : RowState) (n : Nat) :
    (iterateRow M B s n).first = s.first + (n : Int) * M := by
  induction n with
  | zero => simp [iterateRow]
  | succ n ih =>
    change (iterateRow M B s n).first + M = _
    rw [ih]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- The residue is the direct affine residue, independently of iteration length. -/
theorem iterateRow_residue (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat) :
    (iterateRow M B s n).residue = (s.residue + (n : Int) * B) % M := by
  induction n with
  | zero =>
    simp only [iterateRow, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact (Int.emod_eq_of_lt hs.1 hs.2.1).symm
  | succ n ih =>
    have hn := iterateRow_invariant M B b s hM hB0 hBM hs n
    rw [iterateRow, advanceRow_residue M B b _ hM hB0 hBM hn, ih]
    rw [Int.emod_add_emod]
    congr 1
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
      Int.add_assoc]

/-- Exact closed product formula for the additive evaluator at every prefix. -/
theorem iterateRow_product (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat) :
    (iterateRow M B s n).product =
      (s.first + (n : Int) * M) *
        (b + M * ((s.residue + (n : Int) * B) % M)) := by
  have hn := iterateRow_invariant M B b s hM hB0 hBM hs n
  rw [hn.2.2.2.1, hn.2.2.1, iterateRow_first M B s n,
    iterateRow_residue M B b s hM hB0 hBM hs n]

/-- The number of residue wraps in the first `n` steps. -/
def cumulativeWraps (M B : Int) (s : RowState) : Nat → Int
  | 0 => 0
  | n + 1 => cumulativeWraps M B s n +
      wrapBit M B (iterateRow M B s n).residue

theorem cumulativeWraps_bounds (M B : Int) (s : RowState) (n : Nat) :
    0 ≤ cumulativeWraps M B s n ∧ cumulativeWraps M B s n ≤ (n : Int) := by
  induction n with
  | zero => simp [cumulativeWraps]
  | succ n ih =>
    have he := wrapBit_binary M B (iterateRow M B s n).residue
    simp only [cumulativeWraps, Int.natCast_add, Int.natCast_one]
    omega

/-- Total residue displacement is the affine displacement minus all wraps. -/
theorem iterateRow_residue_balance (M B : Int) (s : RowState) (n : Nat) :
    (iterateRow M B s n).residue =
      s.residue + (n : Int) * B - cumulativeWraps M B s n * M := by
  induction n with
  | zero => simp [iterateRow, cumulativeWraps]
  | succ n ih =>
    change (iterateRow M B s n).residue + B -
      wrapBit M B (iterateRow M B s n).residue * M = _
    rw [ih]
    simp only [cumulativeWraps, Int.natCast_add, Int.natCast_one]
    grind

/-- The second operand has an exact finite displacement formula. -/
theorem iterateRow_second (M B : Int) (s : RowState) (n : Nat) :
    (iterateRow M B s n).second =
      s.second + (n : Int) * M * B - cumulativeWraps M B s n * M * M := by
  induction n with
  | zero => simp [iterateRow, cumulativeWraps]
  | succ n ih =>
    change (iterateRow M B s n).second + M * B -
      wrapBit M B (iterateRow M B s n).residue * M * M = _
    rw [ih]
    simp only [cumulativeWraps, Int.natCast_add, Int.natCast_one]
    grind

/-- The first-difference accumulator includes exactly the cumulative wrap correction. -/
theorem iterateRow_difference (M B : Int) (s : RowState) (n : Nat) :
    (iterateRow M B s n).difference =
      s.difference + 2 * (n : Int) * M * M * B -
        cumulativeWraps M B s n * M * M * M := by
  induction n with
  | zero => simp [iterateRow, cumulativeWraps]
  | succ n ih =>
    change (iterateRow M B s n).difference + 2 * M * M * B -
      wrapBit M B (iterateRow M B s n).residue * M * M * M = _
    rw [ih]
    simp only [cumulativeWraps, Int.natCast_add, Int.natCast_one]
    grind

/-- The correction accumulator itself is an arithmetic progression. -/
theorem iterateRow_correction (M B : Int) (s : RowState) (n : Nat) :
    (iterateRow M B s n).correction =
      s.correction + (n : Int) * M * M * M := by
  induction n with
  | zero => simp [iterateRow]
  | succ n ih =>
    change (iterateRow M B s n).correction + M * M * M = _
    rw [ih]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-- Cumulative binary wrap decisions equal one Euclidean quotient exactly. -/
theorem cumulativeWraps_eq_quotient (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat) :
    cumulativeWraps M B s n = (s.residue + (n : Int) * B) / M := by
  have hn := iterateRow_invariant M B b s hM hB0 hBM hs n
  have hr := iterateRow_residue_balance M B s n
  have he : s.residue + (n : Int) * B =
      (iterateRow M B s n).residue + cumulativeWraps M B s n * M := by
    omega
  rw [he, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt hn.1 hn.2.1, Int.zero_add]

/-- Exact quadratic finite-difference formula, with the complete wrap term. -/
theorem iterateRow_product_quadratic (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat) :
    (iterateRow M B s n).product =
      s.product + (n : Int) * s.difference +
        (n : Int) * ((n : Int) - 1) * M * M * B -
        cumulativeWraps M B s n * M * M * (s.first + (n : Int) * M) := by
  have hn := iterateRow_invariant M B b s hM hB0 hBM hs n
  rw [hn.2.2.2.1, iterateRow_first, iterateRow_second, hs.2.2.2.1, hs.2.2.2.2.1]
  grind

/-- An interval that stays below the modulus has the uncorrected quadratic formula. -/
theorem iterateRow_product_no_wrap (M B b : Int) (s : RowState)
    (hM : 0 < M) (hB0 : 0 ≤ B) (hBM : B < M)
    (hs : RowInvariant M B b s) (n : Nat)
    (hbelow : s.residue + (n : Int) * B < M) :
    (iterateRow M B s n).product =
      s.product + (n : Int) * s.difference +
        (n : Int) * ((n : Int) - 1) * M * M * B := by
  have hnonneg : 0 ≤ s.residue + (n : Int) * B := by
    have hr : 0 ≤ s.residue := hs.1
    have hn : (0 : Int) ≤ n := Int.natCast_nonneg n
    have hm : 0 ≤ (n : Int) * B := Int.mul_nonneg hn hB0
    omega
  rw [iterateRow_product_quadratic M B b s hM hB0 hBM hs n,
    cumulativeWraps_eq_quotient M B b s hM hB0 hBM hs n,
    Int.ediv_eq_zero_of_lt hnonneg hbelow]
  simp

end ReverseRoutes.AffineScan
