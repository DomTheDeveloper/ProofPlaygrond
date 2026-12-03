import Std

/-!
# Universal square-histogram regrouping

Public byline: Dom the Developer.

All sums have explicit natural bounds and histogram bins are residues in
[0,D). The cyclic predecessor is represented without truncated subtraction:
`previousResidue D t = (t + (D - 1)) % D` for positive D.

The histogram counts actual square residues. The collision count is separately
defined from x²-y²=1. Regrouping needs positivity of D, but not oddness,
primality, squarefreeness, or a supplied factorization.

An executable array builder is proved to implement the frequency specification
by an accumulator invariant. A subsequent shared-table scan is proved equal
to the direct pair count. The explicit counters certify D source evaluations,
D retained entries, and D product terms; they do not model arithmetic bits,
allocation, wall-clock time, or a separate Python implementation.
-/

namespace CertifiedCollision.SquareHistogram

/-- Sum the values at 0,...,n-1. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr (f g : Nat → Nat) (n : Nat)
    (same : ∀ i, i < n → f i = g i) : sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, sumRange, same n (by omega), ih (by
      intro i within
      exact same i (by omega))]

theorem sumRange_zero (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

/-- A finite delta sum, with the range condition explicit. -/
theorem sumRange_delta (f : Nat → Nat) (n t : Nat) :
    sumRange (fun i => if i = t then f i else 0) n =
      if t < n then f t else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange, ih]
    by_cases within : t < n
    · have different : n ≠ t := by omega
      simp [within, different, show t < n + 1 by omega]
    · by_cases last : n = t
      · subst t
        simp
      · have outside : ¬ t < n + 1 := by omega
        simp [within, last, outside]

/-- Count actual source indices in one fiber of a key function. -/
def fiberCount (key : Nat → Nat) (n t : Nat) : Nat :=
  sumRange (fun i => if t = key i then 1 else 0) n

/-- Exact finite regrouping by a bounded key. Source and bin ranges may differ. -/
theorem weighted_regroup (key weight : Nat → Nat) (n bins : Nat)
    (bounded : ∀ i, i < n → key i < bins) :
    sumRange (fun i => weight (key i)) n =
      sumRange (fun t => fiberCount key n t * weight t) bins := by
  induction n with
  | zero => simp only [sumRange, fiberCount, Nat.zero_mul, sumRange_zero]
  | succ n ih =>
    have smaller := ih (by
      intro i within
      exact bounded i (by omega))
    have last := bounded n (by omega)
    calc
      sumRange (fun i => weight (key i)) (n + 1) =
          sumRange (fun t => fiberCount key n t * weight t) bins + weight (key n) := by
            rw [sumRange, smaller]
      _ = sumRange (fun t => fiberCount key n t * weight t) bins +
          sumRange (fun t => if t = key n then weight t else 0) bins := by
            rw [sumRange_delta, if_pos last]
      _ = sumRange (fun t => fiberCount key n t * weight t +
          (if t = key n then weight t else 0)) bins := (sumRange_add _ _ _).symm
      _ = sumRange (fun t => fiberCount key (n + 1) t * weight t) bins := by
        apply sumRange_congr
        intro t _
        change fiberCount key n t * weight t + (if t = key n then weight t else 0) =
          (fiberCount key n t + (if t = key n then 1 else 0)) * weight t
        by_cases equal : t = key n <;> simp [equal, Nat.add_mul]

def squareResidue (D x : Nat) : Nat := x * x % D

/-- The canonical residue of t-1; unlike natural t-1 this wraps at zero. -/
def previousResidue (D t : Nat) : Nat := (t + (D - 1)) % D

theorem squareResidue_lt (D x : Nat) (positive : 0 < D) : squareResidue D x < D :=
  Nat.mod_lt _ positive

theorem previousResidue_lt (D t : Nat) (positive : 0 < D) : previousResidue D t < D :=
  Nat.mod_lt _ positive

theorem previousResidue_after_successor (D t : Nat) (positive : 0 < D) :
    previousResidue D ((t + 1) % D) = t % D := by
  unfold previousResidue
  rw [Nat.mod_add_mod]
  have identity : t + 1 + (D - 1) = t + D := by omega
  rw [identity, Nat.add_mod_right]

theorem successor_after_previousResidue (D t : Nat) (positive : 0 < D) :
    (previousResidue D t + 1) % D = t % D := by
  unfold previousResidue
  rw [Nat.mod_add_mod]
  have identity : t + (D - 1) + 1 = t + D := by omega
  rw [identity, Nat.add_mod_right]

/-- Modular classification with canonical square-residue bounds. -/
theorem collision_iff_histogram_index (D x y : Nat) (positive : 0 < D) :
    squareResidue D x = (squareResidue D y + 1) % D ↔
      squareResidue D y = previousResidue D (squareResidue D x) := by
  constructor
  · intro collision
    rw [collision, previousResidue_after_successor D _ positive]
    exact (Nat.mod_eq_of_lt (squareResidue_lt D y positive)).symm
  · intro fiber
    rw [fiber, successor_after_previousResidue D _ positive]
    exact (Nat.mod_eq_of_lt (squareResidue_lt D x positive)).symm

/-- The residue condition is exactly x²-y²=1 under signed integer subtraction.
In particular the x=0 boundary is not truncated. -/
theorem collision_iff_signed_congruence (D x y : Nat) :
    squareResidue D x = (squareResidue D y + 1) % D ↔
      ((x : Int) * (x : Int) - (y : Int) * (y : Int) - 1) % (D : Int) = 0 := by
  unfold squareResidue
  rw [Nat.mod_add_mod, ← Int.ofNat_inj]
  simp only [Int.ofNat_emod, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have identity : (x : Int) * (x : Int) - ((y : Int) * (y : Int) + 1) =
      (x : Int) * (x : Int) - (y : Int) * (y : Int) - 1 := by omega
  rw [identity]

/-- Actual frequency count of square residues. -/
def histogram (D t : Nat) : Nat := fiberCount (squareResidue D) D t

/-- Shifted-collision indicator defined independently of the histogram. -/
def collisionIndicator (D x y : Nat) : Nat :=
  if squareResidue D x = (squareResidue D y + 1) % D then 1 else 0

def aggregate (D x : Nat) : Nat := sumRange (collisionIndicator D x) D

/-- Direct count of ordered pairs satisfying the shifted congruence. -/
def collisionCount (D : Nat) : Nat := sumRange (aggregate D) D

theorem aggregate_eq_histogram (D x : Nat) (positive : 0 < D) :
    aggregate D x = histogram D (previousResidue D (squareResidue D x)) := by
  unfold aggregate histogram fiberCount
  apply sumRange_congr
  intro y _
  simp only [collisionIndicator, collision_iff_histogram_index D x y positive, eq_comm]

/-- Universal exact regrouping. Each histogram lookup is a residue below D. -/
theorem collision_count_regroup (D : Nat) (positive : 0 < D) :
    collisionCount D =
      sumRange (fun t => histogram D t * histogram D (previousResidue D t)) D := by
  unfold collisionCount
  calc
    sumRange (aggregate D) D =
        sumRange (fun x => histogram D (previousResidue D (squareResidue D x))) D := by
      apply sumRange_congr
      intro x _
      exact aggregate_eq_histogram D x positive
    _ = _ := weighted_regroup (squareResidue D)
      (fun t => histogram D (previousResidue D t)) D D (by
        intro x _
        exact squareResidue_lt D x positive)

/-- The wrapped natural index is exactly the signed remainder of t-1. -/
theorem previousResidue_as_signed (D t : Nat) (positive : 0 < D) :
    (previousResidue D t : Int) = ((t : Int) - 1) % (D : Int) := by
  unfold previousResidue
  rw [Int.ofNat_emod, Int.natCast_add]
  have cast : ((D - 1 : Nat) : Int) = (D : Int) - 1 := by omega
  rw [cast]
  have identity : (t : Int) + ((D : Int) - 1) = (t : Int) - 1 + (D : Int) := by omega
  rw [identity, Int.add_emod_self]

theorem square_predecessor_as_signed (D x : Nat) (positive : 0 < D) :
    (previousResidue D (squareResidue D x) : Int) =
      ((x : Int) * (x : Int) - 1) % (D : Int) := by
  rw [previousResidue_as_signed D _ positive]
  simp only [squareResidue, Int.ofNat_emod, Int.natCast_mul, Int.emod_sub_emod]

/-- The requested lookup formula, including signed subtraction at x=0. -/
theorem aggregate_eq_histogram_signed (D x : Nat) (positive : 0 < D) :
    aggregate D x = histogram D
      (((x : Int) * (x : Int) - 1) % (D : Int)).toNat := by
  rw [aggregate_eq_histogram D x positive,
    ← square_predecessor_as_signed D x positive, Int.toNat_ofNat]

/-- Insert the first n square residues into a dense D-entry array. The second
component counts source-residue evaluations, not arithmetic bit operations. -/
def buildHistogramPrefix (D : Nat) : Nat → Array Nat × Nat
  | 0 => (Array.replicate D 0, 0)
  | n + 1 =>
      let previous := buildHistogramPrefix D n
      let residue := squareResidue D n
      (previous.1.modify residue (fun count => count + 1), previous.2 + 1)

theorem buildHistogramPrefix_size (D n : Nat) : (buildHistogramPrefix D n).1.size = D := by
  induction n with
  | zero => simp [buildHistogramPrefix]
  | succ n ih => simpa [buildHistogramPrefix] using ih

theorem buildHistogramPrefix_source_evaluations (D n : Nat) :
    (buildHistogramPrefix D n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildHistogramPrefix, ih]

/-- Exact accumulator invariant for every retained bin after n insertions. -/
theorem buildHistogramPrefix_entry (D n t : Nat) (within : t < D) :
    (buildHistogramPrefix D n).1[t]? = some (fiberCount (squareResidue D) n t) := by
  induction n with
  | zero => simp [buildHistogramPrefix, fiberCount, sumRange, within]
  | succ n ih =>
    simp only [buildHistogramPrefix, Prod.fst, Array.getElem?_modify, ih]
    change (if squareResidue D n = t then
        (some (fiberCount (squareResidue D) n t)).map (fun count => count + 1)
      else some (fiberCount (squareResidue D) n t)) =
      some (fiberCount (squareResidue D) n t + (if t = squareResidue D n then 1 else 0))
    by_cases equal : squareResidue D n = t
    · simp [equal]
    · simp [equal, Ne.symm equal]

def buildHistogram (D : Nat) : Array Nat × Nat := buildHistogramPrefix D D

theorem buildHistogram_size (D : Nat) : (buildHistogram D).1.size = D :=
  buildHistogramPrefix_size D D

theorem buildHistogram_source_evaluations (D : Nat) : (buildHistogram D).2 = D :=
  buildHistogramPrefix_source_evaluations D D

theorem buildHistogram_entry (D t : Nat) (within : t < D) :
    (buildHistogram D).1[t]? = some (histogram D t) :=
  buildHistogramPrefix_entry D D t within

def histogramRead (table : Array Nat) (t : Nat) : Nat := table[t]?.getD 0

theorem histogramRead_build (D t : Nat) (within : t < D) :
    histogramRead (buildHistogram D).1 t = histogram D t := by
  unfold histogramRead
  rw [buildHistogram_entry D t within]
  rfl

/-- One complete scan of a supplied table: two reads and one product per bin.
The second component counts the number of product terms scanned. -/
def scanHistogram (D : Nat) (table : Array Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      let previous := scanHistogram D table n
      (previous.1 + histogramRead table n * histogramRead table (previousResidue D n),
        previous.2 + 1)

theorem scanHistogram_value (D : Nat) (table : Array Nat) (n : Nat) :
    (scanHistogram D table n).1 =
      sumRange (fun t => histogramRead table t * histogramRead table (previousResidue D t)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scanHistogram, sumRange, ih]

theorem scanHistogram_product_terms (D : Nat) (table : Array Nat) (n : Nat) :
    (scanHistogram D table n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scanHistogram, ih]

/-- Correctness of the actual shared histogram followed by a D-term scan. -/
theorem built_histogram_scan_correct (D : Nat) (positive : 0 < D) :
    (scanHistogram D (buildHistogram D).1 D).1 = collisionCount D := by
  rw [scanHistogram_value, collision_count_regroup D positive]
  apply sumRange_congr
  intro t within
  rw [histogramRead_build D t within,
    histogramRead_build D (previousResidue D t) (previousResidue_lt D t positive)]

/-- Counts retained entries, source evaluations, and scan terms. This is an
operation-count certificate, not an arithmetic bit-complexity theorem. -/
theorem histogram_operation_certificate (D : Nat) :
    (buildHistogram D).1.size = D ∧ (buildHistogram D).2 = D ∧
      (scanHistogram D (buildHistogram D).1 D).2 = D :=
  ⟨buildHistogram_size D, buildHistogram_source_evaluations D,
    scanHistogram_product_terms D (buildHistogram D).1 D⟩

end CertifiedCollision.SquareHistogram

#print axioms CertifiedCollision.SquareHistogram.sumRange_congr
#print axioms CertifiedCollision.SquareHistogram.sumRange_zero
#print axioms CertifiedCollision.SquareHistogram.sumRange_add
#print axioms CertifiedCollision.SquareHistogram.sumRange_delta
#print axioms CertifiedCollision.SquareHistogram.weighted_regroup
#print axioms CertifiedCollision.SquareHistogram.squareResidue_lt
#print axioms CertifiedCollision.SquareHistogram.previousResidue_lt
#print axioms CertifiedCollision.SquareHistogram.previousResidue_after_successor
#print axioms CertifiedCollision.SquareHistogram.successor_after_previousResidue
#print axioms CertifiedCollision.SquareHistogram.collision_iff_histogram_index
#print axioms CertifiedCollision.SquareHistogram.collision_iff_signed_congruence
#print axioms CertifiedCollision.SquareHistogram.aggregate_eq_histogram
#print axioms CertifiedCollision.SquareHistogram.collision_count_regroup
#print axioms CertifiedCollision.SquareHistogram.previousResidue_as_signed
#print axioms CertifiedCollision.SquareHistogram.square_predecessor_as_signed
#print axioms CertifiedCollision.SquareHistogram.aggregate_eq_histogram_signed
#print axioms CertifiedCollision.SquareHistogram.buildHistogramPrefix_size
#print axioms CertifiedCollision.SquareHistogram.buildHistogramPrefix_source_evaluations
#print axioms CertifiedCollision.SquareHistogram.buildHistogramPrefix_entry
#print axioms CertifiedCollision.SquareHistogram.buildHistogram_size
#print axioms CertifiedCollision.SquareHistogram.buildHistogram_source_evaluations
#print axioms CertifiedCollision.SquareHistogram.buildHistogram_entry
#print axioms CertifiedCollision.SquareHistogram.histogramRead_build
#print axioms CertifiedCollision.SquareHistogram.scanHistogram_value
#print axioms CertifiedCollision.SquareHistogram.scanHistogram_product_terms
#print axioms CertifiedCollision.SquareHistogram.built_histogram_scan_correct
#print axioms CertifiedCollision.SquareHistogram.histogram_operation_certificate
