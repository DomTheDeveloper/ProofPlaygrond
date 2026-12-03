import SquareHistogram

/-!
# Exact square-difference profiles at every cyclic shift

Public byline: Dom the Developer.

For every positive modulus D and every natural shift h, the independently
specified count of x²-y²=h is the cyclic correlation of the actual constructed
square histogram. The wrapped index is certified to equal signed Euclidean
remainder. Natural shifts represent every residue class; periodicity is proved.
The code counts D source contributions, D retained entries and D scan products.
These are arithmetic-operation counters, not a total bit-cost or allocation
model. No primality, squarefreeness, supplied factorization, or oddness is needed.
-/

namespace CertifiedCollision.CollisionProfile

open SquareHistogram

/-- The canonical residue of t-h, with no truncated signed difference. -/
def shiftedResidue (D h t : Nat) : Nat := (t + (D - h % D)) % D

theorem shiftedResidue_lt (D h t : Nat) (positive : 0 < D) :
    shiftedResidue D h t < D := Nat.mod_lt _ positive

theorem shiftedResidue_after_add (D h t : Nat) (positive : 0 < D) :
    shiftedResidue D h ((t + h % D) % D) = t % D := by
  unfold shiftedResidue
  rw [Nat.mod_add_mod]
  have within : h % D < D := Nat.mod_lt _ positive
  have identity : t + h % D + (D - h % D) = t + D := by omega
  rw [identity, Nat.add_mod_right]

theorem add_after_shiftedResidue (D h t : Nat) (positive : 0 < D) :
    (shiftedResidue D h t + h % D) % D = t % D := by
  unfold shiftedResidue
  rw [Nat.mod_add_mod]
  have within : h % D < D := Nat.mod_lt _ positive
  have identity : t + (D - h % D) + h % D = t + D := by omega
  rw [identity, Nat.add_mod_right]

/-- Classification by the exact shifted histogram bin. -/
theorem shifted_collision_iff_index (D h x y : Nat) (positive : 0 < D) :
    squareResidue D x = (squareResidue D y + h % D) % D ↔
      squareResidue D y = shiftedResidue D h (squareResidue D x) := by
  constructor
  · intro collision
    rw [collision, shiftedResidue_after_add D h _ positive]
    exact (Nat.mod_eq_of_lt (squareResidue_lt D y positive)).symm
  · intro fiber
    rw [fiber, add_after_shiftedResidue D h _ positive]
    exact (Nat.mod_eq_of_lt (squareResidue_lt D x positive)).symm

/-- The executable test is precisely the signed integer congruence. -/
theorem shifted_collision_iff_signed (D h x y : Nat) :
    squareResidue D x = (squareResidue D y + h % D) % D ↔
      ((x : Int) * (x : Int) - (y : Int) * (y : Int) - (h : Int)) % (D : Int) = 0 := by
  unfold squareResidue
  rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Int.ofNat_inj]
  simp only [Int.ofNat_emod, Int.natCast_mul, Int.natCast_add]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have identity : (x : Int) * (x : Int) - ((y : Int) * (y : Int) + (h : Int)) =
      (x : Int) * (x : Int) - (y : Int) * (y : Int) - (h : Int) := by omega
  rw [identity]

theorem shiftedResidue_as_signed (D h t : Nat) (positive : 0 < D) :
    (shiftedResidue D h t : Int) = ((t : Int) - (h : Int)) % (D : Int) := by
  unfold shiftedResidue
  rw [Int.ofNat_emod, Int.natCast_add]
  have within : h % D < D := Nat.mod_lt _ positive
  have cast : ((D - h % D : Nat) : Int) = (D : Int) - ((h % D : Nat) : Int) := by omega
  rw [cast]
  have identity : (t : Int) + ((D : Int) - ((h % D : Nat) : Int)) =
      (t : Int) - ((h % D : Nat) : Int) + (D : Int) := by omega
  rw [identity, Int.add_emod_self]
  simp only [Int.ofNat_emod, Int.sub_emod_emod]

theorem shifted_square_as_signed (D h x : Nat) (positive : 0 < D) :
    (shiftedResidue D h (squareResidue D x) : Int) =
      ((x : Int) * (x : Int) - (h : Int)) % (D : Int) := by
  rw [shiftedResidue_as_signed D h _ positive]
  simp only [squareResidue, Int.ofNat_emod, Int.natCast_mul, Int.emod_sub_emod]

/-- Defined directly from the congruence, independently of the histogram. -/
def shiftedIndicator (D h x y : Nat) : Nat :=
  if squareResidue D x = (squareResidue D y + h % D) % D then 1 else 0

def shiftedRow (D h x : Nat) : Nat := sumRange (shiftedIndicator D h x) D

def shiftedCount (D h : Nat) : Nat := sumRange (shiftedRow D h) D

theorem shiftedRow_eq_histogram (D h x : Nat) (positive : 0 < D) :
    shiftedRow D h x = histogram D (shiftedResidue D h (squareResidue D x)) := by
  unfold shiftedRow histogram fiberCount
  apply sumRange_congr
  intro y _
  simp only [shiftedIndicator, shifted_collision_iff_index D h x y positive, eq_comm]

theorem shiftedRow_eq_histogram_signed (D h x : Nat) (positive : 0 < D) :
    shiftedRow D h x = histogram D
      (((x : Int) * (x : Int) - (h : Int)) % (D : Int)).toNat := by
  rw [shiftedRow_eq_histogram D h x positive,
    ← shifted_square_as_signed D h x positive, Int.toNat_ofNat]

/-- One exact correlation identity for every cyclic shift, including h=0. -/
theorem shifted_count_regroup (D h : Nat) (positive : 0 < D) :
    shiftedCount D h =
      sumRange (fun t => histogram D t * histogram D (shiftedResidue D h t)) D := by
  unfold shiftedCount
  calc
    sumRange (shiftedRow D h) D =
        sumRange (fun x => histogram D (shiftedResidue D h (squareResidue D x))) D := by
      apply sumRange_congr
      intro x _
      exact shiftedRow_eq_histogram D h x positive
    _ = _ := weighted_regroup (squareResidue D)
      (fun t => histogram D (shiftedResidue D h t)) D D (by
        intro x _
        exact squareResidue_lt D x positive)

/-- Generalized actual-array scan, with one product counter per visited bin. -/
def scanShifted (D h : Nat) (table : Array Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      let previous := scanShifted D h table n
      (previous.1 + histogramRead table n * histogramRead table (shiftedResidue D h n),
        previous.2 + 1)

theorem scanShifted_value (D h : Nat) (table : Array Nat) (n : Nat) :
    (scanShifted D h table n).1 =
      sumRange (fun t => histogramRead table t * histogramRead table (shiftedResidue D h t)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scanShifted, sumRange, ih]

theorem scanShifted_product_terms (D h : Nat) (table : Array Nat) (n : Nat) :
    (scanShifted D h table n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scanShifted, ih]

/-- The actual built histogram and scan return the direct pair count. -/
theorem built_shifted_scan_correct (D h : Nat) (positive : 0 < D) :
    (scanShifted D h (buildHistogram D).1 D).1 = shiftedCount D h := by
  rw [scanShifted_value, shifted_count_regroup D h positive]
  apply sumRange_congr
  intro t within
  rw [histogramRead_build D t within,
    histogramRead_build D (shiftedResidue D h t) (shiftedResidue_lt D h t positive)]

/-- Retained entries, source evaluations and products for a single shift. -/
theorem shifted_operation_certificate (D h : Nat) :
    (buildHistogram D).1.size = D ∧ (buildHistogram D).2 = D ∧
      (scanShifted D h (buildHistogram D).1 D).2 = D :=
  ⟨buildHistogram_size D, buildHistogram_source_evaluations D,
    scanShifted_product_terms D h (buildHistogram D).1 D⟩

theorem shiftedResidue_periodic (D h t : Nat) :
    shiftedResidue D (h + D) t = shiftedResidue D h t := by
  simp only [shiftedResidue, Nat.add_mod_right]

theorem shiftedCount_periodic (D h : Nat) :
    shiftedCount D (h + D) = shiftedCount D h := by
  unfold shiftedCount
  apply sumRange_congr
  intro x _
  unfold shiftedRow
  apply sumRange_congr
  intro y _
  simp only [shiftedIndicator, Nat.add_mod_right]

theorem shiftedCount_mod (D h : Nat) :
    shiftedCount D (h % D) = shiftedCount D h := by
  unfold shiftedCount
  apply sumRange_congr
  intro x _
  unfold shiftedRow
  apply sumRange_congr
  intro y _
  simp only [shiftedIndicator, Nat.mod_mod]

/-- The prior h=1 development is recovered exactly. -/
theorem shiftedCount_one (D : Nat) : shiftedCount D 1 = collisionCount D := by
  unfold shiftedCount collisionCount
  apply sumRange_congr
  intro x _
  unfold shiftedRow aggregate
  apply sumRange_congr
  intro y _
  simp only [shiftedIndicator, collisionIndicator, Nat.add_mod_mod]

/-- Interchange two explicitly finite natural sums. -/
theorem sumRange_comm (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (f i) n) m =
      sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [sumRange, sumRange_zero]
  | succ m ih =>
    calc
      sumRange (fun i => sumRange (f i) n) (m + 1) =
          sumRange (fun i => sumRange (f i) n) m + sumRange (f m) n := rfl
      _ = sumRange (fun j => sumRange (fun i => f i j) m) n + sumRange (f m) n := by rw [ih]
      _ = sumRange (fun j => sumRange (fun i => f i j) m + f m j) n :=
        (sumRange_add _ _ _).symm
      _ = sumRange (fun j => sumRange (fun i => f i j) (m + 1)) n := rfl

/-- Reversing an ordered pair negates the cyclic shift. -/
theorem shiftedIndicator_reverse (D h x y : Nat) (positive : 0 < D) :
    shiftedIndicator D h x y = shiftedIndicator D (D - h % D) y x := by
  have equivalence :
      (squareResidue D x = (squareResidue D y + h % D) % D) ↔
      (squareResidue D y = (squareResidue D x + (D - h % D) % D) % D) := by
    rw [shifted_collision_iff_index D h x y positive]
    simp only [shiftedResidue, Nat.add_mod_mod]
  simp only [shiftedIndicator, equivalence]

/-- The full profile is symmetric under h -> -h modulo D. -/
theorem shiftedCount_reverse (D h : Nat) (positive : 0 < D) :
    shiftedCount D h = shiftedCount D (D - h % D) := by
  unfold shiftedCount shiftedRow
  calc
    sumRange (fun x => sumRange (shiftedIndicator D h x) D) D =
        sumRange (fun x => sumRange (fun y => shiftedIndicator D (D - h % D) y x) D) D := by
      apply sumRange_congr
      intro x _
      apply sumRange_congr
      intro y _
      exact shiftedIndicator_reverse D h x y positive
    _ = _ := sumRange_comm (fun x y => shiftedIndicator D (D - h % D) y x) D D

/-- The modular addition/subtraction inverse for arbitrary bounded residues. -/
theorem bounded_eq_add_iff_shift (D h a b : Nat) (positive : 0 < D)
    (aWithin : a < D) (bWithin : b < D) :
    a = (b + h % D) % D ↔ b = shiftedResidue D h a := by
  constructor
  · intro equality
    rw [equality, shiftedResidue_after_add D h b positive]
    exact (Nat.mod_eq_of_lt bWithin).symm
  · intro equality
    rw [equality, add_after_shiftedResidue D h a positive]
    exact (Nat.mod_eq_of_lt aWithin).symm

/-- Every ordered pair contributes to exactly one canonical shift. -/
theorem shiftedIndicator_partition (D x y : Nat) (positive : 0 < D) :
    sumRange (fun h => shiftedIndicator D h x y) D = 1 := by
  let target := shiftedResidue D (squareResidue D y) (squareResidue D x)
  calc
    sumRange (fun h => shiftedIndicator D h x y) D =
        sumRange (fun h => if h = target then 1 else 0) D := by
      apply sumRange_congr
      intro h within
      have equivalence :
          (squareResidue D x = (squareResidue D y + h % D) % D) ↔ h = target := by
        simpa only [target, Nat.mod_eq_of_lt within,
          Nat.mod_eq_of_lt (squareResidue_lt D y positive), Nat.add_comm] using
          bounded_eq_add_iff_shift D (squareResidue D y) (squareResidue D x) h
            positive (squareResidue_lt D x positive) within
      simp only [shiftedIndicator, equivalence]
    _ = 1 := by
      rw [sumRange_delta]
      exact if_pos (shiftedResidue_lt D (squareResidue D y) (squareResidue D x) positive)

theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul]
  | succ n ih => simp only [sumRange, ih, Nat.succ_mul]

/-- All D shift counts together partition all D² ordered pairs. -/
theorem shifted_profile_total_mass (D : Nat) (positive : 0 < D) :
    sumRange (shiftedCount D) D = D * D := by
  change sumRange (fun h => sumRange (fun x => sumRange (shiftedIndicator D h x) D) D) D = D * D
  calc
    sumRange (fun h => sumRange (fun x => sumRange (shiftedIndicator D h x) D) D) D =
        sumRange (fun x => sumRange (fun h => sumRange (shiftedIndicator D h x) D) D) D :=
      sumRange_comm (fun h x => sumRange (shiftedIndicator D h x) D) D D
    _ = sumRange (fun x => sumRange (fun y =>
        sumRange (fun h => shiftedIndicator D h x y) D) D) D := by
      apply sumRange_congr
      intro x _
      exact sumRange_comm (fun h y => shiftedIndicator D h x y) D D
    _ = sumRange (fun _ => sumRange (fun _ => 1) D) D := by
      apply sumRange_congr
      intro x _
      apply sumRange_congr
      intro y _
      exact shiftedIndicator_partition D x y positive
    _ = D * D := by simp only [sumRange_const, Nat.mul_one]

end CertifiedCollision.CollisionProfile

#print axioms CertifiedCollision.CollisionProfile.shiftedResidue_lt
#print axioms CertifiedCollision.CollisionProfile.shiftedResidue_after_add
#print axioms CertifiedCollision.CollisionProfile.add_after_shiftedResidue
#print axioms CertifiedCollision.CollisionProfile.shifted_collision_iff_index
#print axioms CertifiedCollision.CollisionProfile.shifted_collision_iff_signed
#print axioms CertifiedCollision.CollisionProfile.shiftedResidue_as_signed
#print axioms CertifiedCollision.CollisionProfile.shifted_square_as_signed
#print axioms CertifiedCollision.CollisionProfile.shiftedRow_eq_histogram
#print axioms CertifiedCollision.CollisionProfile.shiftedRow_eq_histogram_signed
#print axioms CertifiedCollision.CollisionProfile.shifted_count_regroup
#print axioms CertifiedCollision.CollisionProfile.scanShifted_value
#print axioms CertifiedCollision.CollisionProfile.scanShifted_product_terms
#print axioms CertifiedCollision.CollisionProfile.built_shifted_scan_correct
#print axioms CertifiedCollision.CollisionProfile.shifted_operation_certificate
#print axioms CertifiedCollision.CollisionProfile.shiftedResidue_periodic
#print axioms CertifiedCollision.CollisionProfile.shiftedCount_periodic
#print axioms CertifiedCollision.CollisionProfile.shiftedCount_mod
#print axioms CertifiedCollision.CollisionProfile.shiftedCount_one
#print axioms CertifiedCollision.CollisionProfile.sumRange_comm
#print axioms CertifiedCollision.CollisionProfile.shiftedIndicator_reverse
#print axioms CertifiedCollision.CollisionProfile.shiftedCount_reverse

#print axioms CertifiedCollision.CollisionProfile.bounded_eq_add_iff_shift
#print axioms CertifiedCollision.CollisionProfile.shiftedIndicator_partition
#print axioms CertifiedCollision.CollisionProfile.sumRange_const
#print axioms CertifiedCollision.CollisionProfile.shifted_profile_total_mass
