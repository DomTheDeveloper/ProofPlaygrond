import CollisionProfile

/-!
# Exact binary splits of bounded collision counts

Public byline: Dom the Developer.

The generic weighted sum splits into its even and odd subranges. Rectangle
counts split into four parity rectangles with exact bounds. Zero guards allow
padding to a power-of-two square without changing the direct collision count.
Executable binary and quaternary recursions certify exact values, and the
quaternary routine counts its actual leaf evaluations. Duplicate children
retain their multiplicity. These are semantic results, not a proof of compact
state growth, Python hash-consing refinement, or cryptographic-size recovery.
-/

namespace CertifiedCollision.BinarySplit

open SquareHistogram CollisionProfile

def evenLength (n : Nat) : Nat := (n + 1) / 2
def oddLength (n : Nat) : Nat := n / 2

theorem sumRange_even (f : Nat → Nat) (m : Nat) :
    sumRange f (2 * m) =
      sumRange (fun i => f (2 * i)) m +
      sumRange (fun i => f (2 * i + 1)) m := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    have extent : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [extent, sumRange, sumRange, ih, sumRange, sumRange]
    omega

theorem sumRange_odd (f : Nat → Nat) (m : Nat) :
    sumRange f (2 * m + 1) =
      sumRange (fun i => f (2 * i)) (m + 1) +
      sumRange (fun i => f (2 * i + 1)) m := by
  rw [sumRange, sumRange_even, sumRange]
  omega

theorem sumRange_parity (f : Nat → Nat) (n : Nat) :
    sumRange f n =
      sumRange (fun i => f (2 * i)) (evenLength n) +
      sumRange (fun i => f (2 * i + 1)) (oddLength n) := by
  have remainder : n % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases even : n % 2 = 0
  · have extent : n = 2 * (n / 2) := by omega
    have length : evenLength n = n / 2 := by unfold evenLength; omega
    rw [length]
    change sumRange f n = _
    calc
      sumRange f n = sumRange f (2 * (n / 2)) := congrArg (sumRange f) extent
      _ = _ := sumRange_even f (n / 2)
  · have extent : n = 2 * (n / 2) + 1 := by omega
    have length : evenLength n = n / 2 + 1 := by unfold evenLength; omega
    rw [length]
    calc
      sumRange f n = sumRange f (2 * (n / 2) + 1) := congrArg (sumRange f) extent
      _ = _ := sumRange_odd f (n / 2)

def rectangleSum (f : Nat → Nat → Nat) (m n : Nat) : Nat :=
  sumRange (fun x => sumRange (f x) n) m

theorem rectangleSum_add (f g : Nat → Nat → Nat) (m n : Nat) :
    rectangleSum (fun x y => f x y + g x y) m n =
      rectangleSum f m n + rectangleSum g m n := by
  simp only [rectangleSum, sumRange_add]

theorem rectangleSum_split_first (f : Nat → Nat → Nat) (m n : Nat) :
    rectangleSum f m n =
      rectangleSum (fun x y => f (2 * x) y) (evenLength m) n +
      rectangleSum (fun x y => f (2 * x + 1) y) (oddLength m) n :=
  sumRange_parity (fun x => sumRange (f x) n) m

theorem rectangleSum_split_second (f : Nat → Nat → Nat) (m n : Nat) :
    rectangleSum f m n =
      rectangleSum (fun x y => f x (2 * y)) m (evenLength n) +
      rectangleSum (fun x y => f x (2 * y + 1)) m (oddLength n) := by
  unfold rectangleSum
  calc
    sumRange (fun x => sumRange (f x) n) m =
      sumRange (fun x =>
        sumRange (fun y => f x (2 * y)) (evenLength n) +
        sumRange (fun y => f x (2 * y + 1)) (oddLength n)) m := by
          apply sumRange_congr
          intro x _
          exact sumRange_parity (f x) n
    _ = _ := sumRange_add _ _ _

theorem rectangleSum_four_parities (f : Nat → Nat → Nat) (m n : Nat) :
    rectangleSum f m n =
      rectangleSum (fun x y => f (2 * x) (2 * y)) (evenLength m) (evenLength n) +
      rectangleSum (fun x y => f (2 * x) (2 * y + 1)) (evenLength m) (oddLength n) +
      rectangleSum (fun x y => f (2 * x + 1) (2 * y)) (oddLength m) (evenLength n) +
      rectangleSum (fun x y => f (2 * x + 1) (2 * y + 1)) (oddLength m) (oddLength n) := by
  rw [rectangleSum_split_first,
    rectangleSum_split_second (fun x y => f (2 * x) y) (evenLength m) n,
    rectangleSum_split_second (fun x y => f (2 * x + 1) y) (oddLength m) n]
  omega

theorem evenLength_double (m : Nat) : evenLength (2 * m) = m := by
  unfold evenLength
  omega

theorem oddLength_double (m : Nat) : oddLength (2 * m) = m := by
  unfold oddLength
  omega

theorem rectangleSum_double (f : Nat → Nat → Nat) (m n : Nat) :
    rectangleSum f (2 * m) (2 * n) =
      rectangleSum (fun x y => f (2 * x) (2 * y)) m n +
      rectangleSum (fun x y => f (2 * x) (2 * y + 1)) m n +
      rectangleSum (fun x y => f (2 * x + 1) (2 * y)) m n +
      rectangleSum (fun x y => f (2 * x + 1) (2 * y + 1)) m n := by
  simpa only [evenLength_double, oddLength_double] using
    rectangleSum_four_parities f (2 * m) (2 * n)

theorem sumRange_guard (f : Nat → Nat) (m extent : Nat) (covers : m ≤ extent) :
    sumRange (fun i => if i < m then f i else 0) extent = sumRange f m := by
  induction extent with
  | zero =>
    have zero : m = 0 := by omega
    subst m
    rfl
  | succ extent ih =>
    by_cases same : m = extent + 1
    · subst m
      apply sumRange_congr
      intro i within
      simp only [if_pos within]
    · have smaller : m ≤ extent := by omega
      rw [sumRange, if_neg (by omega : ¬ extent < m), ih smaller, Nat.add_zero]

def rectangleGuard (f : Nat → Nat → Nat) (m n x y : Nat) : Nat :=
  if x < m then if y < n then f x y else 0 else 0

theorem rectangleGuard_inside (f : Nat → Nat → Nat) (m n x y : Nat)
    (hx : x < m) (hy : y < n) : rectangleGuard f m n x y = f x y := by
  simp only [rectangleGuard, if_pos hx, if_pos hy]

theorem rectangleGuard_outside (f : Nat → Nat → Nat) (m n x y : Nat)
    (outside : m ≤ x ∨ n ≤ y) : rectangleGuard f m n x y = 0 := by
  rcases outside with hx | hy
  · simp only [rectangleGuard, if_neg (by omega : ¬ x < m)]
  · unfold rectangleGuard
    split <;> simp only [if_neg (by omega : ¬ y < n)]

theorem rectangleGuard_padding (f : Nat → Nat → Nat) (m n width height : Nat)
    (hx : m ≤ width) (hy : n ≤ height) :
    rectangleSum (rectangleGuard f m n) width height = rectangleSum f m n := by
  unfold rectangleSum
  calc
    sumRange (fun x => sumRange (rectangleGuard f m n x) height) width =
      sumRange (fun x => if x < m then sumRange (f x) n else 0) width := by
        apply sumRange_congr
        intro x _
        change sumRange (fun y => if x < m then if y < n then f x y else 0 else 0) height =
          if x < m then sumRange (f x) n else 0
        by_cases within : x < m
        · simp only [rectangleGuard, if_pos within]
          exact sumRange_guard (f x) n height hy
        · simp only [rectangleGuard, if_neg within, sumRange_zero]
    _ = _ := sumRange_guard (fun x => sumRange (f x) n) m width hx

def guardedCollision (N h : Nat) : Nat → Nat → Nat :=
  rectangleGuard (shiftedIndicator N h) N N

theorem guardedCollision_signed (N h x y : Nat) (hx : x < N) (hy : y < N) :
    guardedCollision N h x y =
      if ((x : Int) * x - (y : Int) * y - (h : Int)) % (N : Int) = 0
      then 1 else 0 := by
  simp only [guardedCollision, rectangleGuard_inside _ _ _ _ _ hx hy,
    shiftedIndicator, shifted_collision_iff_signed]

def paddedCollisionCount (N h extent : Nat) : Nat :=
  rectangleSum (guardedCollision N h) extent extent

theorem paddedCollisionCount_correct (N h extent : Nat) (covers : N ≤ extent) :
    paddedCollisionCount N h extent = shiftedCount N h := by
  unfold paddedCollisionCount guardedCollision
  rw [rectangleGuard_padding _ N N extent extent covers covers]
  rfl

theorem power_two_padding (N h bits : Nat) (covers : N ≤ 2 ^ bits) :
    paddedCollisionCount N h (2 ^ bits) = shiftedCount N h :=
  paddedCollisionCount_correct N h (2 ^ bits) covers

/-- LSB-first binary cofactoring, with no assumed state compression. -/
def binaryCount : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | depth + 1, f =>
      binaryCount depth (fun i => f (2 * i)) +
      binaryCount depth (fun i => f (2 * i + 1))

theorem binaryCount_correct (depth : Nat) (f : Nat → Nat) :
    binaryCount depth f = sumRange f (2 ^ depth) := by
  induction depth generalizing f with
  | zero => simp [binaryCount, sumRange]
  | succ depth ih =>
    rw [binaryCount, ih, ih, Nat.pow_succ,
      Nat.mul_comm (2 ^ depth) 2]
    exact (sumRange_even f (2 ^ depth)).symm

theorem binaryCount_congr (depth : Nat) (f g : Nat → Nat)
    (same : ∀ i, i < 2 ^ depth → f i = g i) :
    binaryCount depth f = binaryCount depth g := by
  rw [binaryCount_correct, binaryCount_correct]
  exact sumRange_congr f g _ same

/-- Merging equal children must retain the two incoming branch choices. -/
theorem binaryCount_duplicate_children (depth : Nat) (f : Nat → Nat)
    (same : ∀ i, i < 2 ^ depth → f (2 * i) = f (2 * i + 1)) :
    binaryCount (depth + 1) f =
      2 * binaryCount depth (fun i => f (2 * i)) := by
  have equalCounts := binaryCount_congr depth
    (fun i => f (2 * i)) (fun i => f (2 * i + 1)) same
  rw [binaryCount, ← equalCounts]
  omega

/-- Simultaneously consume one x bit and one y bit; count actual leaves. -/
def quaternaryCount : Nat → (Nat → Nat → Nat) → Nat × Nat
  | 0, f => (f 0 0, 1)
  | depth + 1, f =>
      let a := quaternaryCount depth (fun x y => f (2 * x) (2 * y))
      let b := quaternaryCount depth (fun x y => f (2 * x) (2 * y + 1))
      let c := quaternaryCount depth (fun x y => f (2 * x + 1) (2 * y))
      let d := quaternaryCount depth (fun x y => f (2 * x + 1) (2 * y + 1))
      (a.1 + b.1 + c.1 + d.1, a.2 + b.2 + c.2 + d.2)

theorem quaternaryCount_value (depth : Nat) (f : Nat → Nat → Nat) :
    (quaternaryCount depth f).1 = rectangleSum f (2 ^ depth) (2 ^ depth) := by
  induction depth generalizing f with
  | zero => simp [quaternaryCount, rectangleSum, sumRange]
  | succ depth ih =>
    simp only [quaternaryCount, ih]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ depth) 2]
    exact (rectangleSum_double f (2 ^ depth) (2 ^ depth)).symm

theorem quaternaryCount_leaf_evaluations (depth : Nat) (f : Nat → Nat → Nat) :
    (quaternaryCount depth f).2 = 4 ^ depth := by
  induction depth generalizing f with
  | zero => rfl
  | succ depth ih =>
    simp only [quaternaryCount, ih, Nat.pow_succ]
    omega

def binaryCollisionCount (N h bits : Nat) : Nat × Nat :=
  quaternaryCount bits (guardedCollision N h)

theorem binaryCollisionCount_correct (N h bits : Nat) (covers : N ≤ 2 ^ bits) :
    (binaryCollisionCount N h bits).1 = shiftedCount N h := by
  rw [binaryCollisionCount, quaternaryCount_value]
  exact power_two_padding N h bits covers

theorem binaryCollisionCount_work (N h bits : Nat) :
    (binaryCollisionCount N h bits).2 = 4 ^ bits :=
  quaternaryCount_leaf_evaluations bits (guardedCollision N h)

end CertifiedCollision.BinarySplit

#print axioms CertifiedCollision.BinarySplit.sumRange_even
#print axioms CertifiedCollision.BinarySplit.sumRange_odd
#print axioms CertifiedCollision.BinarySplit.sumRange_parity
#print axioms CertifiedCollision.BinarySplit.rectangleSum_add
#print axioms CertifiedCollision.BinarySplit.rectangleSum_split_first
#print axioms CertifiedCollision.BinarySplit.rectangleSum_split_second
#print axioms CertifiedCollision.BinarySplit.rectangleSum_four_parities
#print axioms CertifiedCollision.BinarySplit.evenLength_double
#print axioms CertifiedCollision.BinarySplit.oddLength_double
#print axioms CertifiedCollision.BinarySplit.rectangleSum_double
#print axioms CertifiedCollision.BinarySplit.sumRange_guard
#print axioms CertifiedCollision.BinarySplit.rectangleGuard_inside
#print axioms CertifiedCollision.BinarySplit.rectangleGuard_outside
#print axioms CertifiedCollision.BinarySplit.rectangleGuard_padding
#print axioms CertifiedCollision.BinarySplit.guardedCollision_signed
#print axioms CertifiedCollision.BinarySplit.paddedCollisionCount_correct
#print axioms CertifiedCollision.BinarySplit.power_two_padding
#print axioms CertifiedCollision.BinarySplit.binaryCount_correct
#print axioms CertifiedCollision.BinarySplit.binaryCount_congr
#print axioms CertifiedCollision.BinarySplit.binaryCount_duplicate_children
#print axioms CertifiedCollision.BinarySplit.quaternaryCount_value
#print axioms CertifiedCollision.BinarySplit.quaternaryCount_leaf_evaluations
#print axioms CertifiedCollision.BinarySplit.binaryCollisionCount_correct
#print axioms CertifiedCollision.BinarySplit.binaryCollisionCount_work
