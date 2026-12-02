import RSA.EquationFamilies

/-!
# Bounded support of exact discriminant squareness

For a fixed positive integer `K`, the predicate that `s^2 - 4*K` is an integer
square has bounded support. The coordinate `K + 1` is always accepted, but no
positive translation preserves acceptance on every nonnegative coordinate.
Consequently a Boolean test exactly representing this predicate cannot satisfy
a positive global period on the natural-number input range.

The first bound follows by placing the discriminant strictly between consecutive
squares when `s > 2*K`. A stronger argument gives the sharp upper endpoint
`K + 1`, using the difference-of-squares identity and the impossibility of an
odd difference of consecutive squares equalling `4*K`.

This is an obstruction to an assumed global period, not a factoring procedure
or a computational lower bound. Residue tests, restrictions to finite windows,
and periodic behavior on a tail are different claims. Indeed, the tail beyond
the support is constantly false. At `K = 0`, every coordinate is accepted.
-/

namespace RSA.DiscriminantSupport

open RSA.EquationFamilies

def Accepted (K s : Int) : Prop := IsSquare (s ^ 2 - 4 * K)

theorem accepted_endpoint (K : Int) : Accepted K (K + 1) := by
  refine ⟨K - 1, ?_⟩
  grind

theorem accepted_zero (s : Int) : Accepted 0 s := by
  exact ⟨s, by simp⟩

theorem accepted_neg_iff (K s : Int) : Accepted K (-s) ↔ Accepted K s := by
  have same : (-s) ^ 2 - 4 * K = s ^ 2 - 4 * K := by grind
  unfold Accepted
  rw [same]

private theorem square_mono (a b : Int) (nonnegative : 0 ≤ a) (ordered : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  simpa [Int.pow_succ] using Int.mul_self_le_mul_self nonnegative ordered

/-- There is no integer square strictly between consecutive nonnegative squares. -/
theorem no_square_between_consecutive (n value : Int) (nonnegative : 0 ≤ n)
    (lower : n ^ 2 < value) (upper : value < (n + 1) ^ 2) : ¬ IsSquare value := by
  rintro ⟨root, square⟩
  have rootNonnegative := Int.natCast_nonneg root.natAbs
  have rootSquare := Int.natAbs_pow_two root
  by_cases small : (root.natAbs : Int) ≤ n
  · have bound := square_mono (root.natAbs : Int) n rootNonnegative small
    omega
  · have large : n + 1 ≤ (root.natAbs : Int) := by omega
    have bound := square_mono (n + 1) (root.natAbs : Int) (by omega) large
    omega

theorem discriminant_between_consecutive (K s : Int) (positive : 0 < K)
    (beyond : 2 * K < s) :
    (s - 1) ^ 2 < s ^ 2 - 4 * K ∧ s ^ 2 - 4 * K < s ^ 2 := by
  have expanded : (s - 1) ^ 2 = s ^ 2 - 2 * s + 1 := by grind
  constructor <;> omega

theorem not_accepted_above_twice (K s : Int) (positive : 0 < K)
    (beyond : 2 * K < s) : ¬ Accepted K s := by
  have bounds := discriminant_between_consecutive K s positive beyond
  apply no_square_between_consecutive (s - 1) (s ^ 2 - 4 * K) (by omega) bounds.1
  simpa using bounds.2

/-- The exact maximum accepted nonnegative coordinate is `K + 1`.
This inequality does not assert that every smaller coordinate is accepted. -/
theorem accepted_nonnegative_le (K s : Int) (positive : 0 < K)
    (nonnegative : 0 ≤ s) (accepted : Accepted K s) : s ≤ K + 1 := by
  rcases accepted with ⟨root, rootEquation⟩
  let a : Int := root.natAbs
  have aNonnegative : 0 ≤ a := Int.natCast_nonneg root.natAbs
  have equation : s ^ 2 - 4 * K = a ^ 2 :=
    rootEquation.trans (Int.natAbs_pow_two root).symm
  have smaller : a < s := by
    by_cases h : a < s
    · exact h
    · have bound := square_mono s a nonnegative (by omega)
      omega
  have gap : 2 ≤ s - a := by
    by_cases h : 2 ≤ s - a
    · exact h
    · have consecutive : s = a + 1 := by omega
      have expanded : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by grind
      rw [consecutive, expanded] at equation
      omega
  have productNonnegative : 0 ≤ (s - a - 2) * (s + a - 2) :=
    Int.mul_nonneg (by omega) (by omega)
  have expanded : (s - a - 2) * (s + a - 2) =
      s ^ 2 - a ^ 2 - 4 * s + 4 := by grind
  rw [expanded] at productNonnegative
  omega

/-- The full integer support lies in the symmetric closed interval shown. -/
theorem accepted_bounded (K s : Int) (positive : 0 < K) (accepted : Accepted K s) :
    -(K + 1) ≤ s ∧ s ≤ K + 1 := by
  have bound (t : Int) (ht : Accepted K t) : t ≤ K + 1 := by
    by_cases nonnegative : 0 ≤ t
    · exact accepted_nonnegative_le K t positive nonnegative ht
    · omega
  have upper := bound s accepted
  have lower := bound (-s) ((accepted_neg_iff K s).mpr accepted)
  omega

theorem not_accepted_above_endpoint (K s : Int) (positive : 0 < K)
    (beyond : K + 1 < s) : ¬ Accepted K s := by
  intro accepted
  have bound := (accepted_bounded K s positive accepted).2
  omega

/-- Every positive shift already fails at the known largest accepted coordinate. -/
theorem endpoint_shift_rejected (K h : Int) (positive : 0 < K) (shiftPositive : 0 < h) :
    ¬ Accepted K (K + 1 + h) :=
  not_accepted_above_endpoint K (K + 1 + h) positive (by omega)

private theorem forward_iterates (K h : Int) (nonnegativeShift : 0 ≤ h)
    (forward : ∀ s : Int, 0 ≤ s → Accepted K s → Accepted K (s + h))
    (s : Int) (nonnegative : 0 ≤ s) (accepted : Accepted K s) (n : Nat) :
    Accepted K (s + (n : Int) * h) := by
  induction n with
  | zero => simpa using accepted
  | succ n ih =>
    have productNonnegative := Int.mul_nonneg (Int.natCast_nonneg n) nonnegativeShift
    have next := forward (s + (n : Int) * h) (by omega) ih
    have coordinate : s + ((n + 1 : Nat) : Int) * h = (s + (n : Int) * h) + h := by
      simp only [Int.natCast_add, Int.natCast_one]
      grind
    rw [coordinate]
    exact next

/-- Even one-sided forward invariance is impossible. Iteration carries the known
witness beyond the elementary `2*K` bound. -/
theorem no_positive_forward_shift (K h : Int) (positive : 0 < K)
    (shiftPositive : 0 < h) :
    ¬ (∀ s : Int, 0 ≤ s → Accepted K s → Accepted K (s + h)) := by
  intro forward
  have carried := forward_iterates K h (by omega) forward (K + 1)
    (by omega) (accepted_endpoint K) (K.toNat + 1)
  have cast : ((K.toNat + 1 : Nat) : Int) = K + 1 := by
    simp [Int.toNat_of_nonneg (show 0 ≤ K by omega)]
  rw [cast] at carried
  have growth : K + 1 ≤ (K + 1) * h := by
    simpa using Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ h by omega) (show 0 ≤ K + 1 by omega)
  exact not_accepted_above_twice K (K + 1 + (K + 1) * h) positive (by omega) carried

/-- No positive translation preserves exact acceptance on all nonnegative integers. -/
theorem no_positive_translation_period (K h : Int) (positive : 0 < K)
    (shiftPositive : 0 < h) :
    ¬ (∀ s : Int, 0 ≤ s → (Accepted K (s + h) ↔ Accepted K s)) := by
  intro periodic
  exact no_positive_forward_shift K h positive shiftPositive
    (fun s hs accepted => (periodic s hs).mpr accepted)

/-- Natural-index formulation matching a global finite-aggregation period premise. -/
theorem no_positive_nat_period (K : Int) (h : Nat) (positive : 0 < K)
    (shiftPositive : 0 < h) :
    ¬ (∀ s : Nat, Accepted K ((s + h : Nat) : Int) ↔ Accepted K (s : Int)) := by
  intro periodic
  apply no_positive_translation_period K (h : Int) positive (by omega)
  intro s hs
  have shifted := periodic s.toNat
  simpa [Int.natCast_add, Int.toNat_of_nonneg hs] using shifted

/-- Any supplied Boolean test representing exact acceptance fails every positive
global period. No Boolean decision procedure is constructed by this statement. -/
theorem no_exact_boolean_period (K : Int) (h : Nat) (positive : 0 < K)
    (shiftPositive : 0 < h) (test : Nat → Bool)
    (correct : ∀ s : Nat, test s = true ↔ Accepted K (s : Int)) :
    ¬ (∀ s : Nat, test (s + h) = test s) := by
  intro periodic
  apply no_positive_nat_period K h positive shiftPositive
  intro s
  rw [← correct (s + h), ← correct s, periodic s]

/-- Beyond the support, the constantly false tail does satisfy translation identities. -/
theorem tail_translation_iff (K h s : Int) (positive : 0 < K)
    (nonnegativeShift : 0 ≤ h) (beyond : K + 1 < s) :
    Accepted K (s + h) ↔ Accepted K s := by
  have oldFalse := not_accepted_above_endpoint K s positive beyond
  have newFalse := not_accepted_above_endpoint K (s + h) positive (by omega)
  exact ⟨fun h => False.elim (newFalse h), fun h => False.elim (oldFalse h)⟩

theorem zero_translation_period (h s : Int) : Accepted 0 (s + h) ↔ Accepted 0 s :=
  ⟨fun _ => accepted_zero s, fun _ => accepted_zero (s + h)⟩

/-- Relate the single product parameter to the existing discriminant family. -/
theorem discriminant_acceptance_iff (N multiplier s : Int) :
    IsSquare (discriminant N multiplier s) ↔ Accepted (multiplier * N) s := by
  simp only [discriminant, Accepted, Int.mul_assoc]

end RSA.DiscriminantSupport
