import Std

/-!
# Exact residue-rectangle counts as differences of floor sums

Author: Dom the Developer

These results identify the mathematical count exactly. They do not assert
that the list-sum specification is an efficient evaluator; the separate
Euclidean floor-sum program has its own verification and cost analysis.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReverseRoutes.CompressedCount

/-- Shifting a dividend by the positive modulus shifts its quotient by one. -/
theorem div_add_modulus (x M : Int) (hM : 0 < M) :
    (x+M)/M = x/M+1 := by
  have h := Int.add_mul_ediv_left x 1 (Int.ne_of_gt hM)
  simpa using h

/-- The threshold is allowed to be either endpoint of [0,M]. -/
theorem shifted_floor (x M t : Int) (hM : 0 < M)
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    (x+M-t)/M = x/M + (if t ≤ x%M then 1 else 0) := by
  have hn := Int.emod_nonneg x (Int.ne_of_gt hM)
  have hb := Int.emod_lt_of_pos x hM
  have hd := Int.emod_add_mul_ediv x M
  have he : x+M-t = (x%M+M-t) + M*(x/M) := by omega
  rw [he, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hM)]
  by_cases h : t ≤ x%M
  · have hz : (x%M-t)/M = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have hr : x%M+M-t = (x%M-t)+M*1 := by omega
    rw [hr, Int.add_mul_ediv_left _ _ (Int.ne_of_gt hM), hz]
    simp [h]
    omega
  · have hz : (x%M+M-t)/M = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hz]
    simp [h]

/-- A residue-threshold indicator is an exact difference of two floors. -/
theorem below_indicator (x M t : Int) (hM : 0 < M)
    (ht0 : 0 ≤ t) (htM : t ≤ M) :
    (if x%M < t then (1:Int) else 0) = (x+M)/M-(x+M-t)/M := by
  rw [div_add_modulus x M hM, shifted_floor x M t hM ht0 htM]
  by_cases h : t ≤ x%M
  · have hn : ¬ x%M < t := by omega
    simp [h, hn]
  · have hy : x%M < t := by omega
    simp [h, hy]
    omega

/-- The half-open residue interval has the expected difference-of-floors indicator. -/
theorem interval_indicator (x M s t : Int) (hM : 0 < M)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    (if s ≤ x%M ∧ x%M < t then (1:Int) else 0) =
      (x+M-s)/M-(x+M-t)/M := by
  have hs := below_indicator x M s hM hs0 (by omega)
  have ht := below_indicator x M t hM (by omega) htM
  by_cases hxs : x%M < s
  · have hxt : x%M < t := by omega
    have hn : ¬ s ≤ x%M := by omega
    simp [hxs, hxt, hn] at hs ht ⊢
    omega
  · have hxs' : s ≤ x%M := by omega
    by_cases hxt : x%M < t
    · simp [hxs, hxs', hxt] at hs ht ⊢
      omega
    · simp [hxs, hxs', hxt] at hs ht ⊢
      omega

/-- Number of list entries whose evaluated residue lies in [s,t). -/
def intervalCount {α : Type} (xs : List α) (f : α → Int) (M s t : Int) : Nat :=
  (xs.filter (fun u => decide (s ≤ f u % M ∧ f u % M < t))).length

/-- Exact list cardinality, not merely a sum declared to be a count. -/
theorem intervalCount_eq_floor_sums {α : Type} (xs : List α) (f : α → Int)
    (M s t : Int) (hM : 0 < M) (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    (intervalCount xs f M s t : Int) =
      (xs.map (fun u => (f u+M-s)/M)).sum -
      (xs.map (fun u => (f u+M-t)/M)).sum := by
  induction xs with
  | nil => simp [intervalCount]
  | cons u xs ih =>
    have hi := interval_indicator (f u) M s t hM hs0 hst htM
    by_cases h : s ≤ f u % M ∧ f u % M < t
    · simp [intervalCount, h] at ih ⊢
      simp [h] at hi
      omega
    · simp [intervalCount, h] at ih ⊢
      simp [h] at hi
      omega

/-- Mathematical floor-sum specification with an arbitrary signed slope and offset. -/
def floorSum (n : Nat) (M a b : Int) : Int :=
  ((List.range n).map (fun (i : Nat) => (a*(i:Int)+b)/M)).sum

/-- Count u=l,...,l+n-1 with s≤(A+B*u) mod M<t. -/
def rectangleCount (n : Nat) (M A B l s t : Int) : Nat :=
  intervalCount (List.range n) (fun i => A+B*(l+(i:Int))) M s t

/-- All endpoints are half-open; signed slopes and starting coordinates are permitted. -/
theorem rectangleCount_eq_floor_sums (n : Nat) (M A B l s t : Int)
    (hM : 0 < M) (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    (rectangleCount n M A B l s t : Int) =
      floorSum n M B (A+B*l+M-s)-floorSum n M B (A+B*l+M-t) := by
  rw [rectangleCount, intervalCount_eq_floor_sums _ _ M s t hM hs0 hst htM]
  have hs : ∀ i : Nat, A+B*(l+(i:Int))+M-s = B*(i:Int)+(A+B*l+M-s) := by
    intro i
    grind
  have ht : ∀ i : Nat, A+B*(l+(i:Int))+M-t = B*(i:Int)+(A+B*l+M-t) := by
    intro i
    grind
  simp only [hs, ht, floorSum]

/-- A positive mathematical count is equivalent to an actual compatible entry. -/
theorem intervalCount_pos_iff {α : Type} (xs : List α) (f : α → Int)
    (M s t : Int) :
    0 < intervalCount xs f M s t ↔
      ∃ u ∈ xs, s ≤ f u % M ∧ f u % M < t := by
  simp [intervalCount, List.length_pos_iff_exists_mem]

/-- Splitting a list preserves every counted occurrence exactly. -/
theorem intervalCount_append {α : Type} (xs ys : List α) (f : α → Int)
    (M s t : Int) :
    intervalCount (xs++ys) f M s t =
      intervalCount xs f M s t + intervalCount ys f M s t := by
  simp [intervalCount]

/-- The rectangle count is at most its number of first-coordinate candidates. -/
theorem rectangleCount_le (n : Nat) (M A B l s t : Int) :
    rectangleCount n M A B l s t ≤ n := by
  have h := List.length_filter_le
    (fun i : Nat => decide (s ≤ (A+B*(l+(i:Int)))%M ∧
      (A+B*(l+(i:Int)))%M < t)) (List.range n)
  simpa [rectangleCount, intervalCount] using h

/-- The positive-count predicate is an exact range-existence oracle. -/
theorem rectangleCount_pos_iff (n : Nat) (M A B l s t : Int) :
    0 < rectangleCount n M A B l s t ↔
      ∃ i : Nat, i < n ∧
        s ≤ (A+B*(l+(i:Int)))%M ∧ (A+B*(l+(i:Int)))%M < t := by
  simp [rectangleCount, intervalCount_pos_iff, List.mem_range]

/-- A zero count certifies that every first coordinate in the range is excluded. -/
theorem rectangleCount_zero_iff (n : Nat) (M A B l s t : Int) :
    rectangleCount n M A B l s t = 0 ↔
      ∀ i : Nat, i < n →
        ¬ (s ≤ (A+B*(l+(i:Int)))%M ∧ (A+B*(l+(i:Int)))%M < t) := by
  constructor
  · intro hz i hi hx
    have hp := (rectangleCount_pos_iff n M A B l s t).mpr ⟨i,hi,hx⟩
    omega
  · intro hall
    by_cases hz : rectangleCount n M A B l s t = 0
    · exact hz
    exfalso
    have hp : 0 < rectangleCount n M A B l s t := by omega
    obtain ⟨i,hi,hx⟩ := (rectangleCount_pos_iff n M A B l s t).mp hp
    exact hall i hi hx

/-- The exact splitting identity used by prefix-count witness navigation. -/
theorem rectangleCount_split (n k : Nat) (M A B l s t : Int) :
    rectangleCount (n+k) M A B l s t =
      rectangleCount n M A B l s t +
      rectangleCount k M A B (l+(n:Int)) s t := by
  simp [rectangleCount, intervalCount, List.range_add, List.filter_map,
    Function.comp_def, Int.natCast_add, Int.add_assoc]

end ReverseRoutes.CompressedCount
