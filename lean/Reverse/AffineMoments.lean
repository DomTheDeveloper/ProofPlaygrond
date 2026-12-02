import Reverse.AffineCount
/-!
# Exact first moments of affine residue rectangles
Author: Dom the Developer
The moment identity is a mathematical finite-sum theorem. The Euclidean
implementation of floor moments is verified separately. A singleton count
allows extraction of its first coordinate directly from the first moment.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReverseRoutes.CompressedCount

/-- Sum of supplied integer weights over exactly the compatible entries. -/
def intervalWeight {α : Type} (xs : List α) (f w : α → Int) (M s t : Int) : Int :=
  ((xs.filter (fun u => decide (s ≤ f u % M ∧ f u % M < t))).map w).sum

/-- Multiplication of the exact indicator yields an exact weighted count. -/
theorem intervalWeight_eq_floor_sums {α : Type} (xs : List α) (f w : α → Int)
    (M s t : Int) (hM : 0 < M) (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    intervalWeight xs f w M s t =
      (xs.map (fun u => w u * ((f u+M-s)/M))).sum -
      (xs.map (fun u => w u * ((f u+M-t)/M))).sum := by
  induction xs with
  | nil => simp [intervalWeight]
  | cons u xs ih =>
    have hi := congrArg (fun z : Int => w u*z)
      (interval_indicator (f u) M s t hM hs0 hst htM)
    by_cases h : s ≤ f u % M ∧ f u % M < t
    · simp [intervalWeight, h] at ih ⊢
      simp [h, Int.mul_sub] at hi
      omega
    · simp [intervalWeight, h] at ih ⊢
      simp [h, Int.mul_sub] at hi
      omega

/-- Linearity for finite integer sums, independent of any floor algorithm. -/
theorem sum_map_linear {α : Type} (xs : List α) (f g : α → Int) (c : Int) :
    (xs.map (fun u => c*f u+g u)).sum =
      c*(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- First index-weighted floor moment. -/
def weightedFloorSum (n : Nat) (M a b : Int) : Int :=
  ((List.range n).map (fun (i : Nat) => (i:Int)*((a*(i:Int)+b)/M))).sum

/-- Sum of the actual first coordinates u=l+i of compatible points. -/
def rectangleMoment (n : Nat) (M A B l s t : Int) : Int :=
  intervalWeight (List.range n) (fun i => A+B*(l+(i:Int)))
    (fun i => l+(i:Int)) M s t

/-- The first coordinate sum is obtained from two weighted floor sums and
one exact rectangle count, with no enumeration in the identity itself. -/
theorem rectangleMoment_eq_floor_sums (n : Nat) (M A B l s t : Int)
    (hM : 0 < M) (hs0 : 0 ≤ s) (hst : s ≤ t) (htM : t ≤ M) :
    rectangleMoment n M A B l s t =
      l*(rectangleCount n M A B l s t : Int) +
      weightedFloorSum n M B (A+B*l+M-s)-
      weightedFloorSum n M B (A+B*l+M-t) := by
  rw [rectangleMoment, intervalWeight_eq_floor_sums _ _ _ M s t hM hs0 hst htM,
    rectangleCount_eq_floor_sums n M A B l s t hM hs0 hst htM]
  have hs : ∀ i : Nat, A+B*(l+(i:Int))+M-s = B*(i:Int)+(A+B*l+M-s) := by
    intro i
    grind
  have ht : ∀ i : Nat, A+B*(l+(i:Int))+M-t = B*(i:Int)+(A+B*l+M-t) := by
    intro i
    grind
  simp only [hs, ht, Int.add_mul, sum_map_linear, floorSum, weightedFloorSum]
  grind

/-- Count one means that the weight sum is the weight of the unique entry. -/
theorem intervalCount_one_extract {α : Type} (xs : List α) (f w : α → Int)
    (M s t : Int) (hone : intervalCount xs f M s t = 1) :
    ∃ u ∈ xs, (s ≤ f u % M ∧ f u % M < t) ∧
      intervalWeight xs f w M s t = w u ∧
      ∀ v ∈ xs, (s ≤ f v % M ∧ f v % M < t) → v = u := by
  cases he : xs.filter (fun u => decide (s ≤ f u % M ∧ f u % M < t)) with
  | nil =>
    unfold intervalCount at hone
    rw [he] at hone
    simp at hone
  | cons u tail =>
    have ht : tail = [] := by
      have hh := hone
      unfold intervalCount at hh
      rw [he] at hh
      simp only [List.length_cons] at hh
      have hz : tail.length = 0 := by omega
      exact List.length_eq_zero_iff.mp hz
    have hu : u ∈ xs.filter (fun u => decide (s ≤ f u % M ∧ f u % M < t)) := by
      rw [he]
      exact List.mem_cons_self
    obtain ⟨humem, huok⟩ := List.mem_filter.mp hu
    refine ⟨u, humem, of_decide_eq_true huok, ?_, ?_⟩
    · unfold intervalWeight
      rw [he, ht]
      simp
    · intro v hvmem hvok
      have hv : v ∈ xs.filter (fun u => decide (s ≤ f u % M ∧ f u % M < t)) :=
        List.mem_filter.mpr ⟨hvmem, decide_eq_true hvok⟩
      rw [he, ht] at hv
      simpa using hv

/-- A singleton rectangle returns its actual first coordinate as the first
moment. This is conditional on the count being one; it does not find a box. -/
theorem rectangleCount_one_extract (n : Nat) (M A B l s t : Int)
    (hone : rectangleCount n M A B l s t = 1) :
    ∃ i : Nat, i < n ∧
      (s ≤ (A+B*(l+(i:Int)))%M ∧ (A+B*(l+(i:Int)))%M < t) ∧
      rectangleMoment n M A B l s t = l+(i:Int) ∧
      ∀ j : Nat, j < n →
        (s ≤ (A+B*(l+(j:Int)))%M ∧ (A+B*(l+(j:Int)))%M < t) → j = i := by
  simpa [rectangleCount, rectangleMoment, List.mem_range] using
    intervalCount_one_extract (List.range n) (fun i => A+B*(l+(i:Int)))
      (fun i => l+(i:Int)) M s t hone

end ReverseRoutes.CompressedCount
