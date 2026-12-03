module

public import DivisorBoundary

/-!
# Literal quotient grouping below the square-root cutoff

Distinct positive denominators whose product is at most the numerator have
strictly different natural quotients. Consequently, on a finite positive
index set below the square-root cutoff, grouping equal quotient values saves
no groups. The same assertion holds for the neighboring numerator `N - 1`,
including at the exact square endpoint `t*t = N`.

The conclusions concern literal grouping by the values of `N / d`. They are
not lower bounds against other arithmetic algorithms or compressed symbolic
representations. No evaluator, factor recovery procedure, or bit-cost result
is supplied.
-/

@[expose] public section

namespace QuadraticResidueStructure

/-- A product condition is enough to separate two quotient values strictly. -/
theorem quotient_strict_of_product_le (N d e : Nat)
    (positive : 0 < d) (ordered : d < e) (productBound : d * e ≤ N) :
    N / e < N / d := by
  have positiveE : 0 < e := lt_trans positive ordered
  have quotientLower : d ≤ N / e :=
    (Nat.le_div_iff_mul_le positiveE).mpr productBound
  have quotientProduct : (N / e) * e ≤ N := Nat.div_mul_le_self N e
  have step : (N / e + 1) * d ≤ (N / e) * e := by nlinarith
  have lower : N / e + 1 ≤ N / d :=
    (Nat.le_div_iff_mul_le positive).mpr (le_trans step quotientProduct)
  omega

/-- Quotient values are strictly decreasing on positive denominators at or
below a square-root cutoff. -/
theorem quotient_strict_below_square (N d e : Nat)
    (positive : 0 < d) (ordered : d < e) (squareBound : e * e ≤ N) :
    N / e < N / d := by
  apply quotient_strict_of_product_le N d e positive ordered
  exact le_trans (Nat.mul_le_mul_right e (Nat.le_of_lt ordered)) squareBound

/-- The neighboring numerator also has no equal quotient values in this
range. This includes the case `N = e*e`: distinct indices satisfy `d*e < N`. -/
theorem neighbor_quotient_strict_below_square (N d e : Nat)
    (positive : 0 < d) (ordered : d < e) (squareBound : e * e ≤ N) :
    (N - 1) / e < (N - 1) / d := by
  apply quotient_strict_of_product_le (N - 1) d e positive ordered
  have strictProduct : d * e < e * e :=
    Nat.mul_lt_mul_of_pos_right ordered (lt_trans positive ordered)
  omega

/-- Both neighboring quotient maps are injective on any finite set of
positive indices below the stated square bound. -/
theorem neighboring_quotients_injective (N : Nat) (indices : Finset Nat)
    (bounded : ∀ d ∈ indices, 0 < d ∧ d * d ≤ N) :
    Set.InjOn (fun d => N / d) (indices : Set Nat) ∧
      Set.InjOn (fun d => (N - 1) / d) (indices : Set Nat) := by
  constructor
  · intro d memberD e memberE equal
    change N / d = N / e at equal
    by_contra different
    rcases lt_or_gt_of_ne different with ordered | ordered
    · have strict := quotient_strict_below_square N d e
        (bounded d memberD).1 ordered (bounded e memberE).2
      omega
    · have strict := quotient_strict_below_square N e d
        (bounded e memberE).1 ordered (bounded d memberD).2
      omega
  · intro d memberD e memberE equal
    change (N - 1) / d = (N - 1) / e at equal
    by_contra different
    rcases lt_or_gt_of_ne different with ordered | ordered
    · have strict := neighbor_quotient_strict_below_square N d e
        (bounded d memberD).1 ordered (bounded e memberE).2
      omega
    · have strict := neighbor_quotient_strict_below_square N e d
        (bounded e memberE).1 ordered (bounded d memberD).2
      omega

/-- Literal equal-quotient grouping has exactly as many groups as input
indices, for each neighboring numerator separately. -/
theorem neighboring_quotient_group_count (N : Nat) (indices : Finset Nat)
    (bounded : ∀ d ∈ indices, 0 < d ∧ d * d ≤ N) :
    (indices.image (fun d => N / d)).card = indices.card ∧
      (indices.image (fun d => (N - 1) / d)).card = indices.card := by
  obtain ⟨leftInjective, rightInjective⟩ := neighboring_quotients_injective N indices bounded
  exact ⟨Finset.card_image_of_injOn leftInjective,
    Finset.card_image_of_injOn rightInjective⟩

/-- On the closed divisor-search prefix `[2,t]`, the number of distinct
quotients is exactly `t - 1` for both neighboring numerators. For `t < 2`
this correctly gives zero. No plateau compression occurs on either sum. -/
theorem neighboring_quotient_group_count_Icc (N t : Nat) (squareBound : t * t ≤ N) :
    ((Finset.Icc 2 t).image (fun d => N / d)).card = t - 1 ∧
      ((Finset.Icc 2 t).image (fun d => (N - 1) / d)).card = t - 1 := by
  have counts := neighboring_quotient_group_count N (Finset.Icc 2 t) (by
    intro d member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp member
    exact ⟨by omega, le_trans (Nat.mul_self_le_mul_self upper) squareBound⟩)
  simpa only [Nat.card_Icc, show t + 1 - 2 = t - 1 by omega] using counts

end QuadraticResidueStructure
