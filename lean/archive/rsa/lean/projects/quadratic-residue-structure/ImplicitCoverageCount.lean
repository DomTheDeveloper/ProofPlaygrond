module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

/-!
# Exact distinct coverage of an implicit affine rectangle

An affine rectangle may contain many index pairs representing the same
integer. For coprime positive steps, every fiber is a finite path in the
primitive collision direction. Selecting its first vertex counts distinct
images without counting overlaps twice.

The resulting closed formula concerns a supplied affine family. It does not
construct exclusion certificates or a cover of a reciprocal-floor boundary.

A cutoff is constant on each collision fiber. The clipped distinct count is
therefore the difference of two half-open rectangle pair counts. The reduction
is exact; an efficient linear-floor-sum evaluator and its running-time bound
are not formalized in this module.
-/

@[expose] public section

namespace QuadraticResidueStructure

open Finset

/-- Distinct natural numbers represented by an affine rectangle of indices. -/
def affineRectangleImage (a u h R L : Nat) : Finset Nat :=
  (range (R + 1) ×ˢ range (L + 1)).image
    (fun pair => a + u * pair.1 + h * pair.2)

private def affineCanonicalIndices (u h R L : Nat) : Finset (Nat × Nat) :=
  (range (R + 1) ×ˢ range (L + 1)) \
    (Ico h (R + 1) ×ˢ range (L + 1 - u))

private theorem mem_affineCanonicalIndices (u h R L r j : Nat) :
    (r, j) ∈ affineCanonicalIndices u h R L ↔
      r ≤ R ∧ j ≤ L ∧ (r < h ∨ L < j + u) := by
  simp only [affineCanonicalIndices, mem_sdiff, mem_product, mem_range, mem_Ico]
  omega

private theorem affineCanonicalIndices_card (u h R L : Nat) :
    (affineCanonicalIndices u h R L).card =
      (R + 1) * (L + 1) - ((R + 1) - h) * ((L + 1) - u) := by
  have contained : (Ico h (R + 1) ×ˢ range (L + 1 - u)) ⊆
      (range (R + 1) ×ˢ range (L + 1)) := by
    intro pair member
    simp only [mem_product, mem_Ico, mem_range] at member ⊢
    omega
  rw [affineCanonicalIndices, card_sdiff_of_subset contained]
  simp only [card_product, card_range, Nat.card_Ico]

private theorem affine_exists_canonical (u h R L r j : Nat) (positiveStep : 0 < h)
    (rowBound : r ≤ R) (columnBound : j ≤ L) :
    ∃ r' j', (r', j') ∈ affineCanonicalIndices u h R L ∧
      u * r' + h * j' = u * r + h * j := by
  induction r using Nat.strong_induction_on generalizing j with
  | h r inductionHypothesis =>
    by_cases canonical : r < h ∨ L < j + u
    · exact ⟨r, j, (mem_affineCanonicalIndices u h R L r j).mpr
        ⟨rowBound, columnBound, canonical⟩, rfl⟩
    have stepAtMost : h ≤ r := by omega
    have nextColumnBound : j + u ≤ L := by omega
    have earlier : r - h < r := Nat.sub_lt (by omega) positiveStep
    obtain ⟨r', j', member, equality⟩ := inductionHypothesis (r - h) earlier (j + u)
      (le_trans (Nat.sub_le r h) rowBound) nextColumnBound
    refine ⟨r', j', member, equality.trans ?_⟩
    calc
      u * (r - h) + h * (j + u) = u * (r - h + h) + h * j := by ring
      _ = u * r + h * j := by rw [Nat.sub_add_cancel stepAtMost]

private theorem affine_canonical_row_le (u h L r j s k : Nat)
    (positiveStep : 0 < h) (coprimeSteps : Nat.Coprime u h)
    (columnBound : j ≤ L) (canonical : s < h ∨ L < k + u)
    (sameImage : u * r + h * j = u * s + h * k) : s ≤ r := by
  by_contra notAtMost
  have rowLess : r < s := by omega
  have congruentProducts : Nat.ModEq h (u * r) (u * s) := by
    change (u * r) % h = (u * s) % h
    have congruence := congrArg (fun value => value % h) sameImage
    simpa [Nat.add_mod, Nat.mul_mod] using congruence
  have congruentRows : Nat.ModEq h r s :=
    congruentProducts.cancel_left_of_coprime coprimeSteps.symm.gcd_eq_one
  have nextRow : r + h ≤ s := congruentRows.add_le_of_lt rowLess
  have scaledRows := Nat.mul_le_mul_left u nextRow
  have nextColumn : k + u ≤ j := by nlinarith
  rcases canonical with tooEarly | tooHigh <;> omega

private theorem affine_canonical_injective (a u h R L : Nat)
    (positiveStep : 0 < h) (coprimeSteps : Nat.Coprime u h) :
    Set.InjOn (fun pair : Nat × Nat => a + u * pair.1 + h * pair.2)
      (affineCanonicalIndices u h R L) := by
  intro first firstMember second secondMember sameImage
  change a + u * first.1 + h * first.2 = a + u * second.1 + h * second.2 at sameImage
  obtain ⟨firstRowBound, firstColumnBound, firstCanonical⟩ :=
    (mem_affineCanonicalIndices u h R L first.1 first.2).mp firstMember
  obtain ⟨secondRowBound, secondColumnBound, secondCanonical⟩ :=
    (mem_affineCanonicalIndices u h R L second.1 second.2).mp secondMember
  have equality : u * first.1 + h * first.2 = u * second.1 + h * second.2 := by
    omega
  have secondAtMost := affine_canonical_row_le u h L first.1 first.2 second.1 second.2
    positiveStep coprimeSteps firstColumnBound secondCanonical equality
  have firstAtMost := affine_canonical_row_le u h L second.1 second.2 first.1 first.2
    positiveStep coprimeSteps secondColumnBound firstCanonical equality.symm
  have rowsEqual : first.1 = second.1 := le_antisymm firstAtMost secondAtMost
  apply Prod.ext rowsEqual
  nlinarith

private theorem affineRectangleImage_eq_canonical_image (a u h R L : Nat)
    (positiveStep : 0 < h) :
    affineRectangleImage a u h R L =
      (affineCanonicalIndices u h R L).image
        (fun pair => a + u * pair.1 + h * pair.2) := by
  apply Finset.Subset.antisymm
  · intro value member
    obtain ⟨pair, pairMember, valueEquality⟩ := mem_image.mp member
    have bounds : pair.1 ≤ R ∧ pair.2 ≤ L := by
      simpa only [mem_product, mem_range, Nat.lt_succ_iff] using pairMember
    obtain ⟨r, j, canonicalMember, equality⟩ := affine_exists_canonical u h R L
      pair.1 pair.2 positiveStep bounds.1 bounds.2
    apply mem_image.mpr
    refine ⟨(r, j), canonicalMember, ?_⟩
    dsimp only
    omega
  · exact image_subset_image sdiff_subset

/-- Exact coverage for coprime steps. The subtracted rectangle counts
noninitial vertices of the collision paths, so overlaps are removed exactly. -/
theorem affineRectangleImage_card_of_coprime (a u h R L : Nat)
    (positiveStep : 0 < h) (coprimeSteps : Nat.Coprime u h) :
    (affineRectangleImage a u h R L).card =
      (R + 1) * (L + 1) - ((R + 1) - h) * ((L + 1) - u) := by
  rw [affineRectangleImage_eq_canonical_image a u h R L positiveStep,
    card_image_of_injOn (affine_canonical_injective a u h R L positiveStep coprimeSteps)]
  exact affineCanonicalIndices_card u h R L

/-- Exact distinct coverage for arbitrary natural row steps and a positive
within-row step. Dividing both steps by their gcd identifies the primitive
collision direction. All subtractions in the formula are natural subtraction. -/
theorem affineRectangleImage_card (a u h R L : Nat) (positiveStep : 0 < h) :
    (affineRectangleImage a u h R L).card =
      (R + 1) * (L + 1) -
        ((R + 1) - h / Nat.gcd u h) * ((L + 1) - u / Nat.gcd u h) := by
  have positiveGcd : 0 < Nat.gcd u h := Nat.gcd_pos_of_pos_right u positiveStep
  have positiveNormalizedStep : 0 < h / Nat.gcd u h :=
    Nat.div_pos (Nat.gcd_le_right u positiveStep) positiveGcd
  have recoverRowStep : Nat.gcd u h * (u / Nat.gcd u h) = u :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left u h)
  have recoverColumnStep : Nat.gcd u h * (h / Nat.gcd u h) = h :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right u h)
  have imageEquality : affineRectangleImage a u h R L =
      (affineRectangleImage 0 (u / Nat.gcd u h) (h / Nat.gcd u h) R L).image
        (fun value => a + Nat.gcd u h * value) := by
    unfold affineRectangleImage
    rw [image_image]
    apply image_congr
    intro pair _
    simp only [Function.comp_apply, zero_add, Nat.mul_add, ← Nat.mul_assoc,
      recoverRowStep, recoverColumnStep, Nat.add_assoc]
  have injectiveScaling : Function.Injective (fun value : Nat => a + Nat.gcd u h * value) := by
    intro first second equality
    change a + Nat.gcd u h * first = a + Nat.gcd u h * second at equality
    apply Nat.mul_left_cancel positiveGcd
    omega
  rw [imageEquality, card_image_of_injective _ injectiveScaling]
  exact affineRectangleImage_card_of_coprime 0 (u / Nat.gcd u h) (h / Nat.gcd u h)
    R L positiveNormalizedStep (Nat.coprime_div_gcd_div_gcd positiveGcd)

/-- The number of index pairs below a cutoff, with half-open row and column
counts. A zero dimension gives an empty rectangle, without an inclusive-zero
endpoint being introduced by natural subtraction. This count includes
multiplicity when two pairs represent the same value. -/
def affineClippedPairCount (a u h rows columns cutoff : Nat) : Nat :=
  ((range rows ×ˢ range columns).filter
    (fun pair => a + u * pair.1 + h * pair.2 ≤ cutoff)).card

private theorem affine_bad_filter_card (u h R L : Nat)
    (predicate : Nat → Prop) [DecidablePred predicate] :
    ((Ico h (R + 1) ×ˢ range (L + 1 - u)).filter
      (fun pair => predicate (u * pair.1 + h * pair.2))).card =
    ((range (R + 1 - h) ×ˢ range (L + 1 - u)).filter
      (fun pair => predicate (h * u + u * pair.1 + h * pair.2))).card := by
  symm
  apply card_bij (fun pair _ => (pair.1 + h, pair.2))
  · intro pair member
    rcases mem_filter.mp member with ⟨bounds, accepted⟩
    simp only [mem_product, mem_range] at bounds
    apply mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simp only [mem_product, mem_Ico, mem_range]
      omega
    · dsimp only
      convert accepted using 1
      ring
  · intro first _ second _ equality
    have rows := congrArg Prod.fst equality
    have columns := congrArg Prod.snd equality
    apply Prod.ext <;> dsimp only at rows columns ⊢ <;> omega
  · intro pair member
    rcases mem_filter.mp member with ⟨bounds, accepted⟩
    simp only [mem_product, mem_Ico, mem_range] at bounds
    have recoverRow : pair.1 - h + h = pair.1 := Nat.sub_add_cancel bounds.1.1
    refine ⟨(pair.1 - h, pair.2), ?_, ?_⟩
    · apply mem_filter.mpr
      refine ⟨?_, ?_⟩
      · simp only [mem_product, mem_range]
        omega
      · dsimp only
        convert accepted using 1
        calc
          h * u + u * (pair.1 - h) + h * pair.2 =
              u * (pair.1 - h + h) + h * pair.2 := by ring
          _ = u * pair.1 + h * pair.2 := by rw [recoverRow]
    · dsimp only
      exact Prod.ext recoverRow rfl

private theorem affineRectangleImage_filter_card_of_coprime (u h R L : Nat)
    (positiveStep : 0 < h) (coprimeSteps : Nat.Coprime u h)
    (predicate : Nat → Prop) [DecidablePred predicate] :
    ((affineRectangleImage 0 u h R L).filter predicate).card =
      ((range (R + 1) ×ˢ range (L + 1)).filter
        (fun pair => predicate (u * pair.1 + h * pair.2))).card -
      ((range (R + 1 - h) ×ˢ range (L + 1 - u)).filter
        (fun pair => predicate (h * u + u * pair.1 + h * pair.2))).card := by
  rw [affineRectangleImage_eq_canonical_image 0 u h R L positiveStep, filter_image]
  rw [card_image_of_injOn ((affine_canonical_injective 0 u h R L positiveStep
    coprimeSteps).mono (filter_subset _ _))]
  simp only [zero_add]
  have filteredDifference :
      (affineCanonicalIndices u h R L).filter
          (fun pair => predicate (u * pair.1 + h * pair.2)) =
        ((range (R + 1) ×ˢ range (L + 1)).filter
          (fun pair => predicate (u * pair.1 + h * pair.2))) \
        ((Ico h (R + 1) ×ˢ range (L + 1 - u)).filter
          (fun pair => predicate (u * pair.1 + h * pair.2))) := by
    ext pair
    simp only [affineCanonicalIndices, mem_filter, mem_sdiff]
    tauto
  have contained :
      ((Ico h (R + 1) ×ˢ range (L + 1 - u)).filter
          (fun pair => predicate (u * pair.1 + h * pair.2))) ⊆
        ((range (R + 1) ×ˢ range (L + 1)).filter
          (fun pair => predicate (u * pair.1 + h * pair.2))) := by
    apply filter_subset_filter
    intro pair member
    simp only [mem_product, mem_Ico, mem_range] at member ⊢
    omega
  rw [filteredDifference, card_sdiff_of_subset contained, affine_bad_filter_card]

/-- Exact distinct coverage below a cutoff. The first pair count includes
all representations; the second removes precisely the noninitial vertices
of each collision fiber. Its half-open dimensions handle empty overlap
rectangles, and the formula also allows a zero row step. -/
theorem affineRectangleImage_filter_card (a u h R L cutoff : Nat)
    (positiveStep : 0 < h) :
    ((affineRectangleImage a u h R L).filter (fun value => value ≤ cutoff)).card =
      affineClippedPairCount a u h (R + 1) (L + 1) cutoff -
      affineClippedPairCount (a + h * (u / Nat.gcd u h)) u h
        ((R + 1) - h / Nat.gcd u h) ((L + 1) - u / Nat.gcd u h) cutoff := by
  have positiveGcd : 0 < Nat.gcd u h := Nat.gcd_pos_of_pos_right u positiveStep
  have positiveNormalizedStep : 0 < h / Nat.gcd u h :=
    Nat.div_pos (Nat.gcd_le_right u positiveStep) positiveGcd
  have recoverRowStep : Nat.gcd u h * (u / Nat.gcd u h) = u :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left u h)
  have recoverColumnStep : Nat.gcd u h * (h / Nat.gcd u h) = h :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right u h)
  have imageEquality : affineRectangleImage a u h R L =
      (affineRectangleImage 0 (u / Nat.gcd u h) (h / Nat.gcd u h) R L).image
        (fun value => a + Nat.gcd u h * value) := by
    unfold affineRectangleImage
    rw [image_image]
    apply image_congr
    intro pair _
    simp only [Function.comp_apply, zero_add, Nat.mul_add, ← Nat.mul_assoc,
      recoverRowStep, recoverColumnStep, Nat.add_assoc]
  have injectiveScaling : Function.Injective (fun value : Nat => a + Nat.gcd u h * value) := by
    intro first second equality
    change a + Nat.gcd u h * first = a + Nat.gcd u h * second at equality
    apply Nat.mul_left_cancel positiveGcd
    omega
  rw [imageEquality, filter_image, card_image_of_injective _ injectiveScaling]
  have count := affineRectangleImage_filter_card_of_coprime (u / Nat.gcd u h)
    (h / Nat.gcd u h) R L positiveNormalizedStep
    (Nat.coprime_div_gcd_div_gcd positiveGcd)
    (fun value => a + Nat.gcd u h * value ≤ cutoff)
  simpa only [affineClippedPairCount, Nat.mul_add, ← Nat.mul_assoc,
    recoverRowStep, recoverColumnStep, Nat.add_assoc] using count

end QuadraticResidueStructure
