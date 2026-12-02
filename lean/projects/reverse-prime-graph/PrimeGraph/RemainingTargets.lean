import PrimeGraph.BitGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq

/-!
# Remaining written-results targets

By Dom the Developer.

The declarations ending in `Target` record written v5 results as propositions.
A definition of a proposition does not assert it. The closed-grid target is proved
below by `closedGrid_cardinality`; the density and menu-cardinality targets remain
formalization obligations. Any other proved components are separate theorems.
The full sweep lower bound and bit-cost refinement still require their complete
algorithmic models; no surrogate cost formula is introduced here.
-/

namespace PrimeGraph.RemainingTargets

/-- Closed square of integer carry-compatible points, including both endpoints. -/
def closedGridCarryPoints (m R : Nat) : Finset (Nat × Nat) :=
  ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter
    (fun xy => m ∣ xy.1 + R * xy.2)

/-- The written cardinality result; the unit condition is essential. -/
def ClosedGridCardinalityTarget : Prop :=
  ∀ m R : Nat, 0 < m → Nat.Coprime R m →
    (closedGridCarryPoints m R).card = m + 3

/-- Ratio class in one dyadic residue layer. -/
def ratioClass (r c : Nat) : Finset Nat :=
  (Finset.range (2 ^ r)).filter (fun R => R % 8 = c)

/-- A violation of the squared, division-free version of the width bound. -/
def HasThinOddDirection (m a b R : Nat) : Prop :=
  ∃ alpha beta : Int, alpha ≠ 0 ∧ beta ≠ 0 ∧ Odd alpha ∧ Odd beta ∧
    64 * (m : Int) * ((a : Int) * |alpha| + (b : Int) * |beta|) ^ 2 <
      (a : Int) * (b : Int) * (Int.gcd (m : Int) (alpha * (R : Int) - beta) : Int) ^ 2

noncomputable def badRatios (r a b c : Nat) : Finset Nat := by
  classical
  exact (ratioClass r c).filter (fun R => HasThinOddDirection (2 ^ r) a b R)

/-- Strictly fewer than one quarter of ratios fail the width bound.
This is the odd-direction density statement, not an all-direction assertion
for arbitrary aspect ratios; coordinate axes may change that latter problem. -/
def RatioDensityTarget : Prop :=
  ∀ r a b c : Nat, 3 ≤ r → 0 < a → 0 < b → c < 8 → c % 2 = 1 →
    4 * (badRatios r a b c).card < (ratioClass r c).card

/-- Both same-sign canonical representatives for one positive odd coefficient. -/
def canonicalPairChoices (D R alpha : Nat) : Finset (Int × Int) :=
  {((alpha : Int), ((alpha * R % D : Nat) : Int)),
   ((alpha : Int), ((alpha * R % D : Nat) : Int) - (D : Int))}

/-- Finset unions perform the deduplication across dyadic moduli. -/
def canonicalMenu (r R : Nat) : Finset (Int × Int) :=
  (Finset.range (r + 1)).biUnion fun j =>
    ((Finset.range (2 ^ j)).filter fun alpha => alpha % 2 = 1).biUnion fun alpha =>
      canonicalPairChoices (2 ^ j) R alpha

/-- Cardinality of the deduplicated menu, not a polynomial-time enumeration bound. -/
def CanonicalMenuCardinalityTarget : Prop :=
  ∀ r R : Nat, 0 < r → R % 2 = 1 →
    (canonicalMenu r R).card = 3 * 2 ^ r / 2 - 1

theorem badRatios_subset (r a b c : Nat) : badRatios r a b c ⊆ ratioClass r c := by
  classical
  exact Finset.filter_subset _ _

theorem ratioClass_member_bounds (r c R : Nat) (h : R ∈ ratioClass r c) :
    R < 2 ^ r ∧ R % 8 = c := by
  have h := Finset.mem_filter.mp h
  exact ⟨Finset.mem_range.mp h.1, h.2⟩

theorem canonicalMenu_one :
    canonicalMenu 1 1 = {((1 : Int), (1 : Int)), ((1 : Int), (-1 : Int))} := by
  decide

theorem canonicalMenu_two_card : (canonicalMenu 2 1).card = 5 := by decide

/-- The unique residue in [0,m) whose sum with z is divisible by m. -/
def complementResidue (m z : Nat) : Nat :=
  if z % m = 0 then 0 else m - z % m

theorem complementResidue_lt (m z : Nat) (hm : 0 < m) : complementResidue m z < m := by
  have hr := Nat.mod_lt z hm
  unfold complementResidue
  split <;> omega

theorem complementResidue_dvd (m z : Nat) (hm : 0 < m) :
    m ∣ complementResidue m z + z := by
  have hr := Nat.mod_lt z hm
  have hd := Nat.mod_add_div z m
  unfold complementResidue
  split
  · rename_i hz
    refine ⟨z / m, ?_⟩
    omega
  · rename_i hz
    refine ⟨z / m + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem complementResidue_unique (m z x : Nat) (hm : 0 < m)
    (hx : x < m) (hd : m ∣ x + z) : x = complementResidue m z := by
  have hc := complementResidue_dvd m z hm
  have hsum : Nat.ModEq m (x + z) (complementResidue m z + z) := by
    change (x + z) % m = (complementResidue m z + z) % m
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd hc]
  exact (Nat.ModEq.add_right_cancel' z hsum).eq_of_lt_of_lt hx
    (complementResidue_lt m z hm)

theorem closedGrid_member_iff (m R x y : Nat) :
    (x, y) ∈ closedGridCarryPoints m R ↔ x ≤ m ∧ y ≤ m ∧ m ∣ x + R * y := by
  constructor
  · intro h
    have h := Finset.mem_filter.mp h
    have hxy := Finset.mem_product.mp h.1
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hxy.1),
      Nat.le_of_lt_succ (Finset.mem_range.mp hxy.2), h.2⟩
  · rintro ⟨hx, hy, hd⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hd⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

def closedGridBase (m R : Nat) : Finset (Nat × Nat) :=
  (Finset.range (m + 1)).image (fun y => (complementResidue m (R * y), y))

def closedGridExtra (m : Nat) : Finset (Nat × Nat) := {(m, 0), (m, m)}

theorem multiple_at_endpoint (m y : Nat) (hy : y ≤ m) (hd : m ∣ y) :
    y = 0 ∨ y = m := by
  obtain ⟨k, hk⟩ := hd
  by_cases hz : k = 0
  · left
    simpa only [hz, Nat.mul_zero] using hk
  · right
    apply Nat.le_antisymm hy
    have hkpos : 1 ≤ k := by omega
    have hmul := Nat.mul_le_mul_left m hkpos
    simpa only [Nat.mul_one, ← hk] using hmul

theorem closedGrid_decomposition (m R : Nat) (hm : 0 < m) (hcop : Nat.Coprime R m) :
    closedGridCarryPoints m R = closedGridBase m R ∪ closedGridExtra m := by
  ext xy
  constructor
  · intro h
    rcases xy with ⟨x, y⟩
    obtain ⟨hx, hy, hd⟩ := (closedGrid_member_iff m R x y).mp h
    by_cases hlt : x < m
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨y, Finset.mem_range.mpr (by omega), ?_⟩
      exact Prod.ext (complementResidue_unique m (R * y) x hm hlt hd).symm rfl
    · have hxm : x = m := by omega
      subst x
      have hry : m ∣ R * y := (Nat.dvd_add_iff_right (dvd_refl m)).mpr hd
      have hyd : m ∣ y := hcop.symm.dvd_of_dvd_mul_left hry
      apply Finset.mem_union.mpr
      right
      rcases multiple_at_endpoint m y hy hyd with hz | he
      · simp [closedGridExtra, hz]
      · simp [closedGridExtra, he]
  · intro h
    rcases Finset.mem_union.mp h with hb | he
    · rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      apply (closedGrid_member_iff m R _ _).mpr
      exact ⟨Nat.le_of_lt (complementResidue_lt m (R * y) hm),
        Nat.le_of_lt_succ (Finset.mem_range.mp hy), complementResidue_dvd m (R * y) hm⟩
    · simp only [closedGridExtra, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · apply (closedGrid_member_iff m R _ _).mpr
        exact ⟨Nat.le_refl m, Nat.zero_le m, by simp⟩
      · apply (closedGrid_member_iff m R _ _).mpr
        refine ⟨Nat.le_refl m, Nat.le_refl m, ?_⟩
        exact dvd_add (dvd_refl m) (dvd_mul_left m R)

theorem closedGridBase_card (m R : Nat) : (closedGridBase m R).card = m + 1 := by
  have hi : Function.Injective (fun y : Nat => (complementResidue m (R * y), y)) := by
    intro a b h
    exact congrArg Prod.snd h
  unfold closedGridBase
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

theorem closedGridExtra_card (m : Nat) (hm : 0 < m) : (closedGridExtra m).card = 2 := by
  have hp : (m, 0) ≠ (m, m) := by
    intro h
    have he := congrArg Prod.snd h
    omega
  simp [closedGridExtra, hp]

theorem closedGrid_disjoint (m R : Nat) (hm : 0 < m) :
    Disjoint (closedGridBase m R) (closedGridExtra m) := by
  apply Finset.disjoint_left.mpr
  intro xy hb he
  rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
  have hlt := complementResidue_lt m (R * y) hm
  simp only [closedGridExtra, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he
  · have hx := congrArg Prod.fst he
    dsimp at hx
    omega
  · have hx := congrArg Prod.fst he
    dsimp at hx
    omega

/-- Complete proof of the closed-grid target, for every positive modulus. -/
theorem closedGrid_cardinality : ClosedGridCardinalityTarget := by
  intro m R hm hcop
  rw [closedGrid_decomposition m R hm hcop,
    Finset.card_union_of_disjoint (closedGrid_disjoint m R hm),
    closedGridBase_card m R, closedGridExtra_card m hm]

end PrimeGraph.RemainingTargets
