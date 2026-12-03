import Std

/-!
# Exact coverage and diminishing marginal gain on a finite domain

`covers region candidate` is an arbitrary Boolean relation. A selection covers
a candidate when at least one selected region covers it. `coverage` counts
covered occurrences in an explicitly supplied finite universe, called `domain`.

The universe is represented by a list: repeated candidate entries contribute
with their multiplicity. When `domain.Nodup`, this is the number of distinct
covered candidates. In contrast, repeated selected regions never increase
coverage. Region ordering does not change coverage either.

`gain` counts only newly covered occurrences. Its exact decomposition and its
decrease under enlarging the previous selection formalize overlap accounting
and diminishing returns. No choice algorithm, approximation ratio, arithmetic
target, complete infinite-domain coverage, or search-time bound is asserted.
-/

namespace RSA.FiniteCoverage

universe u v

variable {α : Type u} {Region : Type v}

/-- Whether at least one selected region covers a candidate. -/
def covered (covers : Region → α → Bool) (selected : List Region) (x : α) : Bool :=
  selected.any (fun region => covers region x)

/-- Count covered occurrences of the finite universe list. -/
def coverage (covers : Region → α → Bool) (domain : List α)
    (selected : List Region) : Nat :=
  domain.countP (covered covers selected)

/-- Additional coverage supplied by `added`, excluding all previous coverage. -/
def gain (covers : Region → α → Bool) (domain : List α)
    (selected added : List Region) : Nat :=
  domain.countP (fun x => covered covers added x && !covered covers selected x)

/-- The gain from adding one region. -/
def marginal (covers : Region → α → Bool) (domain : List α)
    (selected : List Region) (region : Region) : Nat :=
  gain covers domain selected [region]

/-- Occurrences covered by both region selections, counted once per occurrence. -/
def overlap (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) : Nat :=
  domain.countP (fun x => covered covers left x && covered covers right x)

theorem covered_iff (covers : Region → α → Bool) (selected : List Region) (x : α) :
    covered covers selected x = true ↔
      ∃ region, region ∈ selected ∧ covers region x = true := by
  simp [covered]

theorem covered_append (covers : Region → α → Bool)
    (left right : List Region) (x : α) :
    covered covers (left ++ right) x =
      (covered covers left x || covered covers right x) := by
  simp [covered]

/-- Membership inclusion between selected lists suffices; multiplicities do not matter. -/
theorem covered_mono (covers : Region → α → Bool) (left right : List Region)
    (included : left ⊆ right) (x : α) :
    covered covers left x = true → covered covers right x = true := by
  intro hx
  rcases (covered_iff covers left x).mp hx with ⟨region, hr, hc⟩
  exact (covered_iff covers right x).mpr ⟨region, included hr, hc⟩

theorem coverage_le_length (covers : Region → α → Bool)
    (domain : List α) (selected : List Region) :
    coverage covers domain selected ≤ domain.length :=
  List.countP_le_length

theorem coverage_mono (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) (included : left ⊆ right) :
    coverage covers domain left ≤ coverage covers domain right := by
  apply List.countP_mono_left
  intro x _
  exact covered_mono covers left right included x

/-- Exact union decomposition: previous coverage plus genuinely new coverage. -/
theorem coverage_union_eq (covers : Region → α → Bool) (domain : List α)
    (selected added : List Region) :
    coverage covers domain (selected ++ added) =
      coverage covers domain selected + gain covers domain selected added := by
  induction domain with
  | nil => simp [coverage, gain]
  | cons x xs ih =>
    simp only [coverage, gain, List.countP_cons, covered_append] at *
    cases hs : covered covers selected x <;> cases ha : covered covers added x <;>
      simp_all <;> omega

/-- The added selection splits exactly into new occurrences and overlap. -/
theorem gain_add_overlap (covers : Region → α → Bool) (domain : List α)
    (selected added : List Region) :
    gain covers domain selected added + overlap covers domain selected added =
      coverage covers domain added := by
  induction domain with
  | nil => simp [gain, overlap, coverage]
  | cons x xs ih =>
    simp only [gain, overlap, coverage, List.countP_cons] at *
    cases hs : covered covers selected x <;> cases ha : covered covers added x <;>
      simp_all <;> omega

/-- Inclusion-exclusion without subtraction or a disjointness assumption. -/
theorem coverage_union_overlap (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) :
    coverage covers domain (left ++ right) + overlap covers domain left right =
      coverage covers domain left + coverage covers domain right := by
  rw [coverage_union_eq, Nat.add_assoc, gain_add_overlap]

/-- Enlarging previous coverage can only decrease the gain of a fixed added family. -/
theorem gain_antitone (covers : Region → α → Bool) (domain : List α)
    (left right added : List Region) (included : left ⊆ right) :
    gain covers domain right added ≤ gain covers domain left added := by
  apply List.countP_mono_left
  intro x _ hx
  have hp : covered covers added x = true ∧ covered covers right x = false := by
    simpa using hx
  have hl : covered covers left x = false := by
    cases he : covered covers left x with
    | false => rfl
    | true =>
      have hr := covered_mono covers left right included x he
      simp [hp.2] at hr
  simp [hp.1, hl]

/-- Diminishing marginal gain, the submodularity condition for adding one region. -/
theorem marginal_antitone (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) (included : left ⊆ right) (region : Region) :
    marginal covers domain right region ≤ marginal covers domain left region :=
  gain_antitone covers domain left right [region] included

theorem coverage_add_region (covers : Region → α → Bool) (domain : List α)
    (selected : List Region) (region : Region) :
    coverage covers domain (selected ++ [region]) =
      coverage covers domain selected + marginal covers domain selected region :=
  coverage_union_eq covers domain selected [region]

/-- Any two selections with the same region membership have the same coverage. -/
theorem coverage_same_regions (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) (same : ∀ region, region ∈ left ↔ region ∈ right) :
    coverage covers domain left = coverage covers domain right := by
  apply List.countP_congr
  intro x _
  exact ⟨covered_mono covers left right (fun _ hr => (same _).mp hr) x,
    covered_mono covers right left (fun _ hr => (same _).mpr hr) x⟩

theorem coverage_perm (covers : Region → α → Bool) (domain : List α)
    (left right : List Region) (permutation : left.Perm right) :
    coverage covers domain left = coverage covers domain right :=
  coverage_same_regions covers domain left right (fun _ => permutation.mem_iff)

theorem coverage_duplicate (covers : Region → α → Bool) (domain : List α)
    (selected : List Region) (region : Region) :
    coverage covers domain (region :: region :: selected) =
      coverage covers domain (region :: selected) := by
  apply coverage_same_regions
  intro other
  simp

end RSA.FiniteCoverage
