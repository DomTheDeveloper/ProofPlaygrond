import Std

/-!
# Exact discrete interval geometry and exclusion certificates

Intervals are half-open integer intervals [lo,hi). Reversed or zero-width
intervals are empty. Endpoint formulas are discrete and exact. No logarithmic
measure, real transcendental geometry, asymptotic coverage, or fast location
claim is encoded by these theorems.
-/

namespace CertifiedSieve.Atlas

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Contains (I : Interval) (x : Int) : Prop := I.lo ≤ x ∧ x < I.hi

def size (I : Interval) : Nat := (I.hi - I.lo).toNat

def enumerate (I : Interval) : List Int :=
  (List.range (size I)).map (fun j : Nat => I.lo + (j : Int))

def intersection (I J : Interval) : Interval :=
  ⟨max I.lo J.lo, min I.hi J.hi⟩

def hull (I J : Interval) : Interval :=
  ⟨min I.lo J.lo, max I.hi J.hi⟩

def translate (t : Int) (I : Interval) : Interval := ⟨I.lo + t, I.hi + t⟩

/-- Under increasing lower endpoints, this is the part of J not already in I. -/
def newPart (I J : Interval) : Interval := ⟨max I.hi J.lo, J.hi⟩

theorem mem_enumerate (I : Interval) (x : Int) :
    x ∈ enumerate I ↔ Contains I x := by
  simp only [enumerate, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    unfold size at hj
    unfold Contains
    omega
  · intro hx
    refine ⟨(x - I.lo).toNat, ?_, ?_⟩
    · unfold size
      unfold Contains at hx
      omega
    · unfold Contains at hx
      omega

theorem enumerate_length (I : Interval) : (enumerate I).length = size I := by
  simp [enumerate]

theorem enumerate_nodup (I : Interval) : (enumerate I).Nodup := by
  apply List.Pairwise.map (R := fun a b : Nat => a ≠ b)
  · intro a b hne heq
    apply hne
    omega
  · exact List.nodup_range

theorem reversed_empty (I : Interval) (h : I.hi ≤ I.lo) :
    ∀ x, ¬ Contains I x := by
  unfold Contains
  omega

theorem size_zero_iff (I : Interval) : size I = 0 ↔ I.hi ≤ I.lo := by
  unfold size
  omega

theorem no_members_iff_size_zero (I : Interval) :
    (∀ x, ¬ Contains I x) ↔ size I = 0 := by
  rw [size_zero_iff]
  constructor
  · intro h
    have hh := h I.lo
    unfold Contains at hh
    omega
  · exact reversed_empty I

theorem mem_intersection (I J : Interval) (x : Int) :
    Contains (intersection I J) x ↔ Contains I x ∧ Contains J x := by
  unfold Contains intersection
  simp only
  omega

theorem intersection_comm (I J : Interval) : intersection I J = intersection J I := by
  simp [intersection, Int.max_comm, Int.min_comm]

theorem intersection_idempotent (I : Interval) : intersection I I = I := by
  cases I
  simp [intersection]

theorem mem_hull_of_left (I J : Interval) (x : Int) (h : Contains I x) :
    Contains (hull I J) x := by
  unfold Contains hull at *
  simp only
  omega

theorem mem_hull_of_right (I J : Interval) (x : Int) (h : Contains J x) :
    Contains (hull I J) x := by
  unfold Contains hull at *
  simp only
  omega

theorem sorted_touching_hull_exact (I J : Interval)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) (x : Int) :
    Contains (hull I J) x ↔ Contains I x ∨ Contains J x := by
  unfold Contains hull
  simp only
  omega

/-- Nonempty intervals with increasing lower endpoints merge exactly when
    they overlap or touch. A positive gap prevents exact replacement by a hull. -/
theorem sorted_hull_exact_iff (I J : Interval)
    (_hI : I.lo < I.hi) (hJ : J.lo < J.hi) (hsorted : I.lo ≤ J.lo) :
    (∀ x, Contains (hull I J) x ↔ Contains I x ∨ Contains J x) ↔
      J.lo ≤ I.hi := by
  constructor
  · intro h
    have hh := h I.hi
    unfold Contains hull at hh
    simp only at hh
    omega
  · intro h x
    exact sorted_touching_hull_exact I J hsorted h x

theorem touching_size_identity (I J : Interval)
    (hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) :
    size (hull I J) + size (intersection I J) = size I + size J := by
  unfold size hull intersection
  simp only
  omega

theorem mem_newPart (I J : Interval) (hsorted : I.lo ≤ J.lo) (x : Int) :
    Contains (newPart I J) x ↔ Contains J x ∧ ¬ Contains I x := by
  unfold Contains newPart
  simp only
  omega

theorem newPart_disjoint (I J : Interval) (hsorted : I.lo ≤ J.lo) (x : Int) :
    ¬ (Contains I x ∧ Contains (newPart I J) x) := by
  rw [mem_newPart I J hsorted]
  rintro ⟨hI, _, hnot⟩
  exact hnot hI

theorem overlap_plus_newPart (I J : Interval)
    (_hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi) (hsorted : I.lo ≤ J.lo) :
    size (intersection I J) + size (newPart I J) = size J := by
  unfold size intersection newPart
  simp only
  omega

theorem mem_translate (I : Interval) (t x : Int) :
    Contains (translate t I) (x + t) ↔ Contains I x := by
  unfold Contains translate
  simp only
  omega

theorem size_translate (I : Interval) (t : Int) :
    size (translate t I) = size I := by
  unfold size translate
  simp only
  congr 1
  omega

theorem equal_width_intersection (lo : Int) (width gap : Nat) :
    size (intersection ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = width - gap := by
  unfold size intersection
  simp only
  omega

theorem equal_width_new_coverage (lo : Int) (width gap : Nat) :
    size (newPart ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = min width gap := by
  unfold size newPart
  simp only
  omega

theorem equal_width_hull_size (lo : Int) (width gap : Nat) :
    size (hull ⟨lo, lo + (width : Int)⟩
      ⟨lo + (gap : Int), lo + (gap : Int) + (width : Int)⟩) = width + gap := by
  unfold size hull
  simp only
  omega

/- Exclusion certificates have no connection to a particular target property
   unless that property is explicitly supplied as Good. -/
def EmptyFor (Good : Int → Prop) (I : Interval) : Prop :=
  ∀ x, Contains I x → ¬ Good x

def InUnion (regions : List Interval) (x : Int) : Prop :=
  ∃ I, I ∈ regions ∧ Contains I x

def CertifiedUnion (Good : Int → Prop) (regions : List Interval) : Prop :=
  ∀ I, I ∈ regions → EmptyFor Good I

def Covers (domain : Interval) (regions : List Interval) : Prop :=
  ∀ x, Contains domain x → InUnion regions x

theorem emptyFor_reversed (Good : Int → Prop) (I : Interval)
    (h : I.hi ≤ I.lo) : EmptyFor Good I := by
  intro x hx
  exact False.elim (reversed_empty I h x hx)

theorem emptyFor_subregion (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) (hsub : ∀ x, Contains J x → Contains I x) :
    EmptyFor Good J := by
  intro x hx
  exact hI x (hsub x hx)

theorem emptyFor_clipping_left (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) : EmptyFor Good (intersection I J) := by
  apply emptyFor_subregion Good I (intersection I J) hI
  intro x hx
  exact ((mem_intersection I J x).mp hx).1

theorem emptyFor_clipping_right (Good : Int → Prop) (I J : Interval)
    (hJ : EmptyFor Good J) : EmptyFor Good (intersection I J) := by
  apply emptyFor_subregion Good J (intersection I J) hJ
  intro x hx
  exact ((mem_intersection I J x).mp hx).2

theorem emptyFor_valid_merge (Good : Int → Prop) (I J : Interval)
    (hI : EmptyFor Good I) (hJ : EmptyFor Good J)
    (hsorted : I.lo ≤ J.lo) (htouch : J.lo ≤ I.hi) :
    EmptyFor Good (hull I J) := by
  intro x hx
  rcases (sorted_touching_hull_exact I J hsorted htouch x).mp hx with hx | hx
  · exact hI x hx
  · exact hJ x hx

theorem certified_union_excludes (Good : Int → Prop) (regions : List Interval)
    (hcert : CertifiedUnion Good regions) (x : Int) (hx : InUnion regions x) :
    ¬ Good x := by
  rcases hx with ⟨I, hI, hx⟩
  exact hcert I hI x hx

theorem certified_union_append (Good : Int → Prop) (left right : List Interval) :
    CertifiedUnion Good (left ++ right) ↔
      CertifiedUnion Good left ∧ CertifiedUnion Good right := by
  simp [CertifiedUnion, or_imp, forall_and]

theorem covered_domain_empty (Good : Int → Prop) (domain : Interval)
    (regions : List Interval) (hcert : CertifiedUnion Good regions)
    (hcover : Covers domain regions) : EmptyFor Good domain := by
  intro x hx
  exact certified_union_excludes Good regions hcert x (hcover x hx)

theorem true_point_outside_certified_union (Good : Int → Prop)
    (regions : List Interval) (hcert : CertifiedUnion Good regions)
    (x : Int) (hx : Good x) : ¬ InUnion regions x := by
  intro hmem
  exact certified_union_excludes Good regions hcert x hmem hx

/-- Merging across a gap invents coverage and may discard a valid point. -/
theorem gap_merging_counterexample :
    EmptyFor (fun x => x = 1) ⟨0, 1⟩ ∧
    EmptyFor (fun x => x = 1) ⟨2, 3⟩ ∧
    ¬ EmptyFor (fun x => x = 1) (hull ⟨0, 1⟩ ⟨2, 3⟩) := by
  constructor
  · intro x hx
    unfold Contains at hx
    simp only at hx
    omega
  · constructor
    · intro x hx
      unfold Contains at hx
      simp only at hx
      omega
    · intro h
      exact h 1 (by unfold Contains hull; decide) rfl

end CertifiedSieve.Atlas

#print axioms CertifiedSieve.Atlas.mem_enumerate
#print axioms CertifiedSieve.Atlas.enumerate_length
#print axioms CertifiedSieve.Atlas.enumerate_nodup
#print axioms CertifiedSieve.Atlas.reversed_empty
#print axioms CertifiedSieve.Atlas.size_zero_iff
#print axioms CertifiedSieve.Atlas.no_members_iff_size_zero
#print axioms CertifiedSieve.Atlas.mem_intersection
#print axioms CertifiedSieve.Atlas.intersection_comm
#print axioms CertifiedSieve.Atlas.intersection_idempotent
#print axioms CertifiedSieve.Atlas.mem_hull_of_left
#print axioms CertifiedSieve.Atlas.mem_hull_of_right
#print axioms CertifiedSieve.Atlas.sorted_touching_hull_exact
#print axioms CertifiedSieve.Atlas.sorted_hull_exact_iff
#print axioms CertifiedSieve.Atlas.touching_size_identity
#print axioms CertifiedSieve.Atlas.mem_newPart
#print axioms CertifiedSieve.Atlas.newPart_disjoint
#print axioms CertifiedSieve.Atlas.overlap_plus_newPart
#print axioms CertifiedSieve.Atlas.mem_translate
#print axioms CertifiedSieve.Atlas.size_translate
#print axioms CertifiedSieve.Atlas.equal_width_intersection
#print axioms CertifiedSieve.Atlas.equal_width_new_coverage
#print axioms CertifiedSieve.Atlas.equal_width_hull_size
#print axioms CertifiedSieve.Atlas.emptyFor_reversed
#print axioms CertifiedSieve.Atlas.emptyFor_subregion
#print axioms CertifiedSieve.Atlas.emptyFor_clipping_left
#print axioms CertifiedSieve.Atlas.emptyFor_clipping_right
#print axioms CertifiedSieve.Atlas.emptyFor_valid_merge
#print axioms CertifiedSieve.Atlas.certified_union_excludes
#print axioms CertifiedSieve.Atlas.certified_union_append
#print axioms CertifiedSieve.Atlas.covered_domain_empty
#print axioms CertifiedSieve.Atlas.true_point_outside_certified_union
#print axioms CertifiedSieve.Atlas.gap_merging_counterexample
