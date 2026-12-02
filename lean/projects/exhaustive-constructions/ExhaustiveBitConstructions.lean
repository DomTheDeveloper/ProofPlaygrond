import Std

set_option autoImplicit false

/-!
# Exhaustive bit constructions: coverage, exact minima, and bounded lookup

Byline: Dom the Developer

Model A: all unary/binary Boolean truth-table systems on exactly n variables.
The complete enumerator, normalization, exact optimal construction at every
width, and structural linear work from supplied words are proved below.
Model B: finite adaptive bit-query trees with constant factor-pair leaves.
Every semiprime below 256 is covered and worst-case online queries are optimal.

These models have explicit costs. Optimal table count and finite lookup advice
are not a proof of uniform fast N-only factorization at arbitrary widths.
-/


-- Module: ExhaustiveModel

/-!
# Exhaustive unary/binary Boolean constraint systems
Byline: Dom the Developer

Exactly n original Boolean variables; no auxiliary variables. An arbitrary
unary truth table has 4 choices and an arbitrary binary table has 16 choices.
The all-true table is absent. Cost counts nonfull tables. Scopes are unaries
in increasing order, then pairs i<j lexicographically. Binary rows are ordered
(false,false),(false,true),(true,false),(true,true).
-/

namespace ExhaustiveModel

structure Pair (n : Nat) where
  first : Fin n
  second : Fin n
  ordered : first.val < second.val
deriving DecidableEq

inductive Scope (n : Nat) where
  | unary (i : Fin n)
  | binary (pair : Pair n)
deriving DecidableEq

inductive Atom (n : Nat) where
  | unary (i : Fin n) (bit : Bool)
  | binary (pair : Pair n) (firstBit secondBit : Bool)
deriving DecidableEq

abbrev Word (n : Nat) := Fin n → Bool
abbrev System (n : Nat) := Atom n → Bool

def allPairs (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i.val < j.val then some ⟨i, j, h⟩ else none

def allScopes (n : Nat) : List (Scope n) :=
  (List.finRange n).map Scope.unary ++ (allPairs n).map Scope.binary

def allAtoms (n : Nat) : List (Atom n) :=
  ((List.finRange n).flatMap fun i => [Atom.unary i false, Atom.unary i true]) ++
    ((allPairs n).flatMap fun p =>
      [Atom.binary p false false, Atom.binary p false true,
        Atom.binary p true false, Atom.binary p true true])

theorem every_pair_listed {n : Nat} (p : Pair n) : p ∈ allPairs n := by
  apply List.mem_flatMap.mpr
  refine ⟨p.first, List.mem_finRange _, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨p.second, List.mem_finRange _, by simp [p.ordered]⟩

theorem every_scope_listed {n : Nat} (s : Scope n) : s ∈ allScopes n := by
  cases s with
  | unary i =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
  | binary p =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨p, every_pair_listed p, rfl⟩

theorem every_atom_listed {n : Nat} (a : Atom n) : a ∈ allAtoms n := by
  cases a with
  | unary i b =>
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_finRange _, by cases b <;> simp⟩
  | binary p a b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨p, every_pair_listed p, by cases a <;> cases b <;> simp⟩

def put {A : Type} [DecidableEq A] (f : A → Bool) (a : A) (b : Bool) : A → Bool :=
  fun x => if x = a then b else f x

def enumFunctions {A : Type} [DecidableEq A] : List A → List (A → Bool)
  | [] => [fun _ => false]
  | a :: rest =>
    (enumFunctions rest).map (fun f => put f a false) ++
      (enumFunctions rest).map (fun f => put f a true)

theorem enum_functions_match {A : Type} [DecidableEq A]
    (indices : List A) (target : A → Bool) :
    ∃ f : A → Bool, f ∈ enumFunctions indices ∧
      ∀ a : A, a ∈ indices → f a = target a := by
  induction indices with
  | nil => exact ⟨fun _ => false, by simp [enumFunctions], by simp⟩
  | cons a rest ih =>
    obtain ⟨f, hf, hmatch⟩ := ih
    refine ⟨put f a (target a), ?_, ?_⟩
    · cases hb : target a with
      | false =>
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨f, hf, rfl⟩
      | true =>
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨f, hf, rfl⟩
    · intro x hx
      by_cases hxa : x = a
      · simp [put, hxa]
      · have hrest : x ∈ rest := by simpa [hxa] using hx
        simpa [put, hxa] using hmatch x hrest

theorem enum_functions_complete {A : Type} [DecidableEq A]
    (indices : List A) (hcover : ∀ a : A, a ∈ indices) (target : A → Bool) :
    target ∈ enumFunctions indices := by
  obtain ⟨f, hf, hm⟩ := enum_functions_match indices target
  have he : f = target := funext (fun a => hm a (hcover a))
  simpa [he] using hf

theorem enum_functions_length {A : Type} [DecidableEq A] (indices : List A) :
    (enumFunctions indices).length = 2 ^ indices.length := by
  induction indices with
  | nil => simp [enumFunctions]
  | cons a rest ih =>
    simp only [enumFunctions, List.length_append, List.length_map,
      List.length_cons, ih, Nat.pow_succ]
    omega

def allSystems (n : Nat) : List (System n) := enumFunctions (allAtoms n)

theorem all_systems_complete {n : Nat} (S : System n) : S ∈ allSystems n :=
  enum_functions_complete (allAtoms n) every_atom_listed S

def atomScope {n : Nat} : Atom n → Scope n
  | .unary i _ => .unary i
  | .binary p _ _ => .binary p

def rowAt {n : Nat} (s : Scope n) (x : Word n) : Atom n :=
  match s with
  | .unary i => .unary i (x i)
  | .binary p => .binary p (x p.first) (x p.second)

def acceptsAt {n : Nat} (S : System n) (s : Scope n) (x : Word n) : Bool := S (rowAt s x)

def Satisfies {n : Nat} (S : System n) (x : Word n) : Prop :=
  ∀ s : Scope n, acceptsAt S s x = true

def activeAt {n : Nat} (S : System n) : Scope n → Bool
  | .unary i => !(S (.unary i false) && S (.unary i true))
  | .binary p => !(S (.binary p false false) && S (.binary p false true) &&
      S (.binary p true false) && S (.binary p true true))

def activeCount {n : Nat} (S : System n) : Nat := (allScopes n).countP (activeAt S)

def projection {n : Nat} (u v : Word n) : System n
  | .unary i b => (b == u i) || (b == v i)
  | .binary p a b =>
    ((a == u p.first) && (b == u p.second)) ||
      ((a == v p.first) && (b == v p.second))

def fromSupport {n : Nat} (u v : Word n) (support : Scope n → Bool) : System n :=
  fun atom => if support (atomScope atom) then projection u v atom else true

def normalize {n : Nat} (S : System n) (u v : Word n) : System n :=
  fromSupport u v (activeAt S)

def ExactSolutions {n : Nat} (S : System n) (u v : Word n) : Prop :=
  ∀ x : Word n, Satisfies S x ↔ x = u ∨ x = v

theorem accepts_from_support {n : Nat} (u v : Word n) (support : Scope n → Bool)
    (s : Scope n) (x : Word n) :
    acceptsAt (fromSupport u v support) s x =
      if support s then acceptsAt (projection u v) s x else true := by
  cases s <;> rfl

theorem projection_accepts_u {n : Nat} (u v : Word n) : Satisfies (projection u v) u := by
  intro s
  cases s <;> simp [acceptsAt, rowAt, projection]

theorem projection_accepts_v {n : Nat} (u v : Word n) : Satisfies (projection u v) v := by
  intro s
  cases s <;> simp [acceptsAt, rowAt, projection]

theorem support_preserves_targets {n : Nat} (u v : Word n) (support : Scope n → Bool) :
    Satisfies (fromSupport u v support) u ∧ Satisfies (fromSupport u v support) v := by
  constructor
  · intro s
    rw [accepts_from_support]
    split <;> simp [projection_accepts_u u v s]
  · intro s
    rw [accepts_from_support]
    split <;> simp [projection_accepts_v u v s]

private theorem bool_not_false : ∀ b : Bool, (!b) = false → b = true := by decide

theorem inactive_accepts {n : Nat} (S : System n) (s : Scope n) (x : Word n)
    (hinactive : activeAt S s = false) : acceptsAt S s x = true := by
  cases s with
  | unary i =>
    have hfull := bool_not_false _ hinactive
    simp only [Bool.and_eq_true] at hfull
    cases hx : x i <;> simp_all [acceptsAt, rowAt]
  | binary p =>
    have hfull := bool_not_false _ hinactive
    simp only [Bool.and_eq_true] at hfull
    cases hx : x p.first <;> cases hy : x p.second <;>
      simp_all [acceptsAt, rowAt]

theorem projection_strengthens_at {n : Nat} (S : System n) (u v : Word n)
    (hu : Satisfies S u) (hv : Satisfies S v) (s : Scope n) (x : Word n)
    (hprojection : acceptsAt (projection u v) s x = true) : acceptsAt S s x = true := by
  cases s with
  | unary i =>
    simp only [acceptsAt, rowAt, projection, Bool.or_eq_true, beq_iff_eq] at hprojection
    rcases hprojection with h | h
    · simpa [acceptsAt, rowAt, h] using hu (.unary i)
    · simpa [acceptsAt, rowAt, h] using hv (.unary i)
  | binary p =>
    simp only [acceptsAt, rowAt, projection, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hprojection
    rcases hprojection with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa [acceptsAt, rowAt, ha, hb] using hu (.binary p)
    · simpa [acceptsAt, rowAt, ha, hb] using hv (.binary p)

/-- Normalization preserves the targets and only removes other solutions. -/
theorem normalization_strengthens {n : Nat} (S : System n) (u v : Word n)
    (hu : Satisfies S u) (hv : Satisfies S v) (x : Word n)
    (hx : Satisfies (normalize S u v) x) : Satisfies S x := by
  intro s
  have hs := hx s
  change acceptsAt (fromSupport u v (activeAt S)) s x = true at hs
  rw [accepts_from_support] at hs
  cases hactive : activeAt S s with
  | false => exact inactive_accepts S s x hactive
  | true =>
    have hproj : acceptsAt (projection u v) s x = true := by simpa [hactive] using hs
    exact projection_strengthens_at S u v hu hv s x hproj

theorem normalization_preserves_exact_solutions {n : Nat}
    (S : System n) (u v : Word n) (hexact : ExactSolutions S u v) :
    ExactSolutions (normalize S u v) u v := by
  have hu := (hexact u).mpr (Or.inl rfl)
  have hv := (hexact v).mpr (Or.inr rfl)
  intro x
  constructor
  · intro hx
    exact (hexact x).mp (normalization_strengthens S u v hu hv x hx)
  · intro hx
    rcases hx with he | he
    · rw [he]
      exact (support_preserves_targets u v (activeAt S)).1
    · rw [he]
      exact (support_preserves_targets u v (activeAt S)).2

theorem normalized_inactive_stays_inactive {n : Nat}
    (S : System n) (u v : Word n) (s : Scope n) (hs : activeAt S s = false) :
    activeAt (normalize S u v) s = false := by
  cases s with
  | unary i =>
    change (!(normalize S u v (.unary i false) && normalize S u v (.unary i true))) = false
    simp [normalize, fromSupport, atomScope, hs]
  | binary p =>
    change (!(normalize S u v (.binary p false false) && normalize S u v (.binary p false true) &&
      normalize S u v (.binary p true false) && normalize S u v (.binary p true true))) = false
    simp [normalize, fromSupport, atomScope, hs]

theorem normalization_active_subset {n : Nat}
    (S : System n) (u v : Word n) (s : Scope n)
    (hs : activeAt (normalize S u v) s = true) : activeAt S s = true := by
  cases ha : activeAt S s with
  | true => rfl
  | false =>
    have hn := normalized_inactive_stays_inactive S u v s ha
    rw [hn] at hs
    cases hs

theorem normalization_cost_le {n : Nat} (S : System n) (u v : Word n) :
    activeCount (normalize S u v) ≤ activeCount S := by
  apply List.countP_mono_left
  intro s _ hs
  exact normalization_active_subset S u v s hs

def normalizedSystems {n : Nat} (u v : Word n) : List (System n) :=
  (enumFunctions (allScopes n)).map (fromSupport u v)

theorem normalization_is_enumerated {n : Nat} (S : System n) (u v : Word n) :
    normalize S u v ∈ normalizedSystems u v := by
  apply List.mem_map.mpr
  exact ⟨activeAt S, enum_functions_complete (allScopes n) every_scope_listed (activeAt S), rfl⟩

/-- Enumerating normalized supports covers optimum search over ALL tables. -/
theorem normalized_search_covers_every_exact_system {n : Nat}
    (S : System n) (u v : Word n) (hexact : ExactSolutions S u v) :
    ∃ T : System n, T ∈ normalizedSystems u v ∧
      ExactSolutions T u v ∧ activeCount T ≤ activeCount S := by
  exact ⟨normalize S u v, normalization_is_enumerated S u v,
    normalization_preserves_exact_solutions S u v hexact,
    normalization_cost_le S u v⟩

/-- Executable bit-vector supports in the documented scope order. -/
def booleanLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (booleanLists k).map (false :: ·) ++ (booleanLists k).map (true :: ·)

def allSupports (n : Nat) : List (List Bool) := booleanLists (allScopes n).length

theorem boolean_lists_complete (k : Nat) (xs : List Bool) (h : xs.length = k) :
    xs ∈ booleanLists k := by
  induction k generalizing xs with
  | zero => cases xs <;> simp_all [booleanLists]
  | succ k ih =>
    cases xs with
    | nil => simp at h
    | cons b rest =>
      have ht : rest.length = k := by simpa using h
      cases b with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨rest, ih rest ht, rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨rest, ih rest ht, rfl⟩)

theorem boolean_lists_length (k : Nat) : (booleanLists k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [booleanLists, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

def natWord (n m : Nat) : Word n := fun i => m.testBit i.val

/-- Finite executable normalized evaluator aligned with the Python masks.
The caller supplies exactly (allScopes n).length support bits. -/
def normalizedAcceptNat (n u v x : Nat) (support : List Bool) : Bool :=
  ((allScopes n).zip support).all fun sb =>
    !sb.2 || acceptsAt (projection (natWord n u) (natWord n v)) sb.1 (natWord n x)

def systemSupport {n : Nat} (S : System n) : List Bool := (allScopes n).map (activeAt S)

theorem system_support_enumerated {n : Nat} (S : System n) : systemSupport S ∈ allSupports n :=
  boolean_lists_complete _ _ (by simp [systemSupport])

theorem system_support_cost {n : Nat} (S : System n) :
    (systemSupport S).countP id = activeCount S := by
  simp [systemSupport, activeCount, List.countP_map]

theorem small_scope_lengths :
    (allScopes 1).length = 1 ∧ (allScopes 2).length = 3 ∧
    (allScopes 3).length = 6 ∧ (allScopes 4).length = 10 := by decide

theorem small_truth_bit_lengths :
    (allAtoms 1).length = 2 ∧ (allAtoms 2).length = 8 ∧
    (allAtoms 3).length = 18 ∧ (allAtoms 4).length = 32 := by decide

theorem small_scopes_nodup :
    (allScopes 1).Nodup ∧ (allScopes 2).Nodup ∧
    (allScopes 3).Nodup ∧ (allScopes 4).Nodup := by decide

def pairRow {n : Nat} (i : Fin n) : List (Pair n) :=
  (List.finRange n).filterMap fun j =>
    if h : i.val < j.val then some ⟨i, j, h⟩ else none

theorem generated_pair_coordinates {n : Nat} (i j : Fin n) (p : Pair n)
    (hp : (if h : i.val < j.val then some (⟨i, j, h⟩ : Pair n) else none) = some p) :
    p.first = i ∧ p.second = j := by
  by_cases hij : i.val < j.val
  · have he : (⟨i, j, hij⟩ : Pair n) = p := by simpa [hij] using hp
    exact ⟨(congrArg Pair.first he).symm, (congrArg Pair.second he).symm⟩
  · simp [hij] at hp

theorem pair_row_first {n : Nat} (i : Fin n) (p : Pair n) (hp : p ∈ pairRow i) :
    p.first = i := by
  obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hp
  exact (generated_pair_coordinates i j p hj).1

theorem pair_row_nodup {n : Nat} (i : Fin n) : (pairRow i).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply (List.nodup_finRange n).imp
  intro a b hab x hx y hy hxy
  have ha := (generated_pair_coordinates i a x hx).2
  have hb := (generated_pair_coordinates i b y hy).2
  exact hab (ha.symm.trans ((congrArg Pair.second hxy).trans hb))

theorem all_pairs_nodup (n : Nat) : (allPairs n).Nodup := by
  change List.Pairwise (· ≠ ·) ((List.finRange n).flatMap (pairRow (n := n)))
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => pair_row_nodup i, ?_⟩
  apply (List.nodup_finRange n).imp
  intro a b hab x hx y hy hxy
  have ha := pair_row_first a x hx
  have hb := pair_row_first b y hy
  exact hab (ha.symm.trans ((congrArg Pair.first hxy).trans hb))

/-- Every canonical scope occurs once: activeCount counts tables, not copies. -/
theorem all_scopes_nodup (n : Nat) : (allScopes n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    intro a b hab he
    exact hab (Scope.unary.inj he)
  · apply List.pairwise_map.mpr
    apply (all_pairs_nodup n).imp
    intro a b hab he
    exact hab (Scope.binary.inj he)
  · intro a ha b hb he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
    cases he

theorem all_systems_length (n : Nat) :
    (allSystems n).length = 2 ^ (allAtoms n).length := enum_functions_length _

theorem normalized_systems_length {n : Nat} (u v : Word n) :
    (normalizedSystems u v).length = 2 ^ (allScopes n).length := by
  simp [normalizedSystems, enum_functions_length]

/-- A differing-coordinate unary scope must already be absent in every
target-preserving original system, since both possible rows are accepted. -/
theorem differing_unary_inactive {n : Nat} (S : System n) (u v : Word n)
    (hu : Satisfies S u) (hv : Satisfies S v) (i : Fin n) (hi : u i ≠ v i) :
    activeAt S (.unary i) = false := by
  have h₁ := hu (.unary i)
  have h₂ := hv (.unary i)
  cases hbu : u i <;> cases hbv : v i <;>
    simp_all [activeAt, acceptsAt, rowAt]

private theorem zip_with_own_map {A B : Type} (xs : List A) (f : A → B) :
    xs.zip (xs.map f) = xs.map (fun x => (x, f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The executable numeric support evaluator agrees with the proved semantic
normalization when given the original system's active support. -/
theorem numeric_support_evaluator_correct {n : Nat} (S : System n)
    (u v x : Nat) :
    normalizedAcceptNat n u v x (systemSupport S) = true ↔
      Satisfies (normalize S (natWord n u) (natWord n v)) (natWord n x) := by
  unfold normalizedAcceptNat systemSupport
  rw [zip_with_own_map]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  constructor
  · intro h s
    have hs := h s (every_scope_listed s)
    change acceptsAt (fromSupport (natWord n u) (natWord n v) (activeAt S)) s (natWord n x) = true
    rw [accepts_from_support]
    cases ha : activeAt S s with
    | false => simp
    | true => simpa [ha] using hs
  · intro h s _
    have hs := h s
    change acceptsAt (fromSupport (natWord n u) (natWord n v) (activeAt S)) s (natWord n x) = true at hs
    rw [accepts_from_support] at hs
    cases ha : activeAt S s with
    | false => simp
    | true => simpa [ha] using hs


end ExhaustiveModel


-- Module: GeneralOptimality

/-!
# Finite connectivity, coverage, and the general table-cost bound

Byline: Dom the Developer

The central graph lemma is proved here from finite lists: if every Boolean cut
constant on the listed edges is constant on a duplicate-free vertex list,
then the vertex count is at most the edge count plus one. The proof actually
performs successive label-class merges. No graph-library cardinality theorem,
connectivity lower bound, or rank bound is assumed.

The coverage lemma similarly derives the bound from explicit lists of supports,
each containing at most two coordinates. A final interface combines these
proved counting lemmas. ModelLowerBound.lean derives its cut and coverage
premises for every exact truth-table system, and ModelUpperBound.lean supplies
the matching construction and full minimum theorem.
-/

namespace GeneralOptimality

universe u

variable {I : Type u} [DecidableEq I]

/-- Replace the entire label class of b by the current label of a. -/
def merge (labels : I → I) (a b : I) : I → I :=
  fun x => if labels x = labels b then labels a else labels x

/-- Successively identify the endpoints of every listed edge. -/
def mergeAll (labels : I → I) : List (I × I) → I → I
  | [] => labels
  | e :: rest => mergeAll (merge labels e.1 e.2) rest

/-- Existing label equalities are never broken. -/
theorem merge_preserves_equal (labels : I → I) (a b x y : I)
    (h : labels x = labels y) : merge labels a b x = merge labels a b y := by
  simp [merge, h]

theorem merge_identifies (labels : I → I) (a b : I) :
    merge labels a b a = merge labels a b b := by
  simp [merge]

theorem mergeAll_preserves_equal (labels : I → I) (edges : List (I × I))
    (x y : I) (h : labels x = labels y) :
    mergeAll labels edges x = mergeAll labels edges y := by
  induction edges generalizing labels with
  | nil => exact h
  | cons e rest ih =>
    exact ih (merge labels e.1 e.2) (merge_preserves_equal labels e.1 e.2 x y h)

/-- Every processed edge has equal final endpoint labels. -/
theorem mergeAll_identifies_edges (labels : I → I) (edges : List (I × I)) :
    ∀ e ∈ edges, mergeAll labels edges e.1 = mergeAll labels edges e.2 := by
  induction edges generalizing labels with
  | nil => simp
  | cons e rest ih =>
    intro f hf
    rcases List.mem_cons.mp hf with he | hf
    · subst f
      exact mergeAll_preserves_equal (merge labels e.1 e.2) rest e.1 e.2
        (merge_identifies labels e.1 e.2)
    · exact ih (merge labels e.1 e.2) f hf

def fixedVertices (vertices : List I) (labels : I → I) : List I :=
  vertices.filter (fun x => decide (labels x = x))

def fixedCount (vertices : List I) (labels : I → I) : Nat :=
  (fixedVertices vertices labels).length

/-- Every old fixed point survives a merge except possibly the single old
label of b. Neither idempotence nor a representative-list invariant is needed. -/
theorem fixed_subset_after_merge (vertices : List I) (labels : I → I) (a b : I) :
    fixedVertices vertices labels ⊆
      fixedVertices vertices (merge labels a b) ++ [labels b] := by
  intro x hx
  have hxv : x ∈ vertices := (List.mem_filter.mp hx).1
  have hxf : labels x = x := by simpa using (List.mem_filter.mp hx).2
  by_cases he : x = labels b
  · apply List.mem_append.mpr
    exact Or.inr (by simp [he])
  · apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_filter.mpr
    refine ⟨hxv, ?_⟩
    simp [merge, hxf, he]

/-- At most one fixed point is lost per listed edge. -/
theorem fixedCount_merge_bound (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (a b : I) :
    fixedCount vertices labels ≤ fixedCount vertices (merge labels a b) + 1 := by
  have hd : (fixedVertices vertices labels).Nodup := hnodup.filter _
  have hh := hd.length_le_of_subset (fixed_subset_after_merge vertices labels a b)
  simpa [fixedCount, List.length_append] using hh

theorem fixedCount_mergeAll_bound (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (edges : List (I × I)) :
    fixedCount vertices labels ≤ fixedCount vertices (mergeAll labels edges) + edges.length := by
  induction edges generalizing labels with
  | nil => simp [mergeAll]
  | cons e rest ih =>
    have hstep := fixedCount_merge_bound vertices hnodup labels e.1 e.2
    have hrest := ih (merge labels e.1 e.2)
    simp only [mergeAll, List.length_cons]
    omega

/-- A cut formulation of connectivity on an explicitly listed vertex set. -/
def CutConnected (vertices : List I) (edges : List (I × I)) : Prop :=
  ∀ mask : I → Bool,
    (∀ e ∈ edges, mask e.1 = mask e.2) →
      ∀ x ∈ vertices, ∀ y ∈ vertices, mask x = mask y

/-- The final merged labeling is constant on a cut-connected vertex set. -/
theorem cutConnected_final_labels_equal (vertices : List I) (edges : List (I × I))
    (hconnected : CutConnected vertices edges) (labels : I → I)
    (x : I) (hx : x ∈ vertices) (y : I) (hy : y ∈ vertices) :
    mergeAll labels edges x = mergeAll labels edges y := by
  let final := mergeAll labels edges
  let mask : I → Bool := fun z => decide (final z = final x)
  have hedge : ∀ e ∈ edges, mask e.1 = mask e.2 := by
    intro e he
    have hh := mergeAll_identifies_edges labels edges e he
    simp only [mask, final, hh]
  have hcut := hconnected mask hedge x hx y hy
  have hyx : final y = final x := by simpa [mask] using hcut.symm
  exact hyx.symm

/-- A constant labeling has at most one fixed point in a duplicate-free list. -/
theorem fixedCount_of_constant_le_one (vertices : List I) (hnodup : vertices.Nodup)
    (labels : I → I) (hconstant : ∀ x ∈ vertices, ∀ y ∈ vertices, labels x = labels y) :
    fixedCount vertices labels ≤ 1 := by
  cases vertices with
  | nil => simp [fixedCount, fixedVertices]
  | cons a rest =>
    have hd : (fixedVertices (a :: rest) labels).Nodup := hnodup.filter _
    have hsub : fixedVertices (a :: rest) labels ⊆ [labels a] := by
      intro x hx
      have hxv : x ∈ a :: rest := (List.mem_filter.mp hx).1
      have hxf : labels x = x := by simpa using (List.mem_filter.mp hx).2
      have hh := hconstant x hxv a (by simp)
      exact List.mem_singleton.mpr (hxf.symm.trans hh)
    have hh := hd.length_le_of_subset hsub
    simpa [fixedCount] using hh

/-- Fully proved finite connected-graph lower bound, with repeated edges
allowed: connecting h distinct listed vertices requires at least h-1 edges. -/
theorem connected_vertex_edge_bound (vertices : List I) (hnodup : vertices.Nodup)
    (edges : List (I × I)) (hconnected : CutConnected vertices edges) :
    vertices.length ≤ edges.length + 1 := by
  have hstart : fixedCount vertices (fun x => x) = vertices.length := by
    simp [fixedCount, fixedVertices]
  have hmerge := fixedCount_mergeAll_bound vertices hnodup (fun x => x) edges
  have hend : fixedCount vertices (mergeAll (fun x => x) edges) ≤ 1 := by
    apply fixedCount_of_constant_le_one vertices hnodup
    intro x hx y hy
    exact cutConnected_final_labels_equal vertices edges hconnected (fun x => x) x hx y hy
  rw [hstart] at hmerge
  omega

omit [DecidableEq I] in
/-- Explicit supports of at most two coordinates have total length ≤2m. -/
theorem flatten_length_le_twice (supports : List (List I))
    (hsize : ∀ support ∈ supports, support.length ≤ 2) :
    supports.flatten.length ≤ 2 * supports.length := by
  induction supports with
  | nil => simp
  | cons support rest ih =>
    have hs := hsize support (by simp)
    have hr := ih (by intro xs hxs; exact hsize xs (by simp [hxs]))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

omit [DecidableEq I] in
/-- A covered duplicate-free common-coordinate list has at most 2m members. -/
theorem covered_vertices_bound (vertices : List I) (hnodup : vertices.Nodup)
    (supports : List (List I))
    (hsize : ∀ support ∈ supports, support.length ≤ 2)
    (hcoverage : vertices ⊆ supports.flatten) :
    vertices.length ≤ 2 * supports.length := by
  exact Nat.le_trans (hnodup.length_le_of_subset hcoverage)
    (flatten_length_le_twice supports hsize)

def optimalCost (h c : Nat) : Nat := h - 1 + (c + 1) / 2

theorem cost_lower_bound_from_counts (h c dd other : Nat)
    (hconnect : h ≤ dd + 1) (hcover : c ≤ 2 * other) :
    optimalCost h c ≤ dd + other := by
  unfold optimalCost
  omega

/-- Combinatorial interface for arbitrary active-table systems. The graph and
coverage premises are explicit; both numerical lower bounds are derived here. -/
theorem pairwise_table_cost_lower_bound
    (differing common : List I) (hd : differing.Nodup) (hc : common.Nodup)
    (ddEdges : List (I × I)) (otherSupports : List (List I))
    (hconnect : CutConnected differing ddEdges)
    (hsize : ∀ support ∈ otherSupports, support.length ≤ 2)
    (hcover : common ⊆ otherSupports.flatten) :
    optimalCost differing.length common.length ≤ ddEdges.length + otherSupports.length := by
  exact cost_lower_bound_from_counts _ _ _ _
    (connected_vertex_edge_bound differing hd ddEdges hconnect)
    (covered_vertices_bound common hc otherSupports hsize hcover)

/-- Pairing c common bits uses floor(c/2) binary pins and c mod 2 unary pins. -/
theorem pair_pin_cost (c : Nat) : c / 2 + c % 2 = (c + 1) / 2 := by omega

/-- The XOR-tree-plus-paired-pins construction attains the numerical bound.
This arithmetic identity is not a replacement for construction correctness. -/
theorem tree_and_pair_pin_cost (h c : Nat) :
    (h - 1) + (c / 2 + c % 2) = optimalCost h c := by
  simp [optimalCost, pair_pin_cost]

theorem saving_over_unary_pins (h c : Nat) :
    (h - 1 + c) - optimalCost h c = c / 2 := by
  unfold optimalCost
  omega

theorem optimalCost_efficiency (h c : Nat) (hpos : 1 ≤ h) :
    (h + c) / 2 ≤ optimalCost h c ∧ optimalCost h c ≤ h + c - 1 := by
  unfold optimalCost
  omega

theorem optimalCost_no_common (h : Nat) : optimalCost h 0 = h - 1 := by
  simp [optimalCost]

theorem optimalCost_no_differing (c : Nat) : optimalCost 0 c = (c + 1) / 2 := by
  simp [optimalCost]


end GeneralOptimality


-- Module: ModelLowerBound

/-!
# Universal lower bound for active unary/binary relation tables
Byline: Dom the Developer

This file links the complete truth-table model to the proved finite graph and
coverage inequalities. Cut connectivity and common-coordinate coverage are
derived from ExactSolutions, not added as hypotheses of the final theorem.
-/

namespace ModelLowerBound
open ExhaustiveModel GeneralOptimality

def differing {n : Nat} (u v : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (u i ≠ v i))
def common {n : Nat} (u v : Word n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (u i = v i))

@[simp] theorem differing_self {n : Nat} (u : Word n) : differing u u = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  simp

@[simp] theorem common_self {n : Nat} (u : Word n) : common u u = List.finRange n := by
  apply List.filter_eq_self.mpr
  intro i hi
  simp

theorem differing_common_partition {n : Nat} (u v : Word n) :
    (differing u v).length + (common u v).length = n := by
  have hh := List.length_eq_countP_add_countP (fun i : Fin n => decide (u i ≠ v i))
    (l := List.finRange n)
  simpa [differing, common, List.countP_eq_length_filter] using hh.symm

theorem common_length_eq_width_sub_differing {n : Nat} (u v : Word n) :
    (common u v).length = n - (differing u v).length := by
  have hh := differing_common_partition u v
  omega
def scopeVars {n : Nat} : Scope n → List (Fin n)
  | .unary i => [i]
  | .binary p => [p.first, p.second]
def isDD {n : Nat} (u v : Word n) : Scope n → Bool
  | .unary _ => false
  | .binary p => decide (u p.first ≠ v p.first ∧ u p.second ≠ v p.second)
def activeScopes {n : Nat} (S : System n) : List (Scope n) :=
  (allScopes n).filter (activeAt S)
def ddScopes {n : Nat} (S : System n) (u v : Word n) : List (Scope n) :=
  (activeScopes S).filter (isDD u v)
def otherScopes {n : Nat} (S : System n) (u v : Word n) : List (Scope n) :=
  (activeScopes S).filter (fun s => !(isDD u v s))
def scopeEdge {n : Nat} : Scope n → Fin n × Fin n
  | .unary i => (i, i)
  | .binary p => (p.first, p.second)
def ddEdges {n : Nat} (S : System n) (u v : Word n) : List (Fin n × Fin n) :=
  (ddScopes S u v).map scopeEdge
def otherSupports {n : Nat} (S : System n) (u v : Word n) : List (List (Fin n)) :=
  (otherScopes S u v).map scopeVars
def splice {n : Nat} (mask : Fin n → Bool) (u v : Word n) : Word n :=
  fun i => if mask i then u i else v i

theorem splice_satisfies {n : Nat} (S : System n) (u v : Word n)
    (hu : Satisfies S u) (hv : Satisfies S v) (mask : Fin n → Bool)
    (hmask : ∀ p : Pair n, activeAt S (.binary p) = true →
      u p.first ≠ v p.first → u p.second ≠ v p.second → mask p.first = mask p.second) :
    Satisfies S (splice mask u v) := by
  intro s
  cases ha : activeAt S s with
  | false => exact inactive_accepts S s _ ha
  | true =>
    cases s with
    | unary i =>
      cases hm : mask i with
      | false => simpa [acceptsAt, rowAt, splice, hm] using hv (.unary i)
      | true => simpa [acceptsAt, rowAt, splice, hm] using hu (.unary i)
    | binary p =>
      by_cases hi : u p.first = v p.first
      · cases hm : mask p.second with
        | false => simpa [acceptsAt, rowAt, splice, hi, hm] using hv (.binary p)
        | true => simpa [acceptsAt, rowAt, splice, hi, hm] using hu (.binary p)
      · by_cases hj : u p.second = v p.second
        · cases hm : mask p.first with
          | false => simpa [acceptsAt, rowAt, splice, hj, hm] using hv (.binary p)
          | true => simpa [acceptsAt, rowAt, splice, hj, hm] using hu (.binary p)
        · have hm := hmask p ha hi hj
          cases hjm : mask p.second with
          | false => simpa [acceptsAt, rowAt, splice, hm, hjm] using hv (.binary p)
          | true => simpa [acceptsAt, rowAt, splice, hm, hjm] using hu (.binary p)

theorem dd_cut_connected {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) : CutConnected (differing u v) (ddEdges S u v) := by
  intro mask hmask i hi j hj
  have hdi : u i ≠ v i := by simpa using (List.mem_filter.mp hi).2
  have hdj : u j ≠ v j := by simpa using (List.mem_filter.mp hj).2
  have hu := (hexact u).2 (Or.inl rfl)
  have hv := (hexact v).2 (Or.inr rfl)
  have hs : Satisfies S (splice mask u v) := by
    apply splice_satisfies S u v hu hv mask
    intro p hp hpfirst hpsecond
    have hscope : Scope.binary p ∈ ddScopes S u v := by
      apply List.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · exact List.mem_filter.mpr ⟨every_scope_listed _, hp⟩
      · simp [isDD, hpfirst, hpsecond]
    exact hmask (p.first, p.second) (List.mem_map.mpr ⟨.binary p, hscope, rfl⟩)
  rcases (hexact _).1 hs with he | he
  · have hei := congrFun he i
    have hej := congrFun he j
    cases hmi : mask i <;> cases hmj : mask j <;> simp_all [splice]
  · have hei := congrFun he i
    have hej := congrFun he j
    cases hmi : mask i <;> cases hmj : mask j <;> simp_all [splice]

/-- Flipping an untouched common coordinate would create a third solution. -/
theorem common_occurs_active {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) (i : Fin n) (hcommon : u i = v i) :
    ∃ s : Scope n, activeAt S s = true ∧ i ∈ scopeVars s := by
  apply Classical.byContradiction
  intro hnone
  let flipped : Word n := fun j => if j = i then !(u j) else u j
  have hu := (hexact u).2 (Or.inl rfl)
  have hflipped : Satisfies S flipped := by
    intro s
    cases ha : activeAt S s with
    | false => exact inactive_accepts S s flipped ha
    | true =>
      have hi : i ∉ scopeVars s := by intro hm; exact hnone ⟨s, ha, hm⟩
      cases s with
      | unary j =>
        have hji : j ≠ i := by intro he; subst j; exact hi (by simp [scopeVars])
        simpa [acceptsAt, rowAt, flipped, hji] using hu (.unary j)
      | binary p =>
        have hfirst : p.first ≠ i := by
          intro he
          exact hi (by simp [scopeVars, ← he])
        have hsecond : p.second ≠ i := by
          intro he
          exact hi (by simp [scopeVars, ← he])
        simpa [acceptsAt, rowAt, flipped, hfirst, hsecond] using hu (.binary p)
  rcases (hexact flipped).1 hflipped with he | he
  · have hh := congrFun he i
    cases hb : u i <;> simp [flipped, hb] at hh
  · have hh := congrFun he i
    cases hb : u i <;> simp [flipped, ← hcommon, hb] at hh

theorem common_scope_not_dd {n : Nat} (u v : Word n) (i : Fin n)
    (hcommon : u i = v i) (s : Scope n) (hm : i ∈ scopeVars s) :
    isDD u v s = false := by
  cases s with
  | unary j => rfl
  | binary p =>
    have hwhere : i = p.first ∨ i = p.second := by simpa [scopeVars] using hm
    rcases hwhere with he | he
    · subst i
      simp [isDD, hcommon]
    · subst i
      simp [isDD, hcommon]

theorem common_covered {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) : common u v ⊆ (otherSupports S u v).flatten := by
  intro i hi
  have hcommon : u i = v i := by simpa using (List.mem_filter.mp hi).2
  obtain ⟨s, ha, hmember⟩ := common_occurs_active S u v hexact i hcommon
  have hnotdd := common_scope_not_dd u v i hcommon s hmember
  have hs : s ∈ otherScopes S u v := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_filter.mpr ⟨every_scope_listed s, ha⟩, by simp [hnotdd]⟩
  exact List.mem_flatten.mpr ⟨scopeVars s, List.mem_map.mpr ⟨s, hs, rfl⟩, hmember⟩

theorem other_support_size {n : Nat} (S : System n) (u v : Word n) :
    ∀ support ∈ otherSupports S u v, support.length ≤ 2 := by
  intro support hs
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
  cases s <;> simp [scopeVars]

theorem partition_cost {n : Nat} (S : System n) (u v : Word n) :
    (ddEdges S u v).length + (otherSupports S u v).length = activeCount S := by
  have hh := List.length_eq_countP_add_countP (isDD u v) (l := activeScopes S)
  simpa [ddEdges, otherSupports, ddScopes, otherScopes, activeCount, activeScopes,
    List.countP_eq_length_filter] using hh.symm

/-- All cut and coverage hypotheses are derived inside this final theorem. -/
theorem universal_table_lower_bound {n : Nat} (S : System n) (u v : Word n)
    (hexact : ExactSolutions S u v) :
    optimalCost (differing u v).length (common u v).length ≤ activeCount S := by
  have hd : (differing u v).Nodup := (List.nodup_finRange n).filter _
  have hc : (common u v).Nodup := (List.nodup_finRange n).filter _
  have hh := pairwise_table_cost_lower_bound (differing u v) (common u v) hd hc
    (ddEdges S u v) (otherSupports S u v) (dd_cut_connected S u v hexact)
    (other_support_size S u v) (common_covered S u v hexact)
  simpa [partition_cost] using hh

end ModelLowerBound


-- Module: ModelUpperBound

/-!
# Matching construction for the minimum active-table count
Byline: Dom the Developer

A star couples the differing coordinates. Pairs of common coordinates are
pinned by singleton binary tables, with one unary pin for an odd remainder.
The final theorem combines this construction with the universal lower bound.
-/

namespace ModelUpperBound
open ExhaustiveModel GeneralOptimality ModelLowerBound

/-- Orient a binary scope canonically. Repeated endpoints reduce to a unary. -/
def pairScope {n : Nat} (i j : Fin n) : Scope n :=
  if h : i.val < j.val then .binary ⟨i, j, h⟩
  else if h : j.val < i.val then .binary ⟨j, i, h⟩
  else .unary i

theorem pairScope_projection_iff {n : Nat} (u v x : Word n) (i j : Fin n) :
    acceptsAt (projection u v) (pairScope i j) x = true ↔
      (x i = u i ∧ x j = u j) ∨ (x i = v i ∧ x j = v j) := by
  unfold pairScope
  split
  · simp [acceptsAt, rowAt, projection]
  · split
    · simp [acceptsAt, rowAt, projection, and_comm]
    · have he : i = j := Fin.ext (by omega)
      subst j
      simp [acceptsAt, rowAt, projection]

def pairedScopes {n : Nat} : List (Fin n) → List (Scope n)
  | [] => []
  | [i] => [.unary i]
  | i :: j :: rest => pairScope i j :: pairedScopes rest

theorem pairedScopes_length {n : Nat} (indices : List (Fin n)) :
    (pairedScopes indices).length = (indices.length + 1) / 2 := by
  cases indices with
  | nil => simp [pairedScopes]
  | cons i tail =>
    cases tail with
    | nil => simp [pairedScopes]
    | cons j rest =>
      have ih := pairedScopes_length rest
      simp only [pairedScopes, List.length_cons, ih]
      omega
termination_by indices.length

theorem pairedScopes_pin_common {n : Nat} (u v x : Word n) (indices : List (Fin n))
    (hcommon : ∀ i ∈ indices, u i = v i)
    (haccept : ∀ s ∈ pairedScopes indices, acceptsAt (projection u v) s x = true) :
    ∀ i ∈ indices, x i = u i := by
  cases indices with
  | nil => simp
  | cons i tail =>
    cases tail with
    | nil =>
      have hi := haccept (.unary i) (by simp [pairedScopes])
      have hc := hcommon i (by simp)
      have hxi : x i = u i := by
        simpa [acceptsAt, rowAt, projection, ← hc] using hi
      intro j hj
      have he : j = i := by simpa using hj
      simpa [he] using hxi
    | cons j rest =>
      have hij := (pairScope_projection_iff u v x i j).1
        (haccept (pairScope i j) (by simp [pairedScopes]))
      have hci := hcommon i (by simp)
      have hcj := hcommon j (by simp)
      have hxi : x i = u i := by rcases hij with hh | hh <;> simp_all
      have hxj : x j = u j := by rcases hij with hh | hh <;> simp_all
      have ih := pairedScopes_pin_common u v x rest
        (by intro k hk; exact hcommon k (by simp [hk]))
        (by intro s hs; exact haccept s (by simp [pairedScopes, hs]))
      intro k hk
      rcases List.mem_cons.mp hk with he | hk
      · simpa [he] using hxi
      · rcases List.mem_cons.mp hk with he | hk
        · simpa [he] using hxj
        · exact ih k hk
termination_by indices.length

def listSystem {n : Nat} (u v : Word n) (scopes : List (Scope n)) : System n :=
  fromSupport u v (fun s => decide (s ∈ scopes))

theorem listSystem_on_list {n : Nat} (u v x : Word n) (scopes : List (Scope n))
    (hs : Satisfies (listSystem u v scopes) x) :
    ∀ s ∈ scopes, acceptsAt (projection u v) s x = true := by
  intro s hm
  have hh := hs s
  change acceptsAt (fromSupport u v (fun t => decide (t ∈ scopes))) s x = true at hh
  rw [accepts_from_support] at hh
  simpa [hm] using hh

theorem listSystem_cost_le {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    activeCount (listSystem u v scopes) ≤ scopes.length := by
  have hd : ((allScopes n).filter (activeAt (listSystem u v scopes))).Nodup :=
    (all_scopes_nodup n).filter _
  have hsub : (allScopes n).filter (activeAt (listSystem u v scopes)) ⊆ scopes := by
    intro s hs
    have ha := (List.mem_filter.mp hs).2
    by_cases hm : s ∈ scopes
    · exact hm
    · cases s <;> simp [listSystem, activeAt, fromSupport, atomScope, hm] at ha
  have hh := hd.length_le_of_subset hsub
  simpa [activeCount, List.countP_eq_length_filter] using hh

/-- A star on a nonempty differing list plus paired common pins is exact. -/
theorem star_pairing_exact {n : Nat} (u v : Word n) (pivot : Fin n)
    (rest : List (Fin n)) (hlist : differing u v = pivot :: rest) :
    ExactSolutions (listSystem u v
      (rest.map (pairScope pivot) ++ pairedScopes (common u v))) u v := by
  let scopes := rest.map (pairScope pivot) ++ pairedScopes (common u v)
  have hpivot : u pivot ≠ v pivot := by
    have hm : pivot ∈ differing u v := by rw [hlist]; simp
    simpa using (List.mem_filter.mp hm).2
  intro x
  constructor
  · intro hx
    have hs := listSystem_on_list u v x scopes hx
    have hcommon : ∀ i ∈ common u v, x i = u i := by
      apply pairedScopes_pin_common u v x (common u v)
      · intro i hi
        simpa using (List.mem_filter.mp hi).2
      · intro s hmem
        exact hs s (List.mem_append_right _ hmem)
    have hstar : ∀ i ∈ rest,
        (x pivot = u pivot ∧ x i = u i) ∨ (x pivot = v pivot ∧ x i = v i) := by
      intro i hi
      exact (pairScope_projection_iff u v x pivot i).1
        (hs (pairScope pivot i) (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))
    by_cases hxroot : x pivot = u pivot
    · apply Or.inl
      funext i
      by_cases hci : u i = v i
      · exact hcommon i (List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩)
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩
        rw [hlist] at hm
        rcases List.mem_cons.mp hm with he | hi
        · simpa [he] using hxroot
        · rcases hstar i hi with hh | hh
          · exact hh.2
          · exact False.elim (hpivot (hxroot.symm.trans hh.1))
    · have hxrootv : x pivot = v pivot := by
        cases ha : x pivot <;> cases hb : u pivot <;> cases hc : v pivot <;> simp_all
      apply Or.inr
      funext i
      by_cases hci : u i = v i
      · exact (hcommon i (List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩)).trans hci
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hci⟩
        rw [hlist] at hm
        rcases List.mem_cons.mp hm with he | hi
        · simpa [he] using hxrootv
        · rcases hstar i hi with hh | hh
          · exact False.elim (hxroot hh.1)
          · exact hh.2
  · intro hx
    have ht := support_preserves_targets u v (fun s => decide (s ∈ scopes))
    rcases hx with rfl | rfl
    · exact ht.1
    · exact ht.2

/-- A fully explicit finite table system attains the all-width lower bound. -/
theorem exists_optimal_system {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length := by
  cases hlist : differing u v with
  | nil =>
    apply False.elim
    apply hne
    funext i
    by_cases hi : u i = v i
    · exact hi
    · have hm : i ∈ differing u v :=
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hi⟩
      simp [hlist] at hm
  | cons pivot rest =>
    let scopes := rest.map (pairScope pivot) ++ pairedScopes (common u v)
    let S := listSystem u v scopes
    have hexact : ExactSolutions S u v := star_pairing_exact u v pivot rest hlist
    have hupper := listSystem_cost_le u v scopes
    have hlength : scopes.length = optimalCost (differing u v).length (common u v).length := by
      simp [scopes, optimalCost, hlist, pairedScopes_length]
    have hlower := universal_table_lower_bound S u v hexact
    refine ⟨S, hexact, ?_⟩
    apply Nat.le_antisymm
    · simpa [S, hlength, hlist] using hupper
    · simpa [hlist] using hlower

/-- Exact minimum, attained by a system and bounded below for every system. -/
theorem exact_minimum_active_tables {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_optimal_system u v hne
  refine ⟨S, hs, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

/-- Pairing all coordinates pins one prescribed word with ceil(n/2) tables. -/
theorem singleton_pairing_exact {n : Nat} (u : Word n) :
    ExactSolutions (listSystem u u (pairedScopes (List.finRange n))) u u := by
  intro x
  constructor
  · intro hx
    have hs := listSystem_on_list u u x (pairedScopes (List.finRange n)) hx
    have hpins := pairedScopes_pin_common u u x (List.finRange n)
      (by intro i hi; rfl) hs
    exact Or.inl (funext (fun i => hpins i (List.mem_finRange i)))
  · intro hx
    have ht := support_preserves_targets u u
      (fun s => decide (s ∈ pairedScopes (List.finRange n)))
    rcases hx with he | he
    · rw [he]; exact ht.1
    · rw [he]; exact ht.1

theorem exists_singleton_optimal_system {n : Nat} (u : Word n) :
    ∃ S : System n, ExactSolutions S u u ∧ activeCount S = (n + 1) / 2 := by
  let S := listSystem u u (pairedScopes (List.finRange n))
  have hexact : ExactSolutions S u u := singleton_pairing_exact u
  have hupper : activeCount S ≤ (n + 1) / 2 := by
    simpa [pairedScopes_length] using listSystem_cost_le u u (pairedScopes (List.finRange n))
  have hlower : (n + 1) / 2 ≤ activeCount S := by
    simpa [optimalCost] using universal_table_lower_bound S u u hexact
  exact ⟨S, hexact, Nat.le_antisymm hupper hlower⟩

/-- Nat subtraction makes optimalCost 0 c = ceil(c/2), handling equal targets. -/
theorem exists_optimal_system_including_equal {n : Nat} (u v : Word n) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length := by
  by_cases he : u = v
  · subst v
    obtain ⟨S, hs, hcost⟩ := exists_singleton_optimal_system u
    exact ⟨S, hs, by simpa [optimalCost] using hcost⟩
  · exact exists_optimal_system u v he

theorem exact_minimum_including_equal {n : Nat} (u v : Word n) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = optimalCost (differing u v).length (common u v).length ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_optimal_system_including_equal u v
  refine ⟨S, hs, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

/-- A single required word has exact minimum ceil(n/2), including width zero. -/
theorem singleton_minimum {n : Nat} (u : Word n) :
    ∃ S : System n, (∀ x : Word n, Satisfies S x ↔ x = u) ∧
      activeCount S = (n + 1) / 2 ∧
      ∀ T : System n, (∀ x : Word n, Satisfies T x ↔ x = u) →
        activeCount S ≤ activeCount T := by
  obtain ⟨S, hs, hcost⟩ := exists_singleton_optimal_system u
  refine ⟨S, ?_, hcost, ?_⟩
  · intro x
    simpa using hs x
  · intro T ht
    have htexact : ExactSolutions T u u := by intro x; simpa using ht x
    have hlower := universal_table_lower_bound T u u htexact
    rw [hcost]
    simpa [optimalCost] using hlower

/-- Width-only form: common coordinates are precisely the complement of D. -/
theorem exact_minimum_by_width {n : Nat} (u v : Word n) (hne : u ≠ v) :
    ∃ S : System n, ExactSolutions S u v ∧
      activeCount S = (differing u v).length - 1 +
        (n - (differing u v).length + 1) / 2 ∧
      ∀ T : System n, ExactSolutions T u v → activeCount S ≤ activeCount T := by
  simpa [optimalCost, common_length_eq_width_sub_differing] using
    exact_minimum_active_tables u v hne

end ModelUpperBound


-- Module: BuildWork

/-!
# Executable sparse construction and structural operation bounds

Byline: Dom the Developer

The supplied words are indexed arrays of Boolean values. A recursive scan
compares their bits once per coordinate and records an Inspect event. Recursive
star and pairing builders emit one Emit event for each output scope. These
events are produced by the actual branches of the algorithm; there is no
independently declared cost field.

The proved operation model counts bit-pair inspections and emitted constant-
arity clauses. A final pass fills the two- or four-bit truth table of every
clause. Such operations have bounded cost in a RAM model with word-sized
indices and direct access to the supplied bit arrays. This is a linear
construction bound from supplied words, not an N-only factoring bound or a
claim about bit-level Turing-machine constants.
-/

namespace BuildWork

open ExhaustiveModel GeneralOptimality ModelLowerBound ModelUpperBound

inductive Event (n : Nat) where
  | inspect (i : Fin n)
  | emit (scope : Scope n)
deriving DecidableEq

def isInspection {n : Nat} : Event n → Bool
  | .inspect _ => true
  | .emit _ => false

def isEmission {n : Nat} : Event n → Bool
  | .inspect _ => false
  | .emit _ => true

structure ScanResult (n : Nat) where
  different : List (Fin n)
  shared : List (Fin n)
  events : List (Event n)

/-- One actual bit comparison and one recorded inspection per recursive cell. -/
def scan {n : Nat} (u v : Word n) : List (Fin n) → ScanResult n
  | [] => ⟨[], [], []⟩
  | i :: rest =>
    let tail := scan u v rest
    if u i = v i then
      ⟨tail.different, i :: tail.shared, .inspect i :: tail.events⟩
    else
      ⟨i :: tail.different, tail.shared, .inspect i :: tail.events⟩

theorem scan_spec {n : Nat} (u v : Word n) (indices : List (Fin n)) :
    (scan u v indices).different = indices.filter (fun i => decide (u i ≠ v i)) ∧
    (scan u v indices).shared = indices.filter (fun i => decide (u i = v i)) ∧
    (scan u v indices).events = indices.map Event.inspect := by
  induction indices with
  | nil => simp [scan]
  | cons i rest ih =>
    by_cases hi : u i = v i <;> simp [scan, hi, ih.1, ih.2.1, ih.2.2]

structure BuildResult (n : Nat) where
  scopes : List (Scope n)
  events : List (Event n)

def emitStar {n : Nat} (pivot : Fin n) : List (Fin n) → BuildResult n
  | [] => ⟨[], []⟩
  | i :: rest =>
    let tail := emitStar pivot rest
    let scope := pairScope pivot i
    ⟨scope :: tail.scopes, .emit scope :: tail.events⟩

theorem emit_star_spec {n : Nat} (pivot : Fin n) (indices : List (Fin n)) :
    (emitStar pivot indices).scopes = indices.map (pairScope pivot) ∧
    (emitStar pivot indices).events = (indices.map (pairScope pivot)).map Event.emit := by
  induction indices with
  | nil => simp [emitStar]
  | cons i rest ih => simp [emitStar, ih.1, ih.2]

def emitPairs {n : Nat} : List (Fin n) → BuildResult n
  | [] => ⟨[], []⟩
  | [i] => ⟨[.unary i], [.emit (.unary i)]⟩
  | i :: j :: rest =>
    let tail := emitPairs rest
    let scope := pairScope i j
    ⟨scope :: tail.scopes, .emit scope :: tail.events⟩

theorem emit_pairs_spec {n : Nat} (indices : List (Fin n)) :
    (emitPairs indices).scopes = pairedScopes indices ∧
    (emitPairs indices).events = (pairedScopes indices).map Event.emit := by
  cases indices with
  | nil => simp [emitPairs, pairedScopes]
  | cons i tail =>
    cases tail with
    | nil => simp [emitPairs, pairedScopes]
    | cons j rest =>
      have ih := emit_pairs_spec rest
      simp [emitPairs, pairedScopes, ih.1, ih.2]
termination_by indices.length

/-- Complete sparse plan builder, with inspections and emissions instrumented. -/
def build {n : Nat} (u v : Word n) : BuildResult n :=
  let scanned := scan u v (List.finRange n)
  let pins := emitPairs scanned.shared
  match scanned.different with
  | [] => ⟨pins.scopes, scanned.events ++ pins.events⟩
  | pivot :: rest =>
    let star := emitStar pivot rest
    ⟨star.scopes ++ pins.scopes, scanned.events ++ star.events ++ pins.events⟩

def planScopes {n : Nat} (u v : Word n) : List (Scope n) :=
  match differing u v with
  | [] => pairedScopes (common u v)
  | pivot :: rest => rest.map (pairScope pivot) ++ pairedScopes (common u v)

theorem build_spec {n : Nat} (u v : Word n) :
    (build u v).scopes = planScopes u v ∧
    (build u v).events = (List.finRange n).map Event.inspect ++
      (planScopes u v).map Event.emit := by
  have hs := scan_spec u v (List.finRange n)
  change (scan u v (List.finRange n)).different = differing u v ∧
    (scan u v (List.finRange n)).shared = common u v ∧
    (scan u v (List.finRange n)).events = (List.finRange n).map Event.inspect at hs
  cases hd : differing u v with
  | nil =>
    simp [build, hs.1, hs.2.1, hs.2.2, hd, planScopes,
      (emit_pairs_spec (common u v)).1, (emit_pairs_spec (common u v)).2]
  | cons pivot rest =>
    simp [build, hs.1, hs.2.1, hs.2.2, hd, planScopes,
      (emit_pairs_spec (common u v)).1, (emit_pairs_spec (common u v)).2,
      (emit_star_spec pivot rest).1, (emit_star_spec pivot rest).2, List.map_append,
      List.append_assoc]

theorem plan_scope_count {n : Nat} (u v : Word n) :
    (planScopes u v).length = optimalCost (differing u v).length (common u v).length := by
  cases hd : differing u v <;> simp [planScopes, hd, optimalCost, pairedScopes_length]

theorem plan_exact {n : Nat} (u v : Word n) :
    ExactSolutions (listSystem u v (planScopes u v)) u v := by
  cases hd : differing u v with
  | nil =>
    have he : u = v := by
      funext i
      by_cases hi : u i = v i
      · exact hi
      · have hm : i ∈ differing u v :=
          List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using hi⟩
        simp [hd] at hm
    subst v
    simpa [planScopes] using singleton_pairing_exact u
  | cons pivot rest =>
    simpa [planScopes, hd] using star_pairing_exact u v pivot rest hd

def builtSystem {n : Nat} (u v : Word n) : System n :=
  listSystem u v (build u v).scopes

/-- The executable builder, rather than an unspecified existential witness,
produces an exact system attaining the universal minimum. -/
theorem built_system_exact_and_optimal {n : Nat} (u v : Word n) :
    ExactSolutions (builtSystem u v) u v ∧
    activeCount (builtSystem u v) =
      optimalCost (differing u v).length (common u v).length ∧
    ∀ T : System n, ExactSolutions T u v →
      activeCount (builtSystem u v) ≤ activeCount T := by
  have he : builtSystem u v = listSystem u v (planScopes u v) := by
    simp only [builtSystem, (build_spec u v).1]
  have hexact : ExactSolutions (builtSystem u v) u v := by rw [he]; exact plan_exact u v
  have hupper := listSystem_cost_le u v (planScopes u v)
  have hlower := universal_table_lower_bound (builtSystem u v) u v hexact
  have hcost : activeCount (builtSystem u v) =
      optimalCost (differing u v).length (common u v).length := by
    apply Nat.le_antisymm
    · rw [he]
      simpa [plan_scope_count] using hupper
    · exact hlower
  refine ⟨hexact, hcost, ?_⟩
  intro T ht
  rw [hcost]
  exact universal_table_lower_bound T u v ht

theorem emitted_scope_count {n : Nat} (u v : Word n) :
    (build u v).scopes.length =
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).1, plan_scope_count]

theorem inspection_count {n : Nat} (u v : Word n) :
    (build u v).events.countP isInspection = n := by
  rw [(build_spec u v).2]
  simp [List.countP_map, Function.comp_def, isInspection]

theorem emission_count {n : Nat} (u v : Word n) :
    (build u v).events.countP isEmission =
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).2]
  simp [List.countP_map, Function.comp_def, isEmission, plan_scope_count]

theorem event_count {n : Nat} (u v : Word n) :
    (build u v).events.length = n +
      optimalCost (differing u v).length (common u v).length := by
  rw [(build_spec u v).2]
  simp [plan_scope_count]

theorem optimal_count_le_width {n : Nat} (u v : Word n) :
    optimalCost (differing u v).length (common u v).length ≤ n := by
  have hpartition := differing_common_partition u v
  unfold optimalCost
  omega

/-- At most 2n structural work events: n inspections and at most n emissions. -/
theorem structural_work_le_twice_width {n : Nat} (u v : Word n) :
    (build u v).events.length ≤ 2 * n := by
  rw [event_count]
  have h := optimal_count_le_width u v
  omega

/-- The actual two- or four-bit truth table stored with an output scope. -/
def tableRows {n : Nat} (u v : Word n) : Scope n → List Bool
  | .unary i => [projection u v (.unary i false), projection u v (.unary i true)]
  | .binary p => [projection u v (.binary p false false), projection u v (.binary p false true),
      projection u v (.binary p true false), projection u v (.binary p true true)]

def materialize {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    List (Scope n × List Bool) := scopes.map (fun s => (s, tableRows u v s))

theorem table_rows_length_le_four {n : Nat} (u v : Word n) (s : Scope n) :
    (tableRows u v s).length ≤ 4 := by cases s <;> simp [tableRows]

theorem materialization_count {n : Nat} (u v : Word n) :
    (materialize u v (build u v).scopes).length =
      optimalCost (differing u v).length (common u v).length := by
  simp [materialize, emitted_scope_count]

/-- Including one constant-size truth-table materialization per emitted scope,
the structural accounting is at most 3n bounded-work units. -/
theorem materialized_work_le_thrice_width {n : Nat} (u v : Word n) :
    (build u v).events.length + (materialize u v (build u v).scopes).length ≤ 3 * n := by
  rw [event_count, materialization_count]
  have h := optimal_count_le_width u v
  omega

theorem table_bit_count {n : Nat} (u v : Word n) (scopes : List (Scope n)) :
    (scopes.flatMap (tableRows u v)).length ≤ 4 * scopes.length := by
  induction scopes with
  | nil => simp
  | cons s rest ih =>
    have hs := table_rows_length_le_four u v s
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem stored_table_bits_le_four_width {n : Nat} (u v : Word n) :
    ((build u v).scopes.flatMap (tableRows u v)).length ≤ 4 * n := by
  have h := table_bit_count u v (build u v).scopes
  rw [emitted_scope_count] at h
  have hc := optimal_count_le_width u v
  omega


end BuildWork


-- Module: FiniteOptimality

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-!
# Exhaustive finite optimality certificates

Byline: Dom the Developer

Every original unary/binary table is covered by ExhaustiveModel. Normalization
reduces optimality to all supports of target-projection tables. The tests below
enumerate every word and support. Cost counts active relation tables, not time
to construct a graph from N.
-/

namespace FiniteOptimality
open ExhaustiveModel

def allWords (n : Nat) : List (Word n) := enumFunctions (List.finRange n)
def allSupportFunctions (n : Nat) : List (Scope n → Bool) := enumFunctions (allScopes n)

theorem every_word_listed {n : Nat} (x : Word n) : x ∈ allWords n :=
  enum_functions_complete _ (fun _ => List.mem_finRange _) x
theorem every_support_listed {n : Nat} (s : Scope n → Bool) : s ∈ allSupportFunctions n :=
  enum_functions_complete _ every_scope_listed s

def wordEq {n : Nat} (x y : Word n) : Bool :=
  (List.finRange n).all (fun i => x i == y i)
theorem word_eq_iff {n : Nat} (x y : Word n) : wordEq x y = true ↔ x = y := by
  constructor
  · intro h
    funext i
    exact beq_iff_eq.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))
  · intro h
    subst y
    simp [wordEq]

def satisfiesB {n : Nat} (S : System n) (x : Word n) : Bool :=
  (allScopes n).all (fun s => acceptsAt S s x)
theorem satisfies_b_iff {n : Nat} (S : System n) (x : Word n) :
    satisfiesB S x = true ↔ Satisfies S x := by
  constructor
  · intro h s
    exact (List.all_eq_true.mp h) s (every_scope_listed s)
  · intro h
    exact List.all_eq_true.mpr (fun s _ => h s)

def exactB {n : Nat} (S : System n) (u v : Word n) : Bool :=
  (allWords n).all (fun x => satisfiesB S x == (wordEq x u || wordEq x v))
theorem exact_b_iff {n : Nat} (S : System n) (u v : Word n) :
    exactB S u v = true ↔ ExactSolutions S u v := by
  constructor
  · intro h x
    have he := beq_iff_eq.mp ((List.all_eq_true.mp h) x (every_word_listed x))
    rw [← satisfies_b_iff, he, Bool.or_eq_true, word_eq_iff, word_eq_iff]
  · intro h
    apply List.all_eq_true.mpr
    intro x _
    apply beq_iff_eq.mpr
    have he : (satisfiesB S x = true) ↔ (wordEq x u || wordEq x v) = true := by
      rw [satisfies_b_iff, Bool.or_eq_true, word_eq_iff, word_eq_iff]
      exact h x
    cases ha : satisfiesB S x <;> cases hb : (wordEq x u || wordEq x v) <;>
      simp_all

def selectedCount {n : Nat} (support : Scope n → Bool) : Nat :=
  (allScopes n).countP support
def lowerCheck {n : Nat} (u v : Word n) (K : Nat) : Bool :=
  (allSupportFunctions n).all (fun support =>
    decide (K ≤ selectedCount support) || !(exactB (fromSupport u v support) u v))

theorem lower_check_all_systems {n : Nat} (u v : Word n) (K : Nat)
    (hcheck : lowerCheck u v K = true) (S : System n)
    (hexact : ExactSolutions S u v) : K ≤ activeCount S := by
  have hnorm := normalization_preserves_exact_solutions S u v hexact
  have hex : exactB (fromSupport u v (activeAt S)) u v = true :=
    (exact_b_iff _ _ _).mpr hnorm
  have hrow := (List.all_eq_true.mp hcheck) (activeAt S)
    (every_support_listed (activeAt S))
  rw [hex] at hrow
  simp only [Bool.not_true, Bool.or_false] at hrow
  exact of_decide_eq_true hrow

def upperCheck {n : Nat} (u v : Word n) (K : Nat) : Bool :=
  (allSupportFunctions n).any (fun support =>
    decide (activeCount (fromSupport u v support) ≤ K) &&
      exactB (fromSupport u v support) u v)
theorem upper_check_witness {n : Nat} (u v : Word n) (K : Nat)
    (hcheck : upperCheck u v K = true) :
    ∃ S : System n, ExactSolutions S u v ∧ activeCount S ≤ K := by
  obtain ⟨support, _, hs⟩ := List.any_eq_true.mp hcheck
  have hh : decide (activeCount (fromSupport u v support) ≤ K) = true ∧
      exactB (fromSupport u v support) u v = true := by
    simpa only [Bool.and_eq_true] using hs
  exact ⟨fromSupport u v support, (exact_b_iff _ _ _).mp hh.2,
    of_decide_eq_true hh.1⟩

def OptimalCost {n : Nat} (u v : Word n) (K : Nat) : Prop :=
  (∀ S : System n, ExactSolutions S u v → K ≤ activeCount S) ∧
    ∃ S : System n, ExactSolutions S u v ∧ activeCount S = K
theorem checked_minimum {n : Nat} (u v : Word n) (K : Nat)
    (hl : lowerCheck u v K = true) (hu : upperCheck u v K = true) :
    OptimalCost u v K := by
  refine ⟨lower_check_all_systems u v K hl, ?_⟩
  obtain ⟨S, hs, hupper⟩ := upper_check_witness u v K hu
  have hlower := lower_check_all_systems u v K hl S hs
  exact ⟨S, hs, by omega⟩

def hamming {n : Nat} (u v : Word n) : Nat :=
  (List.finRange n).countP (fun i => u i != v i)
def predictedCost {n : Nat} (u v : Word n) : Nat :=
  let h := hamming u v
  h - 1 + (n - h + 1) / 2
def allPairsCheck (n : Nat) : Bool :=
  (allWords n).all (fun u => (allWords n).all (fun v =>
    wordEq u v ||
      (lowerCheck u v (predictedCost u v) && upperCheck u v (predictedCost u v))))
theorem all_pairs_check_implies_optimal (n : Nat) (hcheck : allPairsCheck n = true)
    (u v : Word n) (huv : u ≠ v) : OptimalCost u v (predictedCost u v) := by
  have hr := (List.all_eq_true.mp ((List.all_eq_true.mp hcheck) u
    (every_word_listed u))) v (every_word_listed v)
  have heq : wordEq u v = false := by
    cases h : wordEq u v
    · rfl
    · exact False.elim (huv ((word_eq_iff u v).mp h))
  have hb : lowerCheck u v (predictedCost u v) = true ∧
      upperCheck u v (predictedCost u v) = true := by simpa [heq] using hr
  exact checked_minimum u v _ hb.1 hb.2

theorem all_one_bit_pairs_checked : allPairsCheck 1 = true := by decide
theorem all_two_bit_pairs_checked : allPairsCheck 2 = true := by decide
theorem all_three_bit_pairs_checked : allPairsCheck 3 = true := by decide
theorem all_four_bit_pairs_checked : allPairsCheck 4 = true := by decide

/-- For N=15, the original input has four positions and factor words 3,5.
The cost minimum is two tables among ALL arbitrary unary/binary systems. -/
theorem factor_words_of_15_optimal :
    OptimalCost (natWord 4 3) (natWord 4 5) 2 := by
  apply checked_minimum
  · decide
  · decide

theorem every_pair_through_four_bits_optimal (n : Nat) (hn : 1 ≤ n ∧ n ≤ 4)
    (u v : Word n) (huv : u ≠ v) : OptimalCost u v (predictedCost u v) := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact all_pairs_check_implies_optimal 1 all_one_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 2 all_two_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 3 all_three_bit_pairs_checked u v huv
  · exact all_pairs_check_implies_optimal 4 all_four_bit_pairs_checked u v huv

end FiniteOptimality


-- Module: SmallLookup

/-!
# Certified small-input bit-query lookup trees

Byline: Dom the Developer

This is a separate algorithm class from constraint graphs. Runtime receives N
only, but constant leaves contain an offline factor table. Cost counts bit
queries and internal tree nodes, not table synthesis or a uniform factoring
algorithm. The universal lower bounds below quantify over every finite tree,
including adaptive queries, repeated queries, and arbitrary query indices.
-/

namespace SmallLookup

inductive Tree where
  | leaf (out : Nat × Nat)
  | query (bit : Nat) (zero one : Tree)
  deriving Repr

def eval : Tree → Nat → Nat × Nat
  | .leaf out, _ => out
  | .query bit zero one, N => if N.testBit bit then eval one N else eval zero N

def depth : Tree → Nat
  | .leaf _ => 0
  | .query _ zero one => 1 + max (depth zero) (depth one)

def nodes : Tree → Nat
  | .leaf _ => 0
  | .query _ zero one => 1 + nodes zero + nodes one

def leaves : Tree → List (Nat × Nat)
  | .leaf out => [out]
  | .query _ zero one => leaves zero ++ leaves one

def Correct (t : Tree) (samples : List (Nat × (Nat × Nat))) : Prop :=
  samples.all (fun s => decide (eval t s.1 = s.2)) = true

/-- Number of queries actually executed on this input. -/
def evalSteps : Tree → Nat → Nat
  | .leaf _, _ => 0
  | .query bit zero one, N =>
      1 + if N.testBit bit then evalSteps one N else evalSteps zero N

theorem eval_steps_le_depth (t : Tree) (N : Nat) : evalSteps t N ≤ depth t := by
  induction t with
  | leaf out => simp [evalSteps, depth]
  | query bit zero one ihz iho =>
      cases hb : N.testBit bit <;> simp [evalSteps, depth, hb] <;> omega

theorem eval_mem_leaves (t : Tree) (N : Nat) : eval t N ∈ leaves t := by
  induction t with
  | leaf out => simp [eval, leaves]
  | query bit zero one ihz iho =>
      cases hb : N.testBit bit <;> simp [eval, leaves, hb, ihz, iho]

theorem correct_outputs_subset (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hc : Correct t samples) : samples.map Prod.snd ⊆ leaves t := by
  intro out hout
  obtain ⟨sample, hsample, he⟩ := List.mem_map.mp hout
  have hv : eval t sample.1 = sample.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hc) sample hsample)
  rw [← he, ← hv]
  exact eval_mem_leaves t sample.1

theorem outputs_le_leaves (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hc : Correct t samples) (hn : (samples.map Prod.snd).Nodup) :
    samples.length ≤ (leaves t).length := by
  have h := hn.length_le_of_subset (correct_outputs_subset t samples hc)
  simpa using h

theorem leaf_count_eq_nodes_add_one (t : Tree) : (leaves t).length = nodes t + 1 := by
  induction t with
  | leaf out => rfl
  | query bit zero one ihz iho => simp [leaves, nodes, ihz, iho]; omega

theorem leaves_le_two_pow_depth (t : Tree) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | leaf out => simp [leaves, depth]
  | query bit zero one ihz iho =>
      have hz := Nat.pow_le_pow_of_le (show 1 < 2 by decide)
        (Nat.le_max_left (depth zero) (depth one))
      have ho := Nat.pow_le_pow_of_le (show 1 < 2 by decide)
        (Nat.le_max_right (depth zero) (depth one))
      have hsum : (leaves zero).length + (leaves one).length ≤
          2 * 2 ^ max (depth zero) (depth one) := by omega
      simpa [leaves, depth, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm] using hsum

/-- Every correct finite tree needs enough leaves for the distinct outputs. -/
theorem nodes_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup) :
    samples.length ≤ nodes t + 1 := by
  have h := outputs_le_leaves t samples hcorrect hnodup
  simpa [leaf_count_eq_nodes_add_one] using h

/-- If a table has more than 2^k different outputs, every correct adaptive
bit-query tree has depth greater than k. -/
theorem depth_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup)
    (k : Nat) (hcount : 2 ^ k < samples.length) : k < depth t := by
  have h1 := outputs_le_leaves t samples hcorrect hnodup
  have h2 := leaves_le_two_pow_depth t
  apply Classical.byContradiction
  intro h
  have hd : depth t ≤ k := by omega
  have hp := Nat.pow_le_pow_of_le (show 1 < 2 by decide) hd
  omega

/-- Cut off branches after k queries; reached leaves retain their outputs. -/
def truncate : Nat → Tree → Tree
  | _, .leaf out => .leaf out
  | 0, .query _ _ _ => .leaf (0, 0)
  | k + 1, .query bit zero one => .query bit (truncate k zero) (truncate k one)

theorem truncate_depth_le (k : Nat) (t : Tree) : depth (truncate k t) ≤ k := by
  induction k generalizing t with
  | zero => cases t <;> simp [truncate, depth]
  | succ k ih =>
      cases t with
      | leaf out => simp [truncate, depth]
      | query bit zero one =>
          have hz := ih zero
          have ho := ih one
          simp only [truncate, depth]
          omega

theorem truncate_preserves_eval (t : Tree) (N k : Nat)
    (hk : evalSteps t N ≤ k) : eval (truncate k t) N = eval t N := by
  induction t generalizing k with
  | leaf out => simp [truncate, eval]
  | query bit zero one ihz iho =>
      cases k with
      | zero =>
          cases hb : N.testBit bit <;> simp [evalSteps, hb] at hk
      | succ k =>
          cases hb : N.testBit bit
          · have hz : evalSteps zero N ≤ k := by simp [evalSteps, hb] at hk; omega
            simpa [truncate, eval, hb] using ihz k hz
          · have ho : evalSteps one N ≤ k := by simp [evalSteps, hb] at hk; omega
            simpa [truncate, eval, hb] using iho k ho

/-- Some promised input actually needs more than k queries, even if a
competing tree contains unreachable deep branches. -/
theorem online_query_lower_bound (t : Tree) (samples : List (Nat × (Nat × Nat)))
    (hcorrect : Correct t samples) (hnodup : (samples.map Prod.snd).Nodup)
    (k : Nat) (hcount : 2 ^ k < samples.length) :
    ∃ sample ∈ samples, k < evalSteps t sample.1 := by
  apply Classical.byContradiction
  intro hnone
  have hbounded : ∀ sample ∈ samples, evalSteps t sample.1 ≤ k := by
    intro sample hs
    have hn : ¬ k < evalSteps t sample.1 := fun h => hnone ⟨sample, hs, h⟩
    omega
  have htruncated : Correct (truncate k t) samples := by
    apply List.all_eq_true.mpr
    intro sample hs
    apply decide_eq_true
    rw [truncate_preserves_eval t sample.1 k (hbounded sample hs)]
    exact of_decide_eq_true ((List.all_eq_true.mp hcorrect) sample hs)
  have hlower := depth_lower_bound (truncate k t) samples htruncated hnodup k hcount
  have hupper := truncate_depth_le k t
  omega

end SmallLookup


-- Module: SmallLookupExamples

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
# Optimal bounded bit-query lookup examples

Byline: Dom the Developer

The runtime input is N. The trees explicitly contain an offline factor table.
These results certify finite lookup, not a uniform factoring algorithm.
The universal optimality theorems range over every finite SmallLookup.Tree.
-/

namespace SmallLookupExamples

open SmallLookup

def primeCheck (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range p).all (fun d => decide (d ≤ 1 ∨ p % d ≠ 0))

def sampleCheck (s : Nat × (Nat × Nat)) : Bool :=
  primeCheck s.2.1 && primeCheck s.2.2 &&
    decide (s.2.1 ≤ s.2.2 ∧ s.2.1 * s.2.2 = s.1)

def samples3 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3))]

def tree3 : Tree :=
  (.query 1 (.leaf (2, 2)) (.leaf (2, 3)))

theorem correct3 : Correct tree3 samples3 := by
  unfold Correct
  decide

theorem depth3 : depth tree3 = 1 := by decide
theorem nodes3 : nodes tree3 = 1 := by decide
theorem length3 : samples3.length = 2 := by decide
theorem distinctOutputs3 : (samples3.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks3 : samples3.all sampleCheck = true := by decide

theorem optimalNodes3 (t : Tree) (hc : Correct t samples3) :
    nodes tree3 ≤ nodes t := by
  have hb := nodes_lower_bound t samples3 hc distinctOutputs3
  rw [length3] at hb
  rw [nodes3]
  omega

theorem optimalDepth3 (t : Tree) (hc : Correct t samples3) :
    depth tree3 ≤ depth t := by
  have hb := depth_lower_bound t samples3 hc distinctOutputs3 0 (by decide)
  rw [depth3]
  omega


def samples4 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5))]

def tree4 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.leaf (2, 3))) (.query 2 (.leaf (2, 5)) (.leaf (2, 7)))) (.query 1 (.leaf (3, 3)) (.leaf (3, 5))))

theorem correct4 : Correct tree4 samples4 := by
  unfold Correct
  decide

theorem depth4 : depth tree4 = 3 := by decide
theorem nodes4 : nodes tree4 = 5 := by decide
theorem length4 : samples4.length = 6 := by decide
theorem distinctOutputs4 : (samples4.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks4 : samples4.all sampleCheck = true := by decide

theorem optimalNodes4 (t : Tree) (hc : Correct t samples4) :
    nodes tree4 ≤ nodes t := by
  have hb := nodes_lower_bound t samples4 hc distinctOutputs4
  rw [length4] at hb
  rw [nodes4]
  omega

theorem optimalDepth4 (t : Tree) (hc : Correct t samples4) :
    depth tree4 ≤ depth t := by
  have hb := depth_lower_bound t samples4 hc distinctOutputs4 2 (by decide)
  rw [depth4]
  omega


def samples5 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13))]

def tree5 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.query 4 (.leaf (2, 3)) (.leaf (2, 11)))) (.query 2 (.query 4 (.leaf (2, 5)) (.leaf (2, 13))) (.leaf (2, 7)))) (.query 2 (.query 4 (.leaf (3, 3)) (.leaf (5, 5))) (.query 1 (.leaf (3, 7)) (.leaf (3, 5)))))

theorem correct5 : Correct tree5 samples5 := by
  unfold Correct
  decide

theorem depth5 : depth tree5 = 4 := by decide
theorem nodes5 : nodes tree5 = 9 := by decide
theorem length5 : samples5.length = 10 := by decide
theorem distinctOutputs5 : (samples5.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks5 : samples5.all sampleCheck = true := by decide

theorem optimalNodes5 (t : Tree) (hc : Correct t samples5) :
    nodes tree5 ≤ nodes t := by
  have hb := nodes_lower_bound t samples5 hc distinctOutputs5
  rw [length5] at hb
  rw [nodes5]
  omega

theorem optimalDepth5 (t : Tree) (hc : Correct t samples5) :
    depth tree5 ≤ depth t := by
  have hb := depth_lower_bound t samples5 hc distinctOutputs5 3 (by decide)
  rw [depth5]
  omega


def samples6 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31))]

def tree6 : Tree :=
  (.query 0 (.query 3 (.query 1 (.leaf (2, 2)) (.query 5 (.query 4 (.leaf (2, 3)) (.leaf (2, 11))) (.query 2 (.leaf (2, 17)) (.leaf (2, 19))))) (.query 2 (.query 4 (.leaf (2, 5)) (.query 5 (.leaf (2, 13)) (.leaf (2, 29)))) (.query 4 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.leaf (2, 31))))) (.query 1 (.query 3 (.query 2 (.query 4 (.leaf (3, 11)) (.leaf (7, 7))) (.leaf (3, 7))) (.query 4 (.leaf (3, 3)) (.query 5 (.leaf (5, 5)) (.leaf (3, 19))))) (.query 2 (.query 4 (.leaf (5, 7)) (.leaf (3, 17))) (.query 3 (.query 4 (.leaf (3, 13)) (.leaf (5, 11))) (.leaf (3, 5))))))

theorem correct6 : Correct tree6 samples6 := by
  unfold Correct
  decide

theorem depth6 : depth tree6 = 5 := by decide
theorem nodes6 : nodes tree6 = 21 := by decide
theorem length6 : samples6.length = 22 := by decide
theorem distinctOutputs6 : (samples6.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks6 : samples6.all sampleCheck = true := by decide

theorem optimalNodes6 (t : Tree) (hc : Correct t samples6) :
    nodes tree6 ≤ nodes t := by
  have hb := nodes_lower_bound t samples6 hc distinctOutputs6
  rw [length6] at hb
  rw [nodes6]
  omega

theorem optimalDepth6 (t : Tree) (hc : Correct t samples6) :
    depth tree6 ≤ depth t := by
  have hb := depth_lower_bound t samples6 hc distinctOutputs6 4 (by decide)
  rw [depth6]
  omega


def samples7 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31)), (65, (5, 13)), (69, (3, 23)), (74, (2, 37)), (77, (7, 11)), (82, (2, 41)), (85, (5, 17)), (86, (2, 43)), (87, (3, 29)), (91, (7, 13)), (93, (3, 31)), (94, (2, 47)), (95, (5, 19)), (106, (2, 53)), (111, (3, 37)), (115, (5, 23)), (118, (2, 59)), (119, (7, 17)), (121, (11, 11)), (122, (2, 61)), (123, (3, 41))]

def tree7 : Tree :=
  (.query 0 (.query 2 (.query 4 (.query 5 (.query 6 (.leaf (2, 5)) (.leaf (2, 37))) (.query 3 (.leaf (2, 17)) (.leaf (2, 53)))) (.query 5 (.query 3 (.leaf (2, 41)) (.leaf (2, 13))) (.query 6 (.leaf (2, 29)) (.leaf (2, 61))))) (.query 3 (.query 4 (.query 1 (.leaf (2, 2)) (.query 5 (.leaf (2, 3)) (.leaf (2, 19)))) (.query 5 (.query 6 (.leaf (2, 11)) (.leaf (2, 43))) (.leaf (2, 59)))) (.query 4 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.query 5 (.leaf (2, 47)) (.leaf (2, 31)))))) (.query 1 (.query 2 (.query 3 (.query 4 (.query 5 (.leaf (5, 13)) (.leaf (3, 11))) (.leaf (7, 7))) (.query 5 (.query 4 (.leaf (3, 3)) (.leaf (5, 5))) (.query 6 (.leaf (3, 19)) (.leaf (11, 11))))) (.query 3 (.query 4 (.leaf (3, 23)) (.query 6 (.leaf (3, 7)) (.leaf (5, 17)))) (.query 4 (.leaf (7, 11)) (.leaf (3, 31))))) (.query 2 (.query 3 (.query 4 (.leaf (5, 7)) (.query 6 (.leaf (3, 17)) (.leaf (5, 23)))) (.query 5 (.leaf (7, 13)) (.leaf (3, 41)))) (.query 3 (.query 6 (.query 4 (.leaf (3, 13)) (.leaf (5, 11))) (.query 5 (.leaf (3, 29)) (.leaf (7, 17)))) (.query 4 (.query 5 (.leaf (3, 5)) (.leaf (3, 37))) (.leaf (5, 19)))))))

theorem correct7 : Correct tree7 samples7 := by
  unfold Correct
  decide

theorem depth7 : depth tree7 = 6 := by decide
theorem nodes7 : nodes tree7 = 41 := by decide
theorem length7 : samples7.length = 42 := by decide
theorem distinctOutputs7 : (samples7.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks7 : samples7.all sampleCheck = true := by decide

theorem optimalNodes7 (t : Tree) (hc : Correct t samples7) :
    nodes tree7 ≤ nodes t := by
  have hb := nodes_lower_bound t samples7 hc distinctOutputs7
  rw [length7] at hb
  rw [nodes7]
  omega

theorem optimalDepth7 (t : Tree) (hc : Correct t samples7) :
    depth tree7 ≤ depth t := by
  have hb := depth_lower_bound t samples7 hc distinctOutputs7 5 (by decide)
  rw [depth7]
  omega


def samples8 : List (Nat × (Nat × Nat)) :=
  [(4, (2, 2)), (6, (2, 3)), (9, (3, 3)), (10, (2, 5)), (14, (2, 7)), (15, (3, 5)), (21, (3, 7)), (22, (2, 11)), (25, (5, 5)), (26, (2, 13)), (33, (3, 11)), (34, (2, 17)), (35, (5, 7)), (38, (2, 19)), (39, (3, 13)), (46, (2, 23)), (49, (7, 7)), (51, (3, 17)), (55, (5, 11)), (57, (3, 19)), (58, (2, 29)), (62, (2, 31)), (65, (5, 13)), (69, (3, 23)), (74, (2, 37)), (77, (7, 11)), (82, (2, 41)), (85, (5, 17)), (86, (2, 43)), (87, (3, 29)), (91, (7, 13)), (93, (3, 31)), (94, (2, 47)), (95, (5, 19)), (106, (2, 53)), (111, (3, 37)), (115, (5, 23)), (118, (2, 59)), (119, (7, 17)), (121, (11, 11)), (122, (2, 61)), (123, (3, 41)), (129, (3, 43)), (133, (7, 19)), (134, (2, 67)), (141, (3, 47)), (142, (2, 71)), (143, (11, 13)), (145, (5, 29)), (146, (2, 73)), (155, (5, 31)), (158, (2, 79)), (159, (3, 53)), (161, (7, 23)), (166, (2, 83)), (169, (13, 13)), (177, (3, 59)), (178, (2, 89)), (183, (3, 61)), (185, (5, 37)), (187, (11, 17)), (194, (2, 97)), (201, (3, 67)), (202, (2, 101)), (203, (7, 29)), (205, (5, 41)), (206, (2, 103)), (209, (11, 19)), (213, (3, 71)), (214, (2, 107)), (215, (5, 43)), (217, (7, 31)), (218, (2, 109)), (219, (3, 73)), (221, (13, 17)), (226, (2, 113)), (235, (5, 47)), (237, (3, 79)), (247, (13, 19)), (249, (3, 83)), (253, (11, 23)), (254, (2, 127))]

def tree8 : Tree :=
  (.query 0 (.query 2 (.query 4 (.query 5 (.query 7 (.query 6 (.leaf (2, 5)) (.leaf (2, 37))) (.query 3 (.leaf (2, 97)) (.leaf (2, 101)))) (.query 3 (.query 6 (.leaf (2, 17)) (.leaf (2, 113))) (.leaf (2, 53)))) (.query 3 (.query 5 (.query 6 (.leaf (2, 73)) (.leaf (2, 41))) (.leaf (2, 89))) (.query 5 (.query 6 (.leaf (2, 13)) (.leaf (2, 109))) (.query 6 (.leaf (2, 29)) (.leaf (2, 61)))))) (.query 3 (.query 4 (.query 1 (.leaf (2, 2)) (.query 5 (.query 7 (.leaf (2, 3)) (.leaf (2, 67))) (.query 7 (.leaf (2, 19)) (.leaf (2, 83))))) (.query 5 (.query 6 (.leaf (2, 11)) (.query 7 (.leaf (2, 43)) (.leaf (2, 107)))) (.leaf (2, 59)))) (.query 4 (.query 7 (.query 5 (.leaf (2, 7)) (.leaf (2, 23))) (.query 6 (.leaf (2, 71)) (.leaf (2, 103)))) (.query 5 (.query 6 (.leaf (2, 79)) (.leaf (2, 47))) (.query 6 (.leaf (2, 31)) (.leaf (2, 127))))))) (.query 2 (.query 6 (.query 3 (.query 4 (.query 7 (.query 1 (.leaf (3, 11)) (.leaf (5, 7))) (.query 5 (.leaf (3, 43)) (.leaf (7, 23)))) (.query 7 (.query 1 (.leaf (7, 7)) (.leaf (3, 17))) (.query 5 (.leaf (5, 29)) (.leaf (3, 59))))) (.query 7 (.query 4 (.leaf (3, 3)) (.query 5 (.leaf (5, 5)) (.leaf (3, 19)))) (.query 1 (.query 4 (.leaf (13, 13)) (.leaf (5, 37))) (.query 5 (.leaf (5, 31)) (.leaf (11, 17)))))) (.query 1 (.query 3 (.query 4 (.leaf (5, 13)) (.leaf (11, 19))) (.query 5 (.query 4 (.leaf (3, 67)) (.leaf (7, 31))) (.query 7 (.leaf (11, 11)) (.leaf (3, 83))))) (.query 4 (.query 5 (.leaf (7, 29)) (.leaf (5, 47))) (.query 5 (.query 7 (.leaf (7, 13)) (.leaf (3, 73))) (.query 3 (.leaf (5, 23)) (.leaf (3, 41))))))) (.query 1 (.query 4 (.query 6 (.query 3 (.leaf (7, 19)) (.leaf (3, 47))) (.query 7 (.query 3 (.leaf (3, 23)) (.leaf (7, 11))) (.query 5 (.leaf (5, 41)) (.leaf (3, 79))))) (.query 3 (.query 6 (.leaf (3, 7)) (.query 7 (.leaf (5, 17)) (.leaf (3, 71)))) (.query 5 (.query 7 (.leaf (3, 31)) (.leaf (13, 17))) (.leaf (11, 23))))) (.query 3 (.query 6 (.query 4 (.leaf (3, 13)) (.query 7 (.leaf (5, 11)) (.leaf (3, 61)))) (.query 5 (.query 7 (.leaf (3, 29)) (.leaf (5, 43))) (.query 7 (.leaf (7, 17)) (.leaf (13, 19))))) (.query 4 (.query 5 (.query 7 (.leaf (3, 5)) (.leaf (11, 13))) (.leaf (3, 37))) (.query 6 (.leaf (3, 53)) (.leaf (5, 19))))))))

theorem correct8 : Correct tree8 samples8 := by
  unfold Correct
  decide

theorem depth8 : depth tree8 = 7 := by decide
theorem nodes8 : nodes tree8 = 81 := by decide
theorem length8 : samples8.length = 82 := by decide
theorem distinctOutputs8 : (samples8.map Prod.snd).Nodup := by decide
theorem verifiedFactorChecks8 : samples8.all sampleCheck = true := by decide

theorem optimalNodes8 (t : Tree) (hc : Correct t samples8) :
    nodes tree8 ≤ nodes t := by
  have hb := nodes_lower_bound t samples8 hc distinctOutputs8
  rw [length8] at hb
  rw [nodes8]
  omega

theorem optimalDepth8 (t : Tree) (hc : Correct t samples8) :
    depth tree8 ≤ depth t := by
  have hb := depth_lower_bound t samples8 hc distinctOutputs8 6 (by decide)
  rw [depth8]
  omega


end SmallLookupExamples


-- Module: SmallLookupCoverage

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-!
# Semantic coverage of the optimal bounded lookup tables

Byline: Dom the Developer

The finite tables are connected to the ordinary divisor definition of prime.
Coverage is proved in Lean; it is not assumed from the external generator.
The resulting lookup remains a finite precomputed table, not a uniform
efficient factoring algorithm.
-/

namespace SmallLookupCoverage

open SmallLookupExamples

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem primeCheck_iff (p : Nat) : primeCheck p = true ↔ IsPrime p := by
  constructor
  · intro h
    have hp : 2 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hall := (Bool.and_eq_true_iff.mp h).2
    refine ⟨by omega, ?_⟩
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdp : d ≤ p := Nat.le_of_dvd (by omega) hd
    by_cases he : d = p
    · exact Or.inr he
    · have hdmem : d ∈ List.range p := List.mem_range.mpr (by omega)
      have hcheck := of_decide_eq_true ((List.all_eq_true.mp hall) d hdmem)
      have hmod := Nat.mod_eq_zero_of_dvd hd
      exact Or.inl (by omega)
  · intro hp
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact decide_eq_true (by have := hp.1; omega)
    · apply List.all_eq_true.mpr
      intro d hd
      apply decide_eq_true
      have hdp : d < p := List.mem_range.mp hd
      by_cases hsmall : d ≤ 1
      · exact Or.inl hsmall
      · right
        intro hz
        rcases hp.2 d (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega

def primesBelow (B : Nat) : List Nat := (List.range B).filter primeCheck

def generatedTable (B : Nat) : List (Nat × (Nat × Nat)) :=
  (primesBelow B).flatMap fun p =>
    (((primesBelow B).filter (fun q => decide (p ≤ q ∧ p * q < B))).map
      (fun q => (p * q, (p, q))))

theorem prime_mem_below (p B : Nat) (hp : IsPrime p) (hb : p < B) :
    p ∈ primesBelow B := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr hb, (primeCheck_iff p).2 hp⟩

theorem factors_below_bound (p q B : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hb : p * q < B) : p < B ∧ q < B := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hq1 : 1 ≤ q := by have := hq.1; omega
  have hpN : p ≤ p * q := by simpa using Nat.mul_le_mul_left p hq1
  have hqN : q ≤ p * q := by simpa using Nat.mul_le_mul_right q hp1
  omega

theorem generatedTable_complete (p q B : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < B) :
    (p * q, (p, q)) ∈ generatedTable B := by
  have hbounds := factors_below_bound p q B hp hq hb
  apply List.mem_flatMap.mpr
  refine ⟨p, prime_mem_below p B hp hbounds.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨q, ?_, rfl⟩
  apply List.mem_filter.mpr
  exact ⟨prime_mem_below q B hq hbounds.2, decide_eq_true ⟨hord, hb⟩⟩

theorem sampleCheck_iff (N p q : Nat) : sampleCheck (N, (p, q)) = true ↔
    IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N := by
  simp [sampleCheck, Bool.and_eq_true, primeCheck_iff, and_assoc]

theorem samples_exact_of_checks
    (B : Nat) (samples : List (Nat × (Nat × Nat)))
    (hfactors : samples.all sampleCheck = true)
    (hbound : samples.all (fun s => decide (s.1 < B)) = true)
    (hcoverage : (generatedTable B).all (fun s => decide (s ∈ samples)) = true)
    (N p q : Nat) :
    (N, (p, q)) ∈ samples ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < B := by
  constructor
  · intro hm
    have hf := (sampleCheck_iff N p q).1 ((List.all_eq_true.mp hfactors) _ hm)
    have hb := of_decide_eq_true ((List.all_eq_true.mp hbound) _ hm)
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hb⟩
  · rintro ⟨hp, hq, hord, hprod, hB⟩
    have hg := generatedTable_complete p q B hp hq hord (by omega)
    have hm := of_decide_eq_true ((List.all_eq_true.mp hcoverage) _ hg)
    simpa [hprod] using hm

theorem bound3 : samples3.all (fun s => decide (s.1 < 2 ^ 3)) = true := by decide

theorem coverage3 :
    (generatedTable (2 ^ 3)).all (fun s => decide (s ∈ samples3)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples3_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples3 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 3 :=
  samples_exact_of_checks (2 ^ 3) samples3
    verifiedFactorChecks3 bound3 coverage3 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product3 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 3) :
    SmallLookup.eval tree3 (p * q) = (p, q) := by
  have hm := (samples3_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct3) _ hm)


theorem bound4 : samples4.all (fun s => decide (s.1 < 2 ^ 4)) = true := by decide

theorem coverage4 :
    (generatedTable (2 ^ 4)).all (fun s => decide (s ∈ samples4)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples4_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples4 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 4 :=
  samples_exact_of_checks (2 ^ 4) samples4
    verifiedFactorChecks4 bound4 coverage4 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product4 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 4) :
    SmallLookup.eval tree4 (p * q) = (p, q) := by
  have hm := (samples4_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct4) _ hm)


theorem bound5 : samples5.all (fun s => decide (s.1 < 2 ^ 5)) = true := by decide

theorem coverage5 :
    (generatedTable (2 ^ 5)).all (fun s => decide (s ∈ samples5)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples5_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples5 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 5 :=
  samples_exact_of_checks (2 ^ 5) samples5
    verifiedFactorChecks5 bound5 coverage5 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product5 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 5) :
    SmallLookup.eval tree5 (p * q) = (p, q) := by
  have hm := (samples5_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct5) _ hm)


theorem bound6 : samples6.all (fun s => decide (s.1 < 2 ^ 6)) = true := by decide

theorem coverage6 :
    (generatedTable (2 ^ 6)).all (fun s => decide (s ∈ samples6)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples6_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples6 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 6 :=
  samples_exact_of_checks (2 ^ 6) samples6
    verifiedFactorChecks6 bound6 coverage6 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product6 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 6) :
    SmallLookup.eval tree6 (p * q) = (p, q) := by
  have hm := (samples6_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct6) _ hm)


theorem bound7 : samples7.all (fun s => decide (s.1 < 2 ^ 7)) = true := by decide

theorem coverage7 :
    (generatedTable (2 ^ 7)).all (fun s => decide (s ∈ samples7)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples7_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples7 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 7 :=
  samples_exact_of_checks (2 ^ 7) samples7
    verifiedFactorChecks7 bound7 coverage7 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product7 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 7) :
    SmallLookup.eval tree7 (p * q) = (p, q) := by
  have hm := (samples7_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct7) _ hm)


theorem bound8 : samples8.all (fun s => decide (s.1 < 2 ^ 8)) = true := by decide

theorem coverage8 :
    (generatedTable (2 ^ 8)).all (fun s => decide (s ∈ samples8)) = true := by decide

/-- Exact semantic characterization of every listed entry, in both directions. -/
theorem samples8_iff (N p q : Nat) :
    (N, (p, q)) ∈ samples8 ↔
      IsPrime p ∧ IsPrime q ∧ p ≤ q ∧ p * q = N ∧ N < 2 ^ 8 :=
  samples_exact_of_checks (2 ^ 8) samples8
    verifiedFactorChecks8 bound8 coverage8 N p q

/-- The N-only lookup is correct for every prime product within this bound. -/
theorem eval_prime_product8 (p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hord : p ≤ q) (hb : p * q < 2 ^ 8) :
    SmallLookup.eval tree8 (p * q) = (p, q) := by
  have hm := (samples8_iff (p * q) p q).2 ⟨hp, hq, hord, rfl, hb⟩
  exact of_decide_eq_true ((List.all_eq_true.mp correct8) _ hm)


end SmallLookupCoverage


-- Module: MainResults

/-!
# Main statements: exhaustive coverage, all-width optimum, bounded lookup

Byline: Dom the Developer

The representation model and lookup-tree model have different costs.
No statement below claims fast uniform construction of factor-dependent labels
from N. The bounded lookup retains its precomputed factor table explicitly.
-/

namespace MainResults
open ExhaustiveModel ModelLowerBound ModelUpperBound GeneralOptimality

theorem every_construction_covered {n : Nat} (S : System n) :
    S ∈ allSystems n := all_systems_complete S

theorem hamming_eq_differing_length {n : Nat} (u v : Word n) :
    FiniteOptimality.hamming u v = (differing u v).length := by
  have he : (fun i : Fin n => u i != v i) =
      (fun i : Fin n => decide (u i ≠ v i)) := by
    funext i
    cases u i <;> cases v i <;> rfl
  simp only [FiniteOptimality.hamming, differing, List.countP_eq_length_filter, he]

theorem predicted_eq_optimal_cost {n : Nat} (u v : Word n) :
    FiniteOptimality.predictedCost u v =
      optimalCost (differing u v).length (common u v).length := by
  rw [FiniteOptimality.predictedCost, hamming_eq_differing_length,
    common_length_eq_width_sub_differing]
  rfl

/-- The finite-data pattern holds for every width, with a matching
construction and a bound over every arbitrary table system. -/
theorem optimal_pattern_all_widths {n : Nat} (u v : Word n) (hne : u ≠ v) :
    FiniteOptimality.OptimalCost u v (FiniteOptimality.predictedCost u v) := by
  rw [predicted_eq_optimal_cost]
  constructor
  · intro S hS
    exact universal_table_lower_bound S u v hS
  · exact exists_optimal_system u v hne

/-- Public output convention: larger factor first. -/
def factorsBelow256 (N : Nat) : Nat × Nat :=
  let pq := SmallLookup.eval SmallLookupExamples.tree8 N
  (pq.2, pq.1)

/-- N-only lookup covers every prime product below 256, including squares.
The offline factor constants remain part of the construction. -/
theorem factors_below_256_correct (p q : Nat)
    (hp : SmallLookupCoverage.IsPrime p) (hq : SmallLookupCoverage.IsPrime q)
    (horder : q ≤ p) (hbound : p * q < 256) :
    factorsBelow256 (p * q) = (p, q) := by
  have h := SmallLookupCoverage.eval_prime_product8 q p hq hp horder
    (by simpa [Nat.mul_comm] using hbound)
  simpa [factorsBelow256, Nat.mul_comm] using congrArg (fun pq : Nat × Nat => (pq.2, pq.1)) h

theorem example15_factors : factorsBelow256 15 = (5, 3) := by decide
theorem example249_factors : factorsBelow256 249 = (83, 3) := by decide

theorem actual_queries_bounded_3 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree3 N ≤ 1 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree3 N
  simpa [SmallLookupExamples.depth3] using h

theorem some_input_requires_1_queries_at_width_3 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples3) :
    ∃ sample ∈ SmallLookupExamples.samples3, 1 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples3 hc SmallLookupExamples.distinctOutputs3
    0 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_4 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree4 N ≤ 3 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree4 N
  simpa [SmallLookupExamples.depth4] using h

theorem some_input_requires_3_queries_at_width_4 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples4) :
    ∃ sample ∈ SmallLookupExamples.samples4, 3 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples4 hc SmallLookupExamples.distinctOutputs4
    2 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_5 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree5 N ≤ 4 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree5 N
  simpa [SmallLookupExamples.depth5] using h

theorem some_input_requires_4_queries_at_width_5 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples5) :
    ∃ sample ∈ SmallLookupExamples.samples5, 4 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples5 hc SmallLookupExamples.distinctOutputs5
    3 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_6 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree6 N ≤ 5 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree6 N
  simpa [SmallLookupExamples.depth6] using h

theorem some_input_requires_5_queries_at_width_6 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples6) :
    ∃ sample ∈ SmallLookupExamples.samples6, 5 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples6 hc SmallLookupExamples.distinctOutputs6
    4 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_7 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree7 N ≤ 6 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree7 N
  simpa [SmallLookupExamples.depth7] using h

theorem some_input_requires_6_queries_at_width_7 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples7) :
    ∃ sample ∈ SmallLookupExamples.samples7, 6 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples7 hc SmallLookupExamples.distinctOutputs7
    5 (by decide)
  exact ⟨sample, hs, by omega⟩

theorem actual_queries_bounded_8 (N : Nat) :
    SmallLookup.evalSteps SmallLookupExamples.tree8 N ≤ 7 := by
  have h := SmallLookup.eval_steps_le_depth SmallLookupExamples.tree8 N
  simpa [SmallLookupExamples.depth8] using h

theorem some_input_requires_7_queries_at_width_8 (t : SmallLookup.Tree)
    (hc : SmallLookup.Correct t SmallLookupExamples.samples8) :
    ∃ sample ∈ SmallLookupExamples.samples8, 7 ≤ SmallLookup.evalSteps t sample.1 := by
  obtain ⟨sample, hs, hcost⟩ := SmallLookup.online_query_lower_bound t
    SmallLookupExamples.samples8 hc SmallLookupExamples.distinctOutputs8
    6 (by decide)
  exact ⟨sample, hs, by omega⟩

end MainResults
