import Std

set_option autoImplicit false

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

#print axioms all_systems_complete
#print axioms normalization_preserves_exact_solutions
#print axioms normalization_cost_le
#print axioms normalized_search_covers_every_exact_system

end ExhaustiveModel
