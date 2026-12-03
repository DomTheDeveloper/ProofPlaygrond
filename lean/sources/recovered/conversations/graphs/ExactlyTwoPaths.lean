import Std

set_option autoImplicit false

/-!
# Exactly Two Unambiguous Factor Paths

Byline: Dom the Developer
Date: 2026-12-02 (America/Los_Angeles)
Toolchain: Lean 4.35.0; standard library only.

PROVED: For every pair of distinct primes p,q, the N-only divisor graph has
exactly two complete root-to-leaf paths [N,p] and [N,q], where N=p*q.
Prime squares have one distinct path. The executable exhaustive constructor
is correct, and one genuine neighbor determines the other by division.

This graph has integer-valued vertices. It is not a claim that the original
shared bit-position chain has been constructed with exactly two routes.
The final module proves a restricted impossibility for independent bit choices
on any fixed shared traversal order. It does not rule out arbitrary wiring.

UNPROVED: A fast deterministic construction or endpoint selector from N alone.
No candidate-width assumption is used.

Run: lean ExactlyTwoPaths.lean
-/



/- BEGIN BitRouteCore -/


/-!
# Prime arithmetic for the exact two-path theorem

Byline: Dom the Developer

This standard-library-only file proves existence and uniqueness of a factor
certificate, not a polynomial-time method for finding that certificate.
`IsPrime` is the usual divisor definition. Its Euclid property is proved below,
not included as an extra assumption. Prime squares are included.
-/

namespace BitRouteCore

/-- The ordinary divisor definition of a natural prime. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Semiprimes include squares of primes. -/
def IsSemiprime (N : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p * q = N

/-- Sorting removes the irrelevant symmetry `(p,q)` versus `(q,p)`. -/
def CanonicalFactors (N : Nat) (pq : Nat × Nat) : Prop :=
  IsPrime pq.1 ∧ IsPrime pq.2 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = N

theorem prime_irreducible {p : Nat} (hp : IsPrime p)
    (a b : Nat) (h : p = a * b) : a = 1 ∨ b = 1 := by
  rcases hp.2 a ⟨b, h⟩ with ha | ha
  · exact Or.inl ha
  · have he : p * 1 = p * b := by simpa [ha] using h
    exact Or.inr (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) he).symm

/-- Euclid's lemma, derived from the divisor definition using gcd. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · have hb : p ∣ Nat.gcd (p * b) (a * b) :=
      Nat.dvd_gcd ⟨b, rfl⟩ hab
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hb
    exact Or.inr hb
  · have ha := Nat.gcd_dvd_right p a
    rw [hg] at ha
    exact Or.inl ha

theorem factor_options {p q a b : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (he : p * q = a * b) : a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  have hd : p ∣ a * b := ⟨q, he.symm⟩
  have hpos : 0 < p := by have := hp.1; omega
  rcases prime_dvd_mul hp hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hq' : q = k * b :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq k b hq' with h | h
    · subst k; simp at hk; omega
    · subst b; simp at he; omega
  · have hq' : q = a * k :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [he, hk]; grind)
    rcases prime_irreducible hq a k hq' with h | h
    · exact Or.inl h
    · subst k; simp at hq'; omega

/-- Every ordered proper factor pair of a semiprime is the same pair.
Unlike a squarefree-only statement, this allows `p = q`. -/
theorem ordered_factor_unique {p q u v : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≤ q)
    (hu : 1 < u) (huv : u ≤ v) (he : p * q = u * v) :
    u = p ∧ v = q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  rcases factor_options hp hq he with h | h | h | h
  · omega
  · subst u
    exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hpp he).symm⟩
  · subst u
    have h' : q * p = q * v := by rw [Nat.mul_comm q p]; exact he
    have hh := Nat.eq_of_mul_eq_mul_left hqq h'
    omega
  · have h' : (p * q) * 1 = (p * q) * v := by simpa [h] using he
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpp hqq) h'
    omega

theorem canonical_factors_unique {N : Nat} {a b : Nat × Nat}
    (ha : CanonicalFactors N a) (hb : CanonicalFactors N b) : a = b := by
  have h := ordered_factor_unique ha.1 ha.2.1 ha.2.2.1
    hb.1.1 hb.2.2.1 (ha.2.2.2.trans hb.2.2.2.symm)
  exact Prod.ext h.1.symm h.2.symm

theorem canonical_factors_exist {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq := by
  obtain ⟨p, q, hp, hq, he⟩ := hN
  by_cases hord : p ≤ q
  · exact ⟨(p, q), hp, hq, hord, he⟩
  · exact ⟨(q, p), hq, hp, by omega, by simpa [Nat.mul_comm] using he⟩

/-- A unique certificate is an existence theorem, not an efficient selector. -/
theorem canonical_factors_exist_unique {N : Nat} (hN : IsSemiprime N) :
    ∃ pq : Nat × Nat, CanonicalFactors N pq ∧
      ∀ rs : Nat × Nat, CanonicalFactors N rs → rs = pq := by
  obtain ⟨pq, hpq⟩ := canonical_factors_exist hN
  exact ⟨pq, hpq, fun rs hrs => canonical_factors_unique hrs hpq⟩


#print axioms prime_dvd_mul
#print axioms factor_options
#print axioms canonical_factors_exist_unique

end BitRouteCore

/- END BitRouteCore -/


/- BEGIN TwoPathGraph -/


/-!
# Exactly two complete paths in the semiprime divisor graph

Byline: Dom the Developer

The graph is defined from N alone: its directed edges go from N to its proper
nontrivial divisors. Paths below are genuine finite directed walks, represented
by lists of vertices. A complete path starts at N and ends at a leaf.

For distinct primes p and q the complete paths are exactly [p*q,p] and [p*q,q].
For a prime square there is exactly one distinct path [p*p,p]. This is a
structural theorem; it makes no claim that all outgoing edges can be enumerated
in polynomial time in the bit length of N.
-/

namespace TwoPathGraph

open BitRouteCore

/-- An N-only graph predicate; neither p nor q is an argument. -/
def Edge (N u v : Nat) : Prop :=
  u = N ∧ 1 < v ∧ v < N ∧ v ∣ N

/-- The rooted component includes the root and its neighbors. Other integer
labels are not reachable from the root and play no role in this graph. -/
def RootComponent (N x : Nat) : Prop := x = N ∨ Edge N N x

/-- A leaf has no outgoing edges. -/
def Leaf (N v : Nat) : Prop := ∀ w : Nat, ¬ Edge N v w

/-- Ordinary nonempty directed walks. A singleton walk has zero edges. -/
inductive Walk (N : Nat) : List Nat → Prop where
  | singleton (v : Nat) : Walk N [v]
  | cons {u v : Nat} {tail : List Nat} :
      Edge N u v → Walk N (v :: tail) → Walk N (u :: v :: tail)

/-- A complete walk starts at the root N and ends at a graph leaf.
Isolated vertices elsewhere are not counted because the head must be N. -/
def CompletePath (N : Nat) (path : List Nat) : Prop :=
  Walk N path ∧ path.head? = some N ∧
    ∃ leaf : Nat, path.getLast? = some leaf ∧ Leaf N leaf

theorem edge_target_ne_root {N u v : Nat} (h : Edge N u v) : v ≠ N := by
  have := h.2.2.1
  omega

theorem edge_target_leaf {N u v : Nat} (h : Edge N u v) : Leaf N v := by
  intro w hw
  exact edge_target_ne_root h hw.1

/-- No walk can continue after traversing one edge. -/
theorem no_two_consecutive_edges {N u v w : Nat}
    (h₁ : Edge N u v) (h₂ : Edge N v w) : False :=
  edge_target_leaf h₁ w h₂

theorem walk_classification {N : Nat} {path : List Nat} (h : Walk N path) :
    (∃ v : Nat, path = [v]) ∨
      (∃ u v : Nat, path = [u, v] ∧ Edge N u v) := by
  cases h with
  | singleton v => exact Or.inl ⟨v, rfl⟩
  | cons h₁ htail =>
    cases htail with
    | singleton _ => exact Or.inr ⟨_, _, rfl, h₁⟩
    | cons h₂ _ => exact False.elim (no_two_consecutive_edges h₁ h₂)

/-- At most two vertices, equivalently at most one edge. -/
theorem walk_length_le_two {N : Nat} {path : List Nat} (h : Walk N path) :
    path.length ≤ 2 := by
  rcases walk_classification h with ⟨v, rfl⟩ | ⟨u, v, rfl, _⟩ <;> simp

theorem edge_gives_complete_path {N v : Nat} (h : Edge N N v) :
    CompletePath N [N, v] := by
  refine ⟨Walk.cons h (Walk.singleton v), rfl, v, ?_, edge_target_leaf h⟩
  rfl

/-- If the root is not a leaf, its complete paths have exactly one edge. -/
theorem complete_path_shape {N : Nat} {path : List Nat}
    (hroot : ¬ Leaf N N) (h : CompletePath N path) :
    ∃ v : Nat, path = [N, v] ∧ Edge N N v := by
  rcases walk_classification h.1 with ⟨v, hv⟩ | ⟨u, v, huv, he⟩
  · subst path
    have hvN : v = N := by simpa using h.2.1
    obtain ⟨leaf, hlast, hleaf⟩ := h.2.2
    have hvl : v = leaf := by simpa using hlast
    subst leaf
    subst v
    exact False.elim (hroot hleaf)
  · subst path
    have huN : u = N := by simpa using h.2.1
    subst u
    exact ⟨v, rfl, he⟩

theorem prime_factor_edges {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    Edge (p * q) (p * q) p ∧ Edge (p * q) (p * q) q := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  have hpN : p < p * q := by
    have hm := Nat.mul_lt_mul_of_pos_left hq.1 hpp
    simpa using hm
  have hqN : q < p * q := by
    have hm := Nat.mul_lt_mul_of_pos_right hp.1 hqq
    simpa using hm
  exact ⟨⟨rfl, hp.1, hpN, Nat.dvd_mul_right p q⟩,
    ⟨rfl, hq.1, hqN, Nat.dvd_mul_left q p⟩⟩

theorem semiprime_root_not_leaf {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    ¬ Leaf (p * q) (p * q) := by
  intro h
  exact h p (prime_factor_edges hp hq).1

/-- The only edges of the graph are the two factor edges, possibly equal. -/
theorem semiprime_edge_iff {p q u v : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    Edge (p * q) u v ↔ u = p * q ∧ (v = p ∨ v = q) := by
  constructor
  · rintro ⟨hu, hv1, hvN, ⟨k, hk⟩⟩
    refine ⟨hu, ?_⟩
    rcases factor_options hp hq hk with h | h | h | h
    · omega
    · exact Or.inl h
    · exact Or.inr h
    · omega
  · rintro ⟨rfl, rfl | rfl⟩
    · exact (prime_factor_edges hp hq).1
    · exact (prime_factor_edges hp hq).2

/-- The rooted component has exactly the root and the two factor values. -/
theorem semiprime_component_iff {p q x : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    RootComponent (p * q) x ↔ x = p * q ∨ x = p ∨ x = q := by
  simp [RootComponent, semiprime_edge_iff hp hq]

/-- The full root-to-leaf path classification, including prime squares. -/
theorem complete_path_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (path : List Nat) :
    CompletePath (p * q) path ↔ path = [p * q, p] ∨ path = [p * q, q] := by
  constructor
  · intro h
    obtain ⟨v, rfl, hv⟩ := complete_path_shape (semiprime_root_not_leaf hp hq) h
    rcases (semiprime_edge_iff hp hq).mp hv with ⟨_, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact edge_gives_complete_path (prime_factor_edges hp hq).1
    · exact edge_gives_complete_path (prime_factor_edges hp hq).2

theorem complete_path_length {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    {path : List Nat} (h : CompletePath (p * q) path) : path.length = 2 := by
  rcases (complete_path_iff hp hq path).mp h with rfl | rfl <;> rfl

/-- For any specified leaf there is at most one complete path to that leaf. -/
theorem unique_path_to_leaf {p q leaf : Nat} (hp : IsPrime p) (hq : IsPrime q)
    {path₁ path₂ : List Nat}
    (h₁ : CompletePath (p * q) path₁) (h₂ : CompletePath (p * q) path₂)
    (last₁ : path₁.getLast? = some leaf) (last₂ : path₂.getLast? = some leaf) :
    path₁ = path₂ := by
  obtain ⟨v₁, rfl, _⟩ := complete_path_shape (semiprime_root_not_leaf hp hq) h₁
  obtain ⟨v₂, rfl, _⟩ := complete_path_shape (semiprime_root_not_leaf hp hq) h₂
  have hv₁ : v₁ = leaf := by simpa using last₁
  have hv₂ : v₂ = leaf := by simpa using last₂
  simp [hv₁, hv₂]

/-- Every leaf reached by an edge from the root has exactly one complete path. -/
theorem reachable_leaf_has_exactly_one_path {p q leaf : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (he : Edge (p * q) (p * q) leaf) :
    ∃ path : List Nat,
      CompletePath (p * q) path ∧ path.getLast? = some leaf ∧
        ∀ other : List Nat, CompletePath (p * q) other →
          other.getLast? = some leaf → other = path := by
  have hpath := edge_gives_complete_path he
  refine ⟨[p * q, leaf], hpath, rfl, ?_⟩
  intro other hother hlast
  exact unique_path_to_leaf hp hq hother hpath hlast rfl

theorem two_factor_paths_distinct_iff (p q : Nat) :
    ([p * q, p] : List Nat) ≠ [p * q, q] ↔ p ≠ q := by
  simp

/-- Exactly two distinct complete paths, rather than two labels for one path. -/
def ExactlyTwoCompletePaths (N : Nat) : Prop :=
  ∃ path₁ path₂ : List Nat,
    path₁ ≠ path₂ ∧ CompletePath N path₁ ∧ CompletePath N path₂ ∧
      ∀ path : List Nat, CompletePath N path → path = path₁ ∨ path = path₂

/-- The desired two-path theorem holds exactly for distinct prime factors. -/
theorem exactly_two_paths_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    ExactlyTwoCompletePaths (p * q) ↔ p ≠ q := by
  constructor
  · rintro ⟨path₁, path₂, hne, h₁, h₂, _⟩ hpq
    subst q
    have he₁ : path₁ = [p * p, p] := by
      simpa using (complete_path_iff hp hp path₁).mp h₁
    have he₂ : path₂ = [p * p, p] := by
      simpa using (complete_path_iff hp hp path₂).mp h₂
    exact hne (he₁.trans he₂.symm)
  · intro hpq
    refine ⟨[p * q, p], [p * q, q],
      (two_factor_paths_distinct_iff p q).mpr hpq,
      edge_gives_complete_path (prime_factor_edges hp hq).1,
      edge_gives_complete_path (prime_factor_edges hp hq).2, ?_⟩
    intro path h
    exact (complete_path_iff hp hq path).mp h

/-- The necessary square-prime correction: one distinct path, not two. -/
theorem prime_square_one_path {p : Nat} (hp : IsPrime p) (path : List Nat) :
    CompletePath (p * p) path ↔ path = [p * p, p] := by
  simpa using complete_path_iff hp hp path

/-- Once one endpoint is known, division recovers its partner. -/
def mate (N x : Nat) : Nat := N / x

theorem mate_swaps_factors {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) :
    mate (p * q) p = q ∧ mate (p * q) q = p := by
  have hpp : 0 < p := by have := hp.1; omega
  have hqq : 0 < q := by have := hq.1; omega
  exact ⟨Nat.mul_div_cancel_left q hpp, Nat.mul_div_cancel p hqq⟩

theorem mate_is_involution_on_leaves {p q x : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hx : Edge (p * q) (p * q) x) :
    mate (p * q) (mate (p * q) x) = x := by
  have hm := mate_swaps_factors hp hq
  rcases (semiprime_edge_iff hp hq).mp hx with ⟨_, rfl | rfl⟩
  · rw [hm.1, hm.2]
  · rw [hm.2, hm.1]

/-- Every actual endpoint reconstructs N together with its quotient partner. -/
theorem endpoint_reverse_correct {N x : Nat} (hx : Edge N N x) :
    x * mate N x = N :=
  Nat.mul_div_cancel_left' hx.2.2.2

/-- A finite divisor check suffices to prove the usual unbounded prime predicate. -/
theorem prime_of_bounded_divisors (p : Nat) (hp : 1 < p)
    (h : ∀ d : Fin (p + 1), d.val ∣ p → d.val = 1 ∨ d.val = p) : IsPrime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  have hdle : d ≤ p := Nat.le_of_dvd (by omega) hd
  exact h ⟨d, by omega⟩ hd

theorem prime_two : IsPrime 2 := prime_of_bounded_divisors 2 (by decide) (by decide)
theorem prime_three : IsPrime 3 := prime_of_bounded_divisors 3 (by decide) (by decide)
theorem prime_five : IsPrime 5 := prime_of_bounded_divisors 5 (by decide) (by decide)
theorem prime_seven : IsPrime 7 := prime_of_bounded_divisors 7 (by decide) (by decide)
theorem prime_eleven : IsPrime 11 := prime_of_bounded_divisors 11 (by decide) (by decide)

theorem example_four (path : List Nat) : CompletePath 4 path ↔ path = [4, 2] := by
  exact prime_square_one_path prime_two path

theorem example_six (path : List Nat) :
    CompletePath 6 path ↔ path = [6, 2] ∨ path = [6, 3] := by
  exact complete_path_iff prime_two prime_three path

theorem example_fifteen (path : List Nat) :
    CompletePath 15 path ↔ path = [15, 3] ∨ path = [15, 5] := by
  exact complete_path_iff prime_three prime_five path

theorem example_twenty_one (path : List Nat) :
    CompletePath 21 path ↔ path = [21, 3] ∨ path = [21, 7] := by
  exact complete_path_iff prime_three prime_seven path

theorem example_seventy_seven (path : List Nat) :
    CompletePath 77 path ↔ path = [77, 7] ∨ path = [77, 11] := by
  exact complete_path_iff prime_seven prime_eleven path

theorem example_nine (path : List Nat) : CompletePath 9 path ↔ path = [9, 3] := by
  exact prime_square_one_path prime_three path

theorem fifteen_has_exactly_two_paths : ExactlyTwoCompletePaths 15 :=
  (exactly_two_paths_iff prime_three prime_five).mpr (by decide)

theorem nine_does_not_have_two_distinct_paths : ¬ ExactlyTwoCompletePaths 9 := by
  intro h
  exact (exactly_two_paths_iff prime_three prime_three).mp h rfl

#print axioms complete_path_iff
#print axioms exactly_two_paths_iff
#print axioms unique_path_to_leaf
#print axioms reachable_leaf_has_exactly_one_path
#print axioms prime_square_one_path
#print axioms mate_is_involution_on_leaves
#print axioms example_six
#print axioms example_fifteen
#print axioms example_twenty_one
#print axioms example_nine

end TwoPathGraph

/- END TwoPathGraph -/


/- BEGIN NOnlyConstruction -/


/-!
# An executable N-only construction and the direct-selection obligation

Byline: Dom the Developer

This constructor enumerates candidates. It proves that the divisor graph is
constructible from N alone; it does NOT prove a fast bit-complexity bound.
The first-neighbor selector below is a reference implementation, not a new
efficient factoring algorithm. Once one genuine neighbor is selected, the
second path is determined by integer division without a second search.
-/

namespace NOnlyConstruction
open BitRouteCore TwoPathGraph

/-- Executable exhaustive construction; no factor inputs or oracle. -/
def neighbors (N : Nat) : List Nat :=
  (List.range N).filter (fun x => decide (1 < x ∧ x ∣ N))

theorem mem_neighbors_iff (N x : Nat) : x ∈ neighbors N ↔ Edge N N x := by
  simp only [neighbors, List.mem_filter, List.mem_range, decide_eq_true_eq, Edge]
  grind

theorem neighbors_are_exactly_factors {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (x : Nat) :
    x ∈ neighbors (p * q) ↔ x = p ∨ x = q := by
  rw [mem_neighbors_iff, semiprime_edge_iff hp hq]
  simp

def completePaths (N : Nat) : List (List Nat) :=
  (neighbors N).map (fun x => [N, x])

/-- The executable list contains exactly the mathematical complete paths. -/
theorem mem_completePaths_iff {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (path : List Nat) :
    path ∈ completePaths (p * q) ↔ CompletePath (p * q) path := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    rw [← he]
    exact edge_gives_complete_path ((mem_neighbors_iff _ _).mp hx)
  · intro h
    obtain ⟨x, rfl, hx⟩ := complete_path_shape (semiprime_root_not_leaf hp hq) h
    exact List.mem_map.mpr ⟨x, (mem_neighbors_iff _ _).mpr hx, rfl⟩

/-- Deterministic reference selector, implemented by exhaustive construction. -/
def select (N : Nat) : Option Nat := (neighbors N).head?

theorem selected_is_neighbor {N x : Nat} (h : select N = some x) :
    Edge N N x := by
  apply (mem_neighbors_iff N x).mp
  cases he : neighbors N with
  | nil => simp [select, he] at h
  | cons a rest =>
      have hax : a = x := by simpa [select, he] using h
      subst x
      simp

theorem select_exists_for_semiprime {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) :
    ∃ x, select (p * q) = some x ∧ Edge (p * q) (p * q) x := by
  have hpMem : p ∈ neighbors (p * q) :=
    (neighbors_are_exactly_factors hp hq p).mpr (Or.inl rfl)
  cases he : neighbors (p * q) with
  | nil => simp [he] at hpMem
  | cons a rest =>
      have hs : select (p * q) = some a := by simp [select, he]
      exact ⟨a, hs, selected_is_neighbor hs⟩

/-- Selecting one genuine endpoint fixes the entire pair, up to order. -/
theorem selected_pair_is_exact {p q x : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (h : select (p * q) = some x) :
    (x, mate (p * q) x) = (p, q) ∨ (x, mate (p * q) x) = (q, p) := by
  have hx := selected_is_neighbor h
  have hm := mate_swaps_factors hp hq
  rcases (semiprime_edge_iff hp hq).mp hx with ⟨_, rfl | rfl⟩
  · exact Or.inl (by rw [hm.1])
  · exact Or.inr (by rw [hm.2])

/-- A direct selector's specification does not assert a time bound. -/
def DirectSelectorCorrect (choose : Nat → Nat) : Prop :=
  ∀ N, IsSemiprime N → Edge N N (choose N)

/-- Any correct selector identifies one path and determines the other by
division. No candidate-width assumption appears. -/
theorem one_selected_neighbor_determines_all_paths {p q x : Nat}
    (hp : IsPrime p) (hq : IsPrime q)
    (hx : Edge (p * q) (p * q) x) (path : List Nat) :
    CompletePath (p * q) path ↔
      path = [p * q, x] ∨ path = [p * q, mate (p * q) x] := by
  have hm := mate_swaps_factors hp hq
  rcases (semiprime_edge_iff hp hq).mp hx with ⟨_, rfl | rfl⟩
  · simpa [hm.1] using complete_path_iff hp hq path
  · simpa [hm.2] using (complete_path_iff hp hq path).trans or_comm

theorem direct_selector_outputs_all_paths {choose : Nat → Nat}
    (hchoose : DirectSelectorCorrect choose) {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (path : List Nat) :
    CompletePath (p * q) path ↔
      path = [p * q, choose (p * q)] ∨
        path = [p * q, mate (p * q) (choose (p * q))] := by
  exact one_selected_neighbor_determines_all_paths hp hq
    (hchoose (p * q) ⟨p, q, hp, hq, rfl⟩) path

/-- A total executable reference implementation. Zero is only the fallback
when no proper divisor exists; semiprime inputs never use that fallback. -/
def firstNeighbor (N : Nat) : Nat := (select N).getD 0

theorem exhaustive_selector_correct : DirectSelectorCorrect firstNeighbor := by
  intro N hN
  obtain ⟨p, q, hp, hq, rfl⟩ := hN
  obtain ⟨x, hs, hx⟩ := select_exists_for_semiprime hp hq
  simpa [firstNeighbor, hs] using hx

/-- All complete paths are produced by the reference selector and one division.
The theorem is unconditional; the implementation is exhaustive, not fast. -/
theorem exhaustive_construction_recovers_paths {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (path : List Nat) :
    CompletePath (p * q) path ↔
      path = [p * q, firstNeighbor (p * q)] ∨
        path = [p * q, mate (p * q) (firstNeighbor (p * q))] := by
  exact direct_selector_outputs_all_paths exhaustive_selector_correct hp hq path

/-- Two deterministic route selectors. The Boolean names the requested route;
all graph arithmetic uses N alone. The current builder remains exhaustive. -/
def route (N : Nat) (branch : Bool) : List Nat :=
  if branch then [N, mate N (firstNeighbor N)] else [N, firstNeighbor N]

theorem route_classification {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (path : List Nat) :
    CompletePath (p * q) path ↔
      path = route (p * q) false ∨ path = route (p * q) true := by
  simpa [route] using exhaustive_construction_recovers_paths hp hq path

theorem route_is_complete {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (branch : Bool) : CompletePath (p * q) (route (p * q) branch) := by
  cases branch with
  | false => exact (route_classification hp hq _).mpr (Or.inl rfl)
  | true => exact (route_classification hp hq _).mpr (Or.inr rfl)

theorem routes_distinct {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    route (p * q) false ≠ route (p * q) true := by
  have hx := exhaustive_selector_correct (p * q) ⟨p, q, hp, hq, rfl⟩
  have hm := mate_swaps_factors hp hq
  have hne : firstNeighbor (p * q) ≠ mate (p * q) (firstNeighbor (p * q)) := by
    rcases (semiprime_edge_iff hp hq).mp hx with ⟨_, h | h⟩
    · rw [h, hm.1]
      exact hpq
    · rw [h, hm.2]
      exact Ne.symm hpq
  simpa [route] using hne

/-- Explicit kernel-checked construction for the two-bit prime operands. -/
theorem construct_four : completePaths 4 = [[4, 2]] := by decide
theorem construct_six : completePaths 6 = [[6, 2], [6, 3]] := by decide
theorem construct_nine : completePaths 9 = [[9, 3]] := by decide
theorem construct_fifteen : completePaths 15 = [[15, 3], [15, 5]] := by decide
theorem construct_seventy_seven : completePaths 77 = [[77, 7], [77, 11]] := by decide

#print axioms mem_completePaths_iff
#print axioms select_exists_for_semiprime
#print axioms selected_pair_is_exact
#print axioms direct_selector_outputs_all_paths
#print axioms exhaustive_construction_recovers_paths
#print axioms route_classification
#print axioms routes_distinct
#print axioms construct_six
#print axioms construct_seventy_seven

end NOnlyConstruction

/- END NOnlyConstruction -/


/- BEGIN MemorylessRoutes -/


/-!
# One shared bit-position vertex and history-independent edge choices

Byline: Dom the Developer

This model has a fixed traversal sequence of bit positions. The labels allowed
at a position depend only on that position, not on earlier choices. A route is
allowed precisely when all its individual choices are allowed. There is no
additional global arithmetic acceptance predicate in this model.

The results below are about this strict local model, not arbitrary graphs,
graphs with auxiliary state, or graphs with a global acceptance test.
-/

namespace MemorylessRoutes

/-- All outgoing labels permitted at a position are available to every history. -/
def LocallyAllowed {I : Type} (allow : I → Bool → Prop) (word : I → Bool) : Prop :=
  ∀ i, allow i (word i)

/-- Each bit of w is selected from the corresponding bit of u or v. -/
def CoordinatewiseChoice {I : Type} (w u v : I → Bool) : Prop :=
  ∀ i, w i = u i ∨ w i = v i

/-- A local chain accepts every coordinatewise splice of two allowed words. -/
theorem coordinatewise_splice_allowed {I : Type}
    (allow : I → Bool → Prop) (u v w : I → Bool)
    (hu : LocallyAllowed allow u) (hv : LocallyAllowed allow v)
    (hw : CoordinatewiseChoice w u v) : LocallyAllowed allow w := by
  intro i
  rcases hw i with he | he
  · rw [he]
    exact hu i
  · rw [he]
    exact hv i

/-- An explicit splice chooses a complete set of coordinates from either word. -/
def splice {I : Type} (chooseFirst : I → Bool) (u v : I → Bool) : I → Bool :=
  fun i => if chooseFirst i then u i else v i

theorem every_splice_allowed {I : Type}
    (allow : I → Bool → Prop) (u v : I → Bool)
    (hu : LocallyAllowed allow u) (hv : LocallyAllowed allow v)
    (chooseFirst : I → Bool) :
    LocallyAllowed allow (splice chooseFirst u v) := by
  apply coordinatewise_splice_allowed allow u v _ hu hv
  intro i
  cases h : chooseFirst i <;> simp [splice, h]

/-- If two allowed words differ at two positions, a third allowed word exists. -/
theorem third_word_exists {I : Type} [DecidableEq I]
    (allow : I → Bool → Prop) (u v : I → Bool)
    (hu : LocallyAllowed allow u) (hv : LocallyAllowed allow v)
    (i j : I) (hij : i ≠ j) (hi : u i ≠ v i) (hj : u j ≠ v j) :
    ∃ w : I → Bool, LocallyAllowed allow w ∧ w ≠ u ∧ w ≠ v := by
  let w : I → Bool := fun k => if k = i then v k else u k
  have hwi : w i = v i := by simp [w]
  have hwj : w j = u j := by simp [w, Ne.symm hij]
  refine ⟨w, ?_, ?_, ?_⟩
  · apply coordinatewise_splice_allowed allow u v w hu hv
    intro k
    by_cases hk : k = i <;> simp [w, hk]
  · intro he
    have h := congrFun he i
    rw [hwi] at h
    exact hi h.symm
  · intro he
    have h := congrFun he j
    rw [hwj] at h
    exact hj h

/-- "Exactly u and v" means all local routes, not just globally accepted ones. -/
def ExactlyTheseTwo {I : Type}
    (allow : I → Bool → Prop) (u v : I → Bool) : Prop :=
  u ≠ v ∧ ∀ w : I → Bool, LocallyAllowed allow w ↔ w = u ∨ w = v

theorem cannot_have_exactly_two_differing_twice {I : Type} [DecidableEq I]
    (allow : I → Bool → Prop) (u v : I → Bool)
    (i j : I) (hij : i ≠ j) (hi : u i ≠ v i) (hj : u j ≠ v j) :
    ¬ ExactlyTheseTwo allow u v := by
  intro hex
  have hu : LocallyAllowed allow u := (hex.2 u).2 (Or.inl rfl)
  have hv : LocallyAllowed allow v := (hex.2 v).2 (Or.inr rfl)
  obtain ⟨w, hw, hwu, hwv⟩ := third_word_exists allow u v hu hv i j hij hi hj
  rcases (hex.2 w).1 hw with he | he
  · exact hwu he
  · exact hwv he

/-- Reordering bit positions preserves local acceptance. -/
theorem allowed_reindex {I J : Type}
    (allow : I → Bool → Prop) (word : I → Bool) (order : J → I)
    (h : LocallyAllowed allow word) :
    LocallyAllowed (fun j b => allow (order j) b) (fun j => word (order j)) := by
  intro j
  exact h (order j)

/-- For any fixed traversal order with a right inverse, the two-coordinate
obstruction persists. This includes every permutation of the bit positions. -/
theorem no_fixed_order_avoids_splicing {I : Type} [DecidableEq I]
    (allow : I → Bool → Prop) (u v : I → Bool)
    (order inverse : I → I) (hinv : ∀ k, order (inverse k) = k)
    (i j : I) (hij : i ≠ j) (hi : u i ≠ v i) (hj : u j ≠ v j) :
    ¬ ExactlyTheseTwo (fun k b => allow (order k) b)
      (fun k => u (order k)) (fun k => v (order k)) := by
  apply cannot_have_exactly_two_differing_twice _ _ _ (inverse i) (inverse j)
  · intro he
    have he' := congrArg order he
    rw [hinv i, hinv j] at he'
    exact hij he'
  · simpa [hinv] using hi
  · simpa [hinv] using hj

/-- Seven padded bits, the input width of N = 77. -/
def word77 (n : Nat) : Fin 7 → Bool := fun i => n.testBit i.val

theorem seven_times_eleven : 7 * 11 = (77 : Nat) := by decide

/-- Kernel-checked finite bit calculation: 15 is a coordinatewise splice. -/
theorem fifteen_is_splice :
    CoordinatewiseChoice (word77 15) (word77 7) (word77 11) := by
  unfold CoordinatewiseChoice word77
  decide

/-- Kernel-checked finite bit calculation: 3 is the opposite splice. -/
theorem three_is_splice :
    CoordinatewiseChoice (word77 3) (word77 7) (word77 11) := by
  unfold CoordinatewiseChoice word77
  decide

theorem seven_eleven_force_fifteen (allow : Fin 7 → Bool → Prop)
    (h7 : LocallyAllowed allow (word77 7))
    (h11 : LocallyAllowed allow (word77 11)) :
    LocallyAllowed allow (word77 15) :=
  coordinatewise_splice_allowed allow _ _ _ h7 h11 fifteen_is_splice

theorem seven_eleven_force_three (allow : Fin 7 → Bool → Prop)
    (h7 : LocallyAllowed allow (word77 7))
    (h11 : LocallyAllowed allow (word77 11)) :
    LocallyAllowed allow (word77 3) :=
  coordinatewise_splice_allowed allow _ _ _ h7 h11 three_is_splice

theorem fifteen_is_distinct : word77 15 ≠ word77 7 ∧ word77 15 ≠ word77 11 := by
  constructor
  · intro he
    have h := congrFun he ⟨3, by decide⟩
    have hbad : word77 15 ⟨3, by decide⟩ ≠ word77 7 ⟨3, by decide⟩ := by decide
    exact hbad h
  · intro he
    have h := congrFun he ⟨2, by decide⟩
    have hbad : word77 15 ⟨2, by decide⟩ ≠ word77 11 ⟨2, by decide⟩ := by decide
    exact hbad h

theorem not_exactly_seven_and_eleven (allow : Fin 7 → Bool → Prop) :
    ¬ ExactlyTheseTwo allow (word77 7) (word77 11) := by
  exact cannot_have_exactly_two_differing_twice allow _ _
    ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide)

#print axioms coordinatewise_splice_allowed
#print axioms third_word_exists
#print axioms cannot_have_exactly_two_differing_twice
#print axioms no_fixed_order_avoids_splicing
#print axioms not_exactly_seven_and_eleven

end MemorylessRoutes

/- END MemorylessRoutes -/
