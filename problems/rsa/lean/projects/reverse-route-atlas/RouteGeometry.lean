import Std

/-!
# Exact geometry of one-bit reverse routes

By Dom the Developer.

Theorems in this file concern arbitrary finite Boolean words.  They do not
assume a factor oracle, or claim an efficient way to recover an unknown
terminal word.  `Edge` changes exactly one coordinate; `Path` is an arbitrary
finite sequence of such edges.  The fixed-width results apply in particular
to the bit encodings of a product and its packed prime-pair endpoint.
-/

namespace ReverseRoutes

abbrev Word := List Bool

/-- Hamming distance on equal-length words (with a harmless extension to
unequal lengths used to simplify structural induction). -/
def distance : Word → Word → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => (if x = y then 0 else 1) + distance xs ys

/-- An elementary edge changes exactly one bit, keeping the width fixed. -/
inductive Edge : Word → Word → Prop
  | head (b : Bool) (xs : Word) : Edge (b :: xs) ((!b) :: xs)
  | tail (b : Bool) {xs ys : Word} : Edge xs ys → Edge (b :: xs) (b :: ys)

/-- A path with an explicitly counted number of elementary edges. -/
inductive Path : Word → Word → Nat → Prop
  | nil (x : Word) : Path x x 0
  | cons {x y z : Word} {k : Nat} : Edge x y → Path y z k → Path x z (k + 1)

@[simp] theorem distance_self (x : Word) : distance x x = 0 := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [distance, ih]

theorem Edge.length_eq {x y : Word} (h : Edge x y) : x.length = y.length := by
  induction h with
  | head => rfl
  | tail b h ih => simpa using ih

theorem Edge.distance_one {x y : Word} (h : Edge x y) : distance x y = 1 := by
  induction h with
  | head b xs => cases b <;> simp [distance]
  | tail b h ih => simpa [distance] using ih

theorem Edge.symmetric {x y : Word} (h : Edge x y) : Edge y x := by
  induction h with
  | head b xs => simpa using Edge.head (!b) xs
  | tail b h ih => exact Edge.tail b ih

/-- One elementary edge can decrease distance to any fixed terminal by
at most one. -/
theorem Edge.distance_le {x y : Word} (h : Edge x y) (z : Word) :
    distance x z ≤ distance y z + 1 := by
  induction h generalizing z with
  | head b xs =>
    cases z with
    | nil => simp [distance]
    | cons c zs => cases b <;> cases c <;> simp [distance] <;> omega
  | tail b h ih =>
    cases z with
    | nil => have hl := h.length_eq; simp [distance]; omega
    | cons c zs =>
      have hi := ih zs
      cases b <;> cases c <;> simp [distance] at * <;> omega

theorem Path.length_eq {x y : Word} {k : Nat} (h : Path x y k) :
    x.length = y.length := by
  induction h with
  | nil => rfl
  | cons e h ih => exact e.length_eq.trans ih

/-- Every one-bit path has at least the Hamming number of edges. -/
theorem Path.distance_le_length {x y : Word} {k : Nat} (h : Path x y k) :
    distance x y ≤ k := by
  induction h with
  | nil => simp
  | @cons x y z k e h ih =>
    have he := e.distance_le z
    omega

theorem Path.prepend (b : Bool) {x y : Word} {k : Nat} (h : Path x y k) :
    Path (b :: x) (b :: y) k := by
  induction h with
  | nil => exact Path.nil _
  | cons e h ih => exact Path.cons (Edge.tail b e) ih

/-- Construct a shortest path by processing the bits in their list order. -/
theorem shortest_path_exists (x y : Word) (hw : x.length = y.length) :
    Path x y (distance x y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact Path.nil []
    | cons c ys => simp at hw
  | cons b xs ih =>
    cases y with
    | nil => simp at hw
    | cons c ys =>
      have ht : xs.length = ys.length := by simpa using hw
      have hp := (ih ys ht).prepend c
      cases b <;> cases c
      · simpa [distance] using hp
      · simpa [distance, Nat.add_comm] using Path.cons (Edge.head false xs) hp
      · simpa [distance, Nat.add_comm] using Path.cons (Edge.head true xs) hp
      · simpa [distance] using hp

/-- The constructed length is minimal among all one-bit paths. -/
theorem shortest_path_optimal (x y : Word) (hw : x.length = y.length) :
    Path x y (distance x y) ∧ ∀ k, Path x y k → distance x y ≤ k := by
  exact ⟨shortest_path_exists x y hw, fun _ h => h.distance_le_length⟩

theorem edge_of_distance_one (x y : Word) (hw : x.length = y.length)
    (hd : distance x y = 1) : Edge x y := by
  have hp := shortest_path_exists x y hw
  rw [hd] at hp
  cases hp with
  | cons he ht =>
    cases ht with
    | nil => exact he

/-- Any edge in a shortest route decreases the remaining distance by one. -/
theorem shortest_first_step {x y z : Word} {k : Nat}
    (e : Edge x y) (tail : Path y z k) (hshort : k + 1 = distance x z) :
    distance y z = k ∧ distance x z = distance y z + 1 := by
  have hlo := tail.distance_le_length
  have hhi := e.distance_le z
  omega

/-- Toggle a coordinate. Out-of-range indices act as the identity; every
path theorem below supplies the bound which excludes that case. -/
def flipAt : Nat → Word → Word
  | _, [] => []
  | 0, b :: xs => (!b) :: xs
  | i + 1, b :: xs => b :: flipAt i xs

@[simp] theorem flipAt_length (i : Nat) (x : Word) :
    (flipAt i x).length = x.length := by
  induction i generalizing x with
  | zero => cases x <;> simp [flipAt]
  | succ i ih => cases x <;> simp [flipAt, ih]

theorem flipAt_edge (i : Nat) (x : Word) (hi : i < x.length) :
    Edge x (flipAt i x) := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp at hi
    | cons b xs => exact Edge.head b xs
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons b xs => exact Edge.tail b (ih xs (by simpa using hi))

theorem Edge.exists_coordinate {x y : Word} (h : Edge x y) :
    ∃ i, i < x.length ∧ flipAt i x = y := by
  induction h with
  | head b xs => exact ⟨0, by simp, rfl⟩
  | tail b h ih =>
    obtain ⟨i, hi, he⟩ := ih
    exact ⟨i + 1, by simpa using hi, by simp [flipAt, he]⟩

theorem flipAt_comm (i j : Nat) (x : Word) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  induction i generalizing j x with
  | zero => cases j <;> cases x <;> simp [flipAt]
  | succ i ih => cases j <;> cases x <;> simp [flipAt, ih]

/-- Execute an explicit list of bit-flip coordinates. -/
def run : List Nat → Word → Word
  | [], x => x
  | i :: is, x => run is (flipAt i x)

theorem run_perm {is js : List Nat} (h : is.Perm js) (x : Word) :
    run is x = run js x := by
  induction h generalizing x with
  | nil => rfl
  | cons i h ih => simp [run, ih]
  | swap i j is => simp [run, flipAt_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ x).trans (ih₂ x)

theorem run_map_succ (is : List Nat) (b : Bool) (x : Word) :
    run (is.map Nat.succ) (b :: x) = b :: run is x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp [run, flipAt, ih]

/-- The actual differing coordinates, in increasing order. -/
def differing : Word → Word → List Nat
  | [], _ => []
  | _, [] => []
  | b :: xs, c :: ys =>
    if b = c then (differing xs ys).map Nat.succ
    else 0 :: (differing xs ys).map Nat.succ

theorem differing_length (x y : Word) (hw : x.length = y.length) :
    (differing x y).length = distance x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [differing, distance]
  | cons b xs ih =>
    cases y with
    | nil => simp at hw
    | cons c ys =>
      have ht : xs.length = ys.length := by simpa using hw
      have hi := ih ys ht
      cases b <;> cases c <;> simp [differing, distance, hi, Nat.add_comm]

theorem run_differing (x y : Word) (hw : x.length = y.length) :
    run (differing x y) x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [differing, run]
  | cons b xs ih =>
    cases y with
    | nil => simp at hw
    | cons c ys =>
      have ht : xs.length = ys.length := by simpa using hw
      have hi := ih ys ht
      cases b <;> cases c <;> simp [differing, run, flipAt, run_map_succ, hi]

theorem differing_lt (x y : Word) {i : Nat} (hi : i ∈ differing x y) :
    i < x.length := by
  induction x generalizing y i with
  | nil => simp [differing] at hi
  | cons b xs ih =>
    cases y with
    | nil => simp [differing] at hi
    | cons c ys =>
      by_cases hbc : b = c
      · simp only [differing, hbc, ite_true, List.mem_map] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simpa using ih ys hj
      · simp only [differing, hbc, ite_false, List.mem_cons, List.mem_map] at hi
        rcases hi with hzero | ⟨j, hj, rfl⟩
        · subst i; simp
        · simpa using ih ys hj

theorem run_path (is : List Nat) (x : Word)
    (hb : ∀ i ∈ is, i < x.length) : Path x (run is x) is.length := by
  induction is generalizing x with
  | nil => exact Path.nil x
  | cons i is ih =>
    have he := flipAt_edge i x (hb i (by simp))
    have ht : ∀ j ∈ is, j < (flipAt i x).length := by
      intro j hj
      simpa using hb j (by simp [hj])
    exact Path.cons he (ih (flipAt i x) ht)

/-- Every ordering of the genuinely differing coordinates realizes a
shortest route. This quantifies over all permutations, not a few sweeps. -/
theorem every_permutation_is_shortest (x y : Word)
    (hw : x.length = y.length) (is : List Nat)
    (hp : is.Perm (differing x y)) :
    run is x = y ∧ Path x y is.length ∧ is.length = distance x y := by
  have hr : run is x = y := (run_perm hp x).trans (run_differing x y hw)
  have hb : ∀ i ∈ is, i < x.length := by
    intro i hi
    exact differing_lt x y (hp.mem_iff.mp hi)
  have hpath := run_path is x hb
  rw [hr] at hpath
  exact ⟨hr, hpath, hp.length_eq.trans (differing_length x y hw)⟩

@[simp] theorem differing_self (x : Word) : differing x x = [] := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [differing, ih]

/-- A distance-decreasing flip changes a genuinely differing coordinate. -/
theorem decreasing_flip_mem (i : Nat) (x y : Word)
    (h : distance x y = distance (flipAt i x) y + 1) :
    i ∈ differing x y := by
  induction i generalizing x y with
  | zero =>
    cases x with
    | nil => simp [distance, flipAt] at h
    | cons b xs =>
      cases y with
      | nil => simp [distance, flipAt] at h
      | cons c ys =>
        cases b <;> cases c <;> simp_all [distance, flipAt, differing] <;> omega
  | succ i ih =>
    cases x with
    | nil => simp [distance, flipAt] at h
    | cons b xs =>
      cases y with
      | nil => simp [distance, flipAt] at h
      | cons c ys =>
        have ht : distance xs ys = distance (flipAt i xs) ys + 1 := by
          simp only [distance, flipAt] at h
          omega
        have hm := ih xs ys ht
        cases b <;> cases c <;> simp [differing, hm]

/-- Removing a required flip removes precisely its coordinate from support. -/
theorem flip_support_perm (i : Nat) (x y : Word)
    (hi : i ∈ differing x y) :
    (i :: differing (flipAt i x) y).Perm (differing x y) := by
  induction i generalizing x y with
  | zero =>
    cases x with
    | nil => simp [differing] at hi
    | cons b xs =>
      cases y with
      | nil => simp [differing] at hi
      | cons c ys =>
        cases b <;> cases c <;> simp_all [differing, flipAt]
  | succ i ih =>
    cases x with
    | nil => simp [differing] at hi
    | cons b xs =>
      cases y with
      | nil => simp [differing] at hi
      | cons c ys =>
        have ht : i ∈ differing xs ys := by
          cases b <;> cases c <;> simpa [differing] using hi
        have hp := (ih xs ys ht).map Nat.succ
        by_cases hbc : b = c
        · simpa [differing, flipAt, hbc] using hp
        · simp only [flipAt, differing, hbc, ite_false]
          exact (List.Perm.swap 0 (i + 1) _).trans (hp.cons 0)

/-- Every legal shortest flip list is a permutation of the exact support. -/
theorem shortest_is_permutation (x y : Word) (hw : x.length = y.length)
    (is : List Nat) (hb : ∀ i ∈ is, i < x.length)
    (hend : run is x = y) (hlen : is.length = distance x y) :
    is.Perm (differing x y) := by
  induction is generalizing x with
  | nil =>
    have hxy : x = y := hend
    subst y
    simp [run]
  | cons i is ih =>
    have he := flipAt_edge i x (hb i (by simp))
    have hbt : ∀ j ∈ is, j < (flipAt i x).length := by
      intro j hj
      simpa using hb j (by simp [hj])
    have hp := run_path is (flipAt i x) hbt
    have htend : run is (flipAt i x) = y := hend
    rw [htend] at hp
    have hstep := shortest_first_step he hp hlen
    have hmem := decreasing_flip_mem i x y hstep.2
    have htail := ih (flipAt i x) (by simpa using hw) hbt htend hstep.1.symm
    exact (htail.cons i).trans (flip_support_perm i x y hmem)

/-- Complete all-width characterization of shortest legal coordinate lists. -/
theorem shortest_iff_permutation (x y : Word) (hw : x.length = y.length)
    (is : List Nat) (hb : ∀ i ∈ is, i < x.length) :
    (run is x = y ∧ is.length = distance x y) ↔
      is.Perm (differing x y) := by
  constructor
  · intro h
    exact shortest_is_permutation x y hw is hb h.1 h.2
  · intro h
    have hp := every_permutation_is_shortest x y hw is h
    exact ⟨hp.1, hp.2.2⟩

/-- Iteration of a deterministic current-state-only transition rule. -/
def iterate {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterate f k x)

theorem iterate_add {α : Type u} (f : α → α) (m n : Nat) (x : α) :
    iterate f (m + n) x = iterate f m (iterate f n x) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih => simpa [Nat.succ_add, iterate] using congrArg f ih

theorem iterate_comm {α : Type u} (f : α → α) (m n : Nat) (x : α) :
    iterate f m (iterate f n x) = iterate f n (iterate f m x) := by
  rw [← iterate_add, ← iterate_add, Nat.add_comm]

theorem iterate_fixed {α : Type u} (f : α → α) {a : α} (ha : f a = a)
    (n : Nat) : iterate f n a = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate, ih, ha]

/-- A terminal is modeled as an absorbing state. A stopping algorithm can
always be extended to this total transition convention. -/
def Converges {α : Type u} (f : α → α) (x a : α) : Prop :=
  ∃ n, iterate f n x = a ∧ f a = a

theorem converges_unique {α : Type u} (f : α → α) {x a b : α}
    (ha : Converges f x a) (hb : Converges f x b) : a = b := by
  obtain ⟨m, hm, hfa⟩ := ha
  obtain ⟨n, hn, hfb⟩ := hb
  have h := iterate_comm f m n x
  rw [hn, hm, iterate_fixed f hfb m, iterate_fixed f hfa n] at h
  exact h.symm

theorem converges_after {α : Type u} (f : α → α) {x a : α}
    (ha : Converges f x a) (t : Nat) : Converges f (iterate f t x) a := by
  obtain ⟨n, hn, hfa⟩ := ha
  refine ⟨n, ?_, hfa⟩
  rw [iterate_comm, hn, iterate_fixed f hfa t]

/-- If two deterministic trajectories meet, they cannot end at different
absorbing terminal words. The statement includes roots and endpoints. -/
theorem meeting_forces_equal_terminals {α : Type u} (f : α → α)
    {x y a b : α} (ha : Converges f x a) (hb : Converges f y b)
    {m n : Nat} (hmeet : iterate f m x = iterate f n y) : a = b := by
  have hxa := converges_after f ha m
  have hyb := converges_after f hb n
  rw [hmeet] at hxa
  exact converges_unique f hxa hyb

/-- Distinct required outputs force vertex-disjoint trajectories in a
global deterministic decoder with no retained origin or phase state. -/
theorem distinct_terminal_orbits_disjoint {α : Type u} (f : α → α)
    {x y a b : α} (ha : Converges f x a) (hb : Converges f y b)
    (hab : a ≠ b) (m n : Nat) : iterate f m x ≠ iterate f n y := by
  intro hmeet
  exact hab (meeting_forces_equal_terminals f ha hb hmeet)

/-- Least-significant-bit-first encoding into a fixed-width Boolean word. -/
def bits (width value : Nat) : Word :=
  (List.range width).map (fun i => value.testBit i)

@[simp] theorem bits_length (width value : Nat) : (bits width value).length = width := by
  simp [bits]

theorem binary_shortest_path (width a b : Nat) :
    Path (bits width a) (bits width b) (distance (bits width a) (bits width b)) := by
  exact shortest_path_exists _ _ (by simp)

/-- Finite trial-primality predicate, used only for the below-eight certificate. -/
def TrialPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0

instance (p : Nat) : Decidable (TrialPrime p) := by
  unfold TrialPrime
  infer_instance

structure SmallRoute where
  p : Nat
  q : Nat
  words : List Nat
  deriving DecidableEq, Repr

/-- All six distinct prime pairs below eight, using effective coordinate
order [1,4,5,2,3]. The encoded terminal is 8*p+q. -/
def rawThreeBitRoutes : List SmallRoute :=
  [⟨3, 2, [6,22,18,26]⟩,
   ⟨5, 2, [10,42]⟩,
   ⟨7, 2, [14,30,62,58]⟩,
   ⟨5, 3, [15,47,43]⟩,
   ⟨7, 3, [21,23,55,51,59]⟩,
   ⟨7, 5, [35,33,49,53,61]⟩]

/-- A fixed next-word function compiled from the disjoint small routes.
Its only runtime state is the current word; all terminals are fixed. -/
def rawThreeBitNext : Nat → Nat
  | 6 => 22 | 22 => 18 | 18 => 26
  | 10 => 42
  | 14 => 30 | 30 => 62 | 62 => 58
  | 15 => 47 | 47 => 43
  | 21 => 23 | 23 => 55 | 55 => 51 | 51 => 59
  | 35 => 33 | 33 => 49 | 49 => 53 | 53 => 61
  | x => x

def oneBitSteps : List Nat → Bool
  | a :: b :: rest =>
    decide (distance (bits 6 a) (bits 6 b) = 1) && oneBitSteps (b :: rest)
  | _ => true

def followsEdges : List Nat → Prop
  | a :: b :: rest => Edge (bits 6 a) (bits 6 b) ∧ followsEdges (b :: rest)
  | _ => True

theorem oneBitSteps_sound (ws : List Nat) (h : oneBitSteps ws = true) :
    followsEdges ws := by
  induction ws with
  | nil => trivial
  | cons a ws ih =>
    cases ws with
    | nil => trivial
    | cons b rest =>
      have hs : distance (bits 6 a) (bits 6 b) = 1 ∧
          oneBitSteps (b :: rest) = true := by
        simpa [oneBitSteps] using h
      exact ⟨edge_of_distance_one _ _ (by simp) hs.1, ih hs.2⟩

def followsNext (f : Nat → Nat) : List Nat → Bool
  | a :: b :: rest => decide (f a = b) && followsNext f (b :: rest)
  | _ => true

def SmallRoute.Valid (r : SmallRoute) : Prop :=
  TrialPrime r.p ∧ TrialPrime r.q ∧ r.q < r.p ∧ r.p < 8 ∧
  r.words.head? = some (r.p * r.q) ∧
  r.words.getLast? = some (8 * r.p + r.q) ∧
  (∀ w ∈ r.words, w < 64) ∧ oneBitSteps r.words = true ∧
  followsNext rawThreeBitNext r.words = true ∧
  r.words.length = distance (bits 6 (r.p * r.q)) (bits 6 (8 * r.p + r.q)) + 1

instance (r : SmallRoute) : Decidable r.Valid := by
  unfold SmallRoute.Valid
  infer_instance

/-- Kernel-reduced certificate of endpoint correctness, genuine prime
pairs, six-bit bounds, one-bit edges, following the state-only router,
and Hamming-shortest lengths for every displayed route. -/
theorem rawThreeBit_routes_verified : ∀ r ∈ rawThreeBitRoutes, r.Valid := by
  decide

theorem rawThreeBit_genuine_edges : ∀ r ∈ rawThreeBitRoutes, followsEdges r.words := by
  intro r hr
  obtain ⟨_, _, _, _, _, _, _, he, _, _⟩ := rawThreeBit_routes_verified r hr
  exact oneBitSteps_sound r.words he

/-- Stronger than pairwise route disjointness: the concatenation of all
six paths has no repeated word, including any root or terminal. -/
theorem rawThreeBit_vertices_disjoint :
    (rawThreeBitRoutes.flatMap SmallRoute.words).Nodup := by
  decide

/-- Every distinct ordered prime pair below eight appears in the certificate. -/
theorem rawThreeBit_domain_complete :
    ∀ p q : Fin 8, TrialPrime p.val → TrialPrime q.val → q.val < p.val →
      ∃ i : Fin rawThreeBitRoutes.length,
        (rawThreeBitRoutes[i]).p = p.val ∧ (rawThreeBitRoutes[i]).q = q.val := by
  decide

theorem rawThreeBit_router_verified :
    ∀ r ∈ rawThreeBitRoutes,
      iterate rawThreeBitNext (r.words.length - 1) (r.p * r.q) = 8 * r.p + r.q ∧
      rawThreeBitNext (8 * r.p + r.q) = 8 * r.p + r.q := by
  decide

theorem rawThreeBit_next_preserves_width :
    ∀ w : Fin 64, rawThreeBitNext w.val < 64 := by
  decide

/-- An explicit correct memoryless decoder for the entire promised n=3
domain. Its lookup table is finite; this asserts no all-width efficiency. -/
theorem rawThreeBit_decoder_correct (p q : Fin 8)
    (hp : TrialPrime p.val) (hq : TrialPrime q.val) (hqp : q.val < p.val) :
    Converges rawThreeBitNext (p.val * q.val) (8 * p.val + q.val) := by
  obtain ⟨i, hip, hiq⟩ := rawThreeBit_domain_complete p q hp hq hqp
  have hm : rawThreeBitRoutes[i] ∈ rawThreeBitRoutes := List.getElem_mem _
  have hr := rawThreeBit_router_verified _ hm
  rw [hip, hiq] at hr
  exact ⟨(rawThreeBitRoutes[i]).words.length - 1, hr⟩

/-- Exact resource counts for the finite route family. These are graph
edge/state counts, not a reversible circuit gate count. -/
theorem rawThreeBit_route_statistics :
    rawThreeBitRoutes.foldl (fun total r => total + (r.words.length - 1)) 0 = 17 ∧
    rawThreeBitRoutes.foldl (fun longest r => max longest (r.words.length - 1)) 0 = 4 ∧
    (rawThreeBitRoutes.flatMap SmallRoute.words).length = 23 := by
  decide

/-- No competing six one-bit routes with the same endpoints can use fewer
than 17 edges in total, even before disjointness is required. -/
theorem rawThreeBit_total_edges_lower_bound {k₀ k₁ k₂ k₃ k₄ k₅ : Nat}
    (h₀ : Path (bits 6 6) (bits 6 26) k₀)
    (h₁ : Path (bits 6 10) (bits 6 42) k₁)
    (h₂ : Path (bits 6 14) (bits 6 58) k₂)
    (h₃ : Path (bits 6 15) (bits 6 43) k₃)
    (h₄ : Path (bits 6 21) (bits 6 59) k₄)
    (h₅ : Path (bits 6 35) (bits 6 61) k₅) :
    17 ≤ k₀ + k₁ + k₂ + k₃ + k₄ + k₅ := by
  have b₀ := h₀.distance_le_length
  have b₁ := h₁.distance_le_length
  have b₂ := h₂.distance_le_length
  have b₃ := h₃.distance_le_length
  have b₄ := h₄.distance_le_length
  have b₅ := h₅.distance_le_length
  change 3 ≤ k₀ at b₀
  change 1 ≤ k₁ at b₁
  change 3 ≤ k₂ at b₂
  change 2 ≤ k₃ at b₃
  change 4 ≤ k₄ at b₄
  change 4 ≤ k₅ at b₅
  omega

end ReverseRoutes
