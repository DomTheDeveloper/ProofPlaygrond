import Reverse.RouteGeometry
/-! Exact duplicate-free enumeration of shortest routes, by Dom the Developer. -/

namespace ReverseRouteCount
open ReverseRoutes

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def insertions (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertions a bs).map (List.cons b)

def orders : List Nat → List (List Nat)
  | [] => [[]]
  | a :: as => (orders as).flatMap (insertions a)

theorem insertions_length (a : Nat) (xs : List Nat) :
    (insertions a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [insertions, ih]

theorem insertions_sound (a : Nat) (xs ys : List Nat)
    (h : ys ∈ insertions a xs) : ys.Perm (a :: xs) := by
  induction xs generalizing ys with
  | nil => simpa [insertions] using h
  | cons b bs ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨zs, hz, rfl⟩
    · exact List.Perm.rfl
    · exact ((ih zs hz).cons b).trans (List.Perm.swap a b bs)

theorem orders_sound (xs ys : List Nat) (h : ys ∈ orders xs) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simpa [orders] using h
  | cons a as ih =>
    obtain ⟨zs, hz, hy⟩ := List.mem_flatMap.mp h
    exact (insertions_sound a zs ys hy).trans ((ih zs hz).cons a)

theorem mem_insertions_erase (a : Nat) (xs : List Nat) (h : a ∈ xs) :
    xs ∈ insertions a (xs.erase a) := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hab : a = b
    · subst b
      cases bs <;> simp [insertions]
    · have ht : a ∈ bs := by simpa [hab] using h
      have he : (b :: bs).erase a = b :: bs.erase a := by
        simp [Ne.symm hab]
      rw [he]
      simp only [insertions, List.mem_cons, List.mem_map]
      exact Or.inr ⟨bs, ih ht, rfl⟩

theorem orders_complete (xs ys : List Nat) (h : ys.Perm xs) : ys ∈ orders xs := by
  induction xs generalizing ys with
  | nil => have he := h.eq_nil; subst ys; simp [orders]
  | cons a as ih =>
    have ha : a ∈ ys := h.mem_iff.mpr (by simp)
    have he : (ys.erase a).Perm as := by simpa using h.erase a
    exact List.mem_flatMap.mpr ⟨ys.erase a, ih _ he, mem_insertions_erase a ys ha⟩

theorem orders_mem_iff (xs ys : List Nat) : ys ∈ orders xs ↔ ys.Perm xs :=
  ⟨orders_sound xs ys, orders_complete xs ys⟩

/-- Erasing the fresh coordinate uniquely recovers the source list. -/
theorem erase_inserted (a : Nat) (xs ys : List Nat)
    (hfresh : a ∉ xs) (h : ys ∈ insertions a xs) : ys.erase a = xs := by
  induction xs generalizing ys with
  | nil =>
    have he : ys = [a] := by simpa [insertions] using h
    subst ys
    simp
  | cons b bs ih =>
    have hab : a ≠ b := by intro he; apply hfresh; simp [he]
    have ht : a ∉ bs := by intro hm; exact hfresh (by simp [hm])
    simp only [insertions, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨zs, hz, rfl⟩
    · simp
    · simp [Ne.symm hab, ih zs ht hz]

theorem insertions_nodup (a : Nat) (xs : List Nat) (hfresh : a ∉ xs) :
    (insertions a xs).Nodup := by
  induction xs with
  | nil => simp [insertions]
  | cons b bs ih =>
    have hab : a ≠ b := by intro he; apply hfresh; simp [he]
    have ht : a ∉ bs := by intro hm; exact hfresh (by simp [hm])
    have hn : ((insertions a bs).map (List.cons b)).Nodup := by
      simpa [List.Nodup, List.pairwise_map] using ih ht
    rw [insertions, List.nodup_cons]
    constructor
    · simp [Ne.symm hab]
    · exact hn

theorem orders_nodup (xs : List Nat) (hxs : xs.Nodup) : (orders xs).Nodup := by
  induction xs with
  | nil => simp [orders]
  | cons a as ih =>
    obtain ⟨hfresh, htail⟩ := List.nodup_cons.mp hxs
    have hn := ih htail
    have fresh : ∀ ys ∈ orders as, a ∉ ys := by
      intro ys hy ha
      exact hfresh ((orders_sound as ys hy).mem_iff.mp ha)
    change ((orders as).flatMap (insertions a)).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    constructor
    · intro ys hy
      exact insertions_nodup a ys (fresh ys hy)
    · apply hn.imp_of_mem
      intro ys zs hy hz hne u hu v hv heq
      have heu := erase_inserted a ys u (fresh ys hy) hu
      have hev := erase_inserted a zs v (fresh zs hz) hv
      rw [heq] at heu
      exact hne (heu.symm.trans hev)

theorem flatMap_length_constant (f : List Nat → List (List Nat))
    (xs : List (List Nat)) (k : Nat) (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, (f y).length = k := by
      intro y hy; exact h y (by simp [hy])
    simp [hx, ih ht, Nat.add_mul, Nat.add_comm]

theorem orders_length (xs : List Nat) : (orders xs).length = factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have hlen : ∀ ys ∈ orders as, (insertions a ys).length = as.length + 1 := by
      intro ys hy
      rw [insertions_length, (orders_sound as ys hy).length_eq]
    rw [orders, flatMap_length_constant _ _ _ hlen, ih]
    simp [factorial, Nat.mul_comm]

theorem differing_nodup (x y : Word) : (differing x y).Nodup := by
  induction x generalizing y with
  | nil => simp [differing]
  | cons b xs ih =>
    cases y with
    | nil => simp [differing]
    | cons c ys =>
      have hm : ((differing xs ys).map Nat.succ).Nodup := by
        simpa [List.Nodup, List.pairwise_map] using ih ys
      cases b <;> cases c <;> simp [differing, hm]

/-- Exhaustive, duplicate-free catalogue of shortest legal coordinate
sequences, with exactly h! entries. -/
theorem complete_shortest_catalog (x y : Word) (hw : x.length = y.length) :
    (orders (differing x y)).Nodup ∧
    (orders (differing x y)).length = factorial (distance x y) ∧
    ∀ is, is ∈ orders (differing x y) ↔
      ((∀ i ∈ is, i < x.length) ∧ run is x = y ∧ is.length = distance x y) := by
  refine ⟨orders_nodup _ (differing_nodup x y), ?_, ?_⟩
  · rw [orders_length, differing_length x y hw]
  · intro is
    rw [orders_mem_iff]
    constructor
    · intro hp
      have hs := every_permutation_is_shortest x y hw is hp
      refine ⟨?_, hs.1, hs.2.2⟩
      intro i hi
      exact differing_lt x y (hp.mem_iff.mp hi)
    · intro h
      exact shortest_is_permutation x y hw is h.1 h.2.1 h.2.2

/-- Full word sequence including the initial and terminal vertices. -/
def trace : List Nat → Word → List Word
  | [], x => [x]
  | i :: is, x => x :: trace is (flipAt i x)

@[simp] theorem trace_length (is : List Nat) (x : Word) :
    (trace is x).length = is.length + 1 := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp [trace, ih]

@[simp] theorem trace_head (is : List Nat) (x : Word) : (trace is x).head? = some x := by
  cases is <;> rfl

theorem flipAt_index_injective (i j : Nat) (x : Word)
    (hi : i < x.length) (hj : j < x.length)
    (h : flipAt i x = flipAt j x) : i = j := by
  induction i generalizing j x with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases x with
      | nil => simp at hi
      | cons b xs => cases b <;> simp [flipAt] at h
  | succ i ih =>
    cases j with
    | zero =>
      cases x with
      | nil => simp at hi
      | cons b xs => cases b <;> simp [flipAt] at h
    | succ j =>
      cases x with
      | nil => simp at hi
      | cons b xs =>
        have ht : flipAt i xs = flipAt j xs := by simpa [flipAt] using h
        exact congrArg Nat.succ (ih j xs (by simpa using hi) (by simpa using hj) ht)

/-- Different legal coordinate orders give different full word traces. -/
theorem trace_injective (is js : List Nat) (x : Word)
    (hi : ∀ i ∈ is, i < x.length) (hj : ∀ j ∈ js, j < x.length)
    (h : trace is x = trace js x) : is = js := by
  induction is generalizing js x with
  | nil =>
    have hl := congrArg List.length h
    simp only [trace_length, List.length_nil] at hl
    have hz : js.length = 0 := by omega
    exact (List.eq_nil_of_length_eq_zero hz).symm
  | cons i is ih =>
    cases js with
    | nil =>
      have hl := congrArg List.length h
      simp only [trace_length, List.length_nil, List.length_cons] at hl
      omega
    | cons j js =>
      have ht : trace is (flipAt i x) = trace js (flipAt j x) := by
        simpa only [trace, List.cons.injEq, true_and] using h
      have hv := congrArg List.head? ht
      simp only [trace_head, Option.some.injEq] at hv
      have hij := flipAt_index_injective i j x (hi i (by simp)) (hj j (by simp)) hv
      subst j
      have hbi : ∀ k ∈ is, k < (flipAt i x).length := by
        intro k hk; simpa using hi k (by simp [hk])
      have hbj : ∀ k ∈ js, k < (flipAt i x).length := by
        intro k hk; simpa using hj k (by simp [hk])
      exact congrArg (List.cons i) (ih js (flipAt i x) hbi hbj ht)

def wordCatalog (x y : Word) : List (List Word) :=
  (orders (differing x y)).map (fun is => trace is x)

theorem wordCatalog_nodup (x y : Word) : (wordCatalog x y).Nodup := by
  have hn := orders_nodup _ (differing_nodup x y)
  have legal : ∀ is ∈ orders (differing x y), ∀ i ∈ is, i < x.length := by
    intro is hs i hi
    exact differing_lt x y ((orders_sound _ _ hs).mem_iff.mp hi)
  apply List.pairwise_map.mpr
  apply hn.imp_of_mem
  intro is js hi hj hne heq
  exact hne (trace_injective is js x (legal is hi) (legal js hj) heq)

/-- Exactly h! distinct complete vertex sequences; no duplicate enumeration
is being counted as a different path. -/
theorem wordCatalog_length (x y : Word) (hw : x.length = y.length) :
    (wordCatalog x y).length = factorial (distance x y) := by
  simp only [wordCatalog, List.length_map, orders_length, differing_length x y hw]

theorem wordCatalog_complete (x y : Word) (hw : x.length = y.length)
    (is : List Nat) (hi : ∀ i ∈ is, i < x.length) :
    trace is x ∈ wordCatalog x y ↔
      (run is x = y ∧ is.length = distance x y) := by
  constructor
  · intro hm
    obtain ⟨js, hj, heq⟩ := List.mem_map.mp hm
    have hp := orders_sound _ _ hj
    have hbj : ∀ j ∈ js, j < x.length := by
      intro j hmem; exact differing_lt x y (hp.mem_iff.mp hmem)
    have hji := trace_injective js is x hbj hi heq
    subst js
    have hs := every_permutation_is_shortest x y hw is hp
    exact ⟨hs.1, hs.2.2⟩
  · intro hs
    have hp := shortest_is_permutation x y hw is hi hs.1 hs.2
    exact List.mem_map.mpr ⟨is, orders_complete _ _ hp, rfl⟩

/-- A graph walk represented by its actual vertex list, not proof objects. -/
inductive WordWalk : Word → Word → List Word → Prop
  | nil (x : Word) : WordWalk x x [x]
  | cons {x y z : Word} {ws : List Word} :
    Edge x y → WordWalk y z ws → WordWalk x z (x :: ws)

theorem trace_wordWalk (is : List Nat) (x : Word)
    (hi : ∀ i ∈ is, i < x.length) : WordWalk x (run is x) (trace is x) := by
  induction is generalizing x with
  | nil => exact WordWalk.nil x
  | cons i is ih =>
    have ht : ∀ j ∈ is, j < (flipAt i x).length := by
      intro j hj; simpa using hi j (by simp [hj])
    exact WordWalk.cons (flipAt_edge i x (hi i (by simp))) (ih _ ht)

/-- Every genuine one-bit vertex walk has a legal coordinate representation. -/
theorem WordWalk.as_trace {x y : Word} {ws : List Word} (h : WordWalk x y ws) :
    ∃ is, (∀ i ∈ is, i < x.length) ∧ run is x = y ∧ trace is x = ws := by
  induction h with
  | nil x => exact ⟨[], by simp, rfl, rfl⟩
  | @cons x y z ws e h ih =>
    obtain ⟨i, hi, he⟩ := e.exists_coordinate
    obtain ⟨is, hb, hr, ht⟩ := ih
    refine ⟨i :: is, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hm
      · exact hi
      · rw [e.length_eq]; exact hb j hm
    · simpa [run, he] using hr
    · simpa [trace, he] using congrArg (List.cons x) ht

/-- The catalogue consists of exactly all shortest genuine vertex walks. -/
theorem wordCatalog_iff_shortest_walk (x y : Word)
    (hw : x.length = y.length) (ws : List Word) :
    ws ∈ wordCatalog x y ↔
      WordWalk x y ws ∧ ws.length = distance x y + 1 := by
  constructor
  · intro hm
    obtain ⟨is, hi, rfl⟩ := List.mem_map.mp hm
    have hp := orders_sound _ _ hi
    have hs := every_permutation_is_shortest x y hw is hp
    have hb : ∀ i ∈ is, i < x.length := by
      intro i hm; exact differing_lt x y (hp.mem_iff.mp hm)
    refine ⟨?_, by simp [hs.2.2]⟩
    have hwalk := trace_wordWalk is x hb
    rwa [hs.1] at hwalk
  · intro h
    obtain ⟨is, hi, hr, ht⟩ := h.1.as_trace
    have hl : is.length = distance x y := by
      have hlen := h.2
      rw [← ht, trace_length] at hlen
      omega
    rw [← ht]
    exact (wordCatalog_complete x y hw is hi).mpr ⟨hr, hl⟩

/-- Final exact count: a duplicate-free list contains all and only shortest
one-bit vertex walks and has precisely h! members. -/
theorem exact_shortest_walk_count (x y : Word) (hw : x.length = y.length) :
    (wordCatalog x y).Nodup ∧
    (wordCatalog x y).length = factorial (distance x y) ∧
    ∀ ws, ws ∈ wordCatalog x y ↔
      WordWalk x y ws ∧ ws.length = distance x y + 1 := by
  exact ⟨wordCatalog_nodup x y, wordCatalog_length x y hw,
    wordCatalog_iff_shortest_walk x y hw⟩

end ReverseRouteCount
