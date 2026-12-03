import Sieve.Observation

/-!
# Finite shared-key joins and exact reconstruction

The executable join preserves the shared key: compatible left and right rows
produce a triple. Reconstruction is exact as a membership relation precisely
when each key fiber is rectangular. It need not preserve source multiplicities.

The reference implementation performs one key comparison per input row pair.
Comparison internals, table construction, allocation, and bit time are not
charged. Output-size bounds are record counts, not peak-memory certificates.
-/

namespace CertifiedSieve.Join

def joinRow {α κ β : Type} [DecidableEq κ]
    (left : α × κ) (right : List (κ × β)) : List (α × κ × β) :=
  (right.filter (fun r => decide (left.2 = r.1))).map
    (fun r => (left.1, left.2, r.2))

def join {α κ β : Type} [DecidableEq κ] :
    List (α × κ) → List (κ × β) → List (α × κ × β)
  | [], _ => []
  | left :: rest, right => joinRow left right ++ join rest right

def joinPairs {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) : List (α × β) :=
  (join left right).map (fun t => (t.1, t.2.2))

theorem mem_joinRow {α κ β : Type} [DecidableEq κ]
    (left : α × κ) (right : List (κ × β)) (a : α) (key : κ) (b : β) :
    (a, key, b) ∈ joinRow left right ↔ left = (a, key) ∧ (key, b) ∈ right := by
  rcases left with ⟨la, lk⟩
  simp only [joinRow, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rk, rb⟩, ⟨hr, hk⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    change lk = rk at hk
    exact ⟨rfl, by simpa only [hk] using hr⟩
  · rintro ⟨heq, hr⟩
    cases heq
    exact ⟨(key, b), ⟨hr, rfl⟩, rfl⟩

theorem mem_join {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) (a : α) (key : κ) (b : β) :
    (a, key, b) ∈ join left right ↔ (a, key) ∈ left ∧ (key, b) ∈ right := by
  induction left with
  | nil => simp [join]
  | cons l ls ih =>
    simp [join, mem_joinRow, ih, or_and_right, eq_comm]

theorem mem_joinPairs {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) (a : α) (b : β) :
    (a, b) ∈ joinPairs left right ↔
      ∃ key, (a, key) ∈ left ∧ (key, b) ∈ right := by
  simp only [joinPairs, List.mem_map]
  constructor
  · rintro ⟨⟨ta, key, tb⟩, ht, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨key, (mem_join left right ta key tb).mp ht⟩
  · rintro ⟨key, hl, hr⟩
    exact ⟨(a, key, b), (mem_join left right a key b).mpr ⟨hl, hr⟩, rfl⟩

def leftProjection {α κ β : Type} (relation : List (α × κ × β)) : List (α × κ) :=
  relation.map (fun t => (t.1, t.2.1))

def rightProjection {α κ β : Type} (relation : List (α × κ × β)) : List (κ × β) :=
  relation.map (fun t => (t.2.1, t.2.2))

theorem mem_leftProjection {α κ β : Type}
    (relation : List (α × κ × β)) (a : α) (key : κ) :
    (a, key) ∈ leftProjection relation ↔ ∃ b, (a, key, b) ∈ relation := by
  simp only [leftProjection, List.mem_map]
  constructor
  · rintro ⟨⟨ta, tk, tb⟩, ht, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨tb, ht⟩
  · rintro ⟨b, hb⟩
    exact ⟨(a, key, b), hb, rfl⟩

theorem mem_rightProjection {α κ β : Type}
    (relation : List (α × κ × β)) (key : κ) (b : β) :
    (key, b) ∈ rightProjection relation ↔ ∃ a, (a, key, b) ∈ relation := by
  simp only [rightProjection, List.mem_map]
  constructor
  · rintro ⟨⟨ta, tk, tb⟩, ht, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨ta, ht⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a, key, b), ha, rfl⟩

theorem mem_reconstructed {α κ β : Type} [DecidableEq κ]
    (relation : List (α × κ × β)) (a : α) (key : κ) (b : β) :
    (a, key, b) ∈ join (leftProjection relation) (rightProjection relation) ↔
      (∃ otherB, (a, key, otherB) ∈ relation) ∧
      (∃ otherA, (otherA, key, b) ∈ relation) := by
  rw [mem_join, mem_leftProjection, mem_rightProjection]

theorem reconstruction_preserves {α κ β : Type} [DecidableEq κ]
    (relation : List (α × κ × β)) (a : α) (key : κ) (b : β)
    (present : (a, key, b) ∈ relation) :
    (a, key, b) ∈ join (leftProjection relation) (rightProjection relation) := by
  exact (mem_reconstructed relation a key b).mpr ⟨⟨b, present⟩, ⟨a, present⟩⟩

/-- Every combination of independently present records at one key is present. -/
def FiberRectangular {α κ β : Type} (relation : List (α × κ × β)) : Prop :=
  ∀ a key b otherA otherB,
    (a, key, otherB) ∈ relation → (otherA, key, b) ∈ relation →
      (a, key, b) ∈ relation

theorem reconstruction_exact_iff_fiber_rectangular {α κ β : Type} [DecidableEq κ]
    (relation : List (α × κ × β)) :
    (∀ a key b,
      (a, key, b) ∈ join (leftProjection relation) (rightProjection relation) ↔
        (a, key, b) ∈ relation) ↔ FiberRectangular relation := by
  constructor
  · intro exactness a key b otherA otherB hl hr
    apply (exactness a key b).mp
    exact (mem_reconstructed relation a key b).mpr ⟨⟨otherB, hl⟩, ⟨otherA, hr⟩⟩
  · intro rectangular a key b
    constructor
    · intro present
      rcases (mem_reconstructed relation a key b).mp present with
        ⟨⟨otherB, hl⟩, ⟨otherA, hr⟩⟩
      exact rectangular a key b otherA otherB hl hr
    · exact reconstruction_preserves relation a key b

theorem pair_reconstruction_preserves {α κ β : Type} [DecidableEq κ]
    (relation : List (α × κ × β)) (a : α) (key : κ) (b : β)
    (present : (a, key, b) ∈ relation) :
    (a, b) ∈ joinPairs (leftProjection relation) (rightProjection relation) := by
  apply (mem_joinPairs _ _ a b).mpr
  exact ⟨key, (mem_leftProjection relation a key).mpr ⟨b, present⟩,
    (mem_rightProjection relation key b).mpr ⟨a, present⟩⟩

theorem pair_reconstruction_exact_of_fiber_rectangular {α κ β : Type} [DecidableEq κ]
    (relation : List (α × κ × β)) (rectangular : FiberRectangular relation)
    (a : α) (b : β) :
    (a, b) ∈ joinPairs (leftProjection relation) (rightProjection relation) ↔
      ∃ key, (a, key, b) ∈ relation := by
  constructor
  · intro present
    rcases (mem_joinPairs _ _ a b).mp present with ⟨key, hl, hr⟩
    have combined := (mem_join _ _ a key b).mpr ⟨hl, hr⟩
    exact ⟨key, ((reconstruction_exact_iff_fiber_rectangular relation).mpr
      rectangular a key b).mp combined⟩
  · rintro ⟨key, present⟩
    exact pair_reconstruction_preserves relation a key b present

theorem fiber_rectangular_of_key_determines_left {α κ β : Type}
    (relation : List (α × κ × β))
    (determines : ∀ a otherA key b otherB,
      (a, key, b) ∈ relation → (otherA, key, otherB) ∈ relation → a = otherA) :
    FiberRectangular relation := by
  intro a key b otherA otherB hl hr
  have same := determines a otherA key otherB b hl hr
  simpa only [same] using hr

theorem fiber_rectangular_of_key_determines_right {α κ β : Type}
    (relation : List (α × κ × β))
    (determines : ∀ a otherA key b otherB,
      (a, key, b) ∈ relation → (otherA, key, otherB) ∈ relation → b = otherB) :
    FiberRectangular relation := by
  intro a key b otherA otherB hl hr
  have same := determines a otherA key otherB b hl hr
  exact same ▸ hl

def joinRowCounted {α κ β : Type} [DecidableEq κ]
    (left : α × κ) (right : List (κ × β)) : List (α × κ × β) × Nat :=
  let selected := Cost.countedFilter (fun r => decide (left.2 = r.1)) right
  (selected.1.map (fun r => (left.1, left.2, r.2)), selected.2)

def joinCounted {α κ β : Type} [DecidableEq κ] :
    List (α × κ) → List (κ × β) → List (α × κ × β) × Nat
  | [], _ => ([], 0)
  | left :: rest, right =>
      let row := joinRowCounted left right
      let tail := joinCounted rest right
      (row.1 ++ tail.1, row.2 + tail.2)

theorem joinRowCounted_spec {α κ β : Type} [DecidableEq κ]
    (left : α × κ) (right : List (κ × β)) :
    joinRowCounted left right = (joinRow left right, right.length) := by
  simp [joinRowCounted, Cost.countedFilter_spec, joinRow]

theorem joinCounted_spec {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) :
    joinCounted left right = (join left right, left.length * right.length) := by
  induction left with
  | nil => simp [joinCounted, join]
  | cons l ls ih =>
    simp [joinCounted, joinRowCounted_spec, ih, join, Nat.add_mul, Nat.add_comm]

def bucketSize {κ β : Type} [DecidableEq κ] (key : κ) (right : List (κ × β)) : Nat :=
  (right.filter (fun r => decide (key = r.1))).length

theorem joinRow_length {α κ β : Type} [DecidableEq κ]
    (left : α × κ) (right : List (κ × β)) :
    (joinRow left right).length = bucketSize left.2 right := by
  simp [joinRow, bucketSize]

theorem bucketSize_le_length {κ β : Type} [DecidableEq κ]
    (key : κ) (right : List (κ × β)) : bucketSize key right ≤ right.length :=
  List.length_filter_le _ _

theorem join_length_eq_bucket_sum {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) :
    (join left right).length = (left.map (fun l => bucketSize l.2 right)).sum := by
  induction left with
  | nil => simp [join]
  | cons l ls ih => simp [join, joinRow_length, ih]

theorem join_length_le_bucket_bound {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) (bound : Nat)
    (bounded : ∀ l, l ∈ left → bucketSize l.2 right ≤ bound) :
    (join left right).length ≤ left.length * bound := by
  induction left with
  | nil => simp [join]
  | cons l ls ih =>
    have hl := bounded l (by simp)
    have hs : ∀ z, z ∈ ls → bucketSize z.2 right ≤ bound := by
      intro z hz
      exact bounded z (by simp [hz])
    have ht := ih hs
    simp only [join, List.length_append, joinRow_length, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem join_length_le_product {α κ β : Type} [DecidableEq κ]
    (left : List (α × κ)) (right : List (κ × β)) :
    (join left right).length ≤ left.length * right.length := by
  exact join_length_le_bucket_bound left right right.length
    (by intro l _; exact bucketSize_le_length l.2 right)

theorem shared_key_preserves_correlation_example :
    let left : List (Bool × Bool) := [(false, false), (true, true)]
    let right : List (Bool × Bool) := [(false, true), (true, false)]
    joinPairs left right = [(false, true), (true, false)] ∧
    false ∈ left.map Prod.fst ∧ false ∈ right.map Prod.snd ∧
    (false, false) ∉ joinPairs left right ∧
    (joinCounted left right).2 = 4 := by
  decide

theorem singleton_key_fibers_example :
    FiberRectangular ([(false, false, true), (true, true, false)] :
      List (Bool × Bool × Bool)) := by
  unfold FiberRectangular
  decide

theorem incompatible_within_key_example :
    let relation : List (Bool × Bool × Bool) :=
      [(false, false, true), (true, false, false)]
    ¬ FiberRectangular relation ∧
    (false, false, false) ∈ join (leftProjection relation) (rightProjection relation) ∧
    (false, false, false) ∉ relation := by
  dsimp only
  unfold FiberRectangular
  decide

theorem reconstruction_can_repeat_records :
    let relation : List (Bool × Bool × Bool) :=
      [(false, false, false), (false, false, false)]
    FiberRectangular relation ∧
    relation.length = 2 ∧
    (join (leftProjection relation) (rightProjection relation)).length = 4 := by
  dsimp only
  unfold FiberRectangular
  decide

end CertifiedSieve.Join

#print axioms CertifiedSieve.Join.mem_joinRow
#print axioms CertifiedSieve.Join.mem_join
#print axioms CertifiedSieve.Join.mem_joinPairs
#print axioms CertifiedSieve.Join.mem_leftProjection
#print axioms CertifiedSieve.Join.mem_rightProjection
#print axioms CertifiedSieve.Join.mem_reconstructed
#print axioms CertifiedSieve.Join.reconstruction_preserves
#print axioms CertifiedSieve.Join.reconstruction_exact_iff_fiber_rectangular
#print axioms CertifiedSieve.Join.pair_reconstruction_preserves
#print axioms CertifiedSieve.Join.pair_reconstruction_exact_of_fiber_rectangular
#print axioms CertifiedSieve.Join.fiber_rectangular_of_key_determines_left
#print axioms CertifiedSieve.Join.fiber_rectangular_of_key_determines_right
#print axioms CertifiedSieve.Join.joinRowCounted_spec
#print axioms CertifiedSieve.Join.joinCounted_spec
#print axioms CertifiedSieve.Join.joinRow_length
#print axioms CertifiedSieve.Join.bucketSize_le_length
#print axioms CertifiedSieve.Join.join_length_eq_bucket_sum
#print axioms CertifiedSieve.Join.join_length_le_bucket_bound
#print axioms CertifiedSieve.Join.join_length_le_product
#print axioms CertifiedSieve.Join.shared_key_preserves_correlation_example
#print axioms CertifiedSieve.Join.singleton_key_fibers_example
#print axioms CertifiedSieve.Join.incompatible_within_key_example
#print axioms CertifiedSieve.Join.reconstruction_can_repeat_records
