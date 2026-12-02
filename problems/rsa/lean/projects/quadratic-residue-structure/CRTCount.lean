module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Group.Even
public import Mathlib.Tactic

/-!
# Exact CRT set cardinalities and translation invariance

These finite-set identities describe modular information. They do not construct
integer factors or bound the cost of enumerating the represented sets.
-/

@[expose] public section

namespace QuadraticResidueStructure

noncomputable section

/-- Transport a Cartesian product of supplied residue sets through CRT. -/
def crtSet {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) : Finset (ZMod (m * n)) :=
  (A.product B).map (ZMod.chineseRemainder coprime).symm.toEquiv.toEmbedding

theorem mem_crtSet {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) (x : ZMod (m * n)) :
    x ∈ crtSet coprime A B ↔
      (ZMod.chineseRemainder coprime x).1 ∈ A ∧
      (ZMod.chineseRemainder coprime x).2 ∈ B := by
  simp [crtSet, Finset.mem_map_equiv]

theorem card_crtSet {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    (crtSet coprime A B).card = A.card * B.card := by
  simp [crtSet]

/-- A complete explicit list has at least as many entries as the represented
CRT set. This is an output-size statement, not a bound on implicit evaluators. -/
theorem crt_enumeration_length {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) (xs : List (ZMod (m * n)))
    (complete : ∀ x ∈ crtSet coprime A B, x ∈ xs) :
    A.card * B.card ≤ xs.length := by
  classical
  have included : crtSet coprime A B ⊆ xs.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (complete x hx)
  have bound := (Finset.card_le_card included).trans xs.toFinset_card_le
  simpa only [card_crtSet] using bound

theorem crt_nodup_enumeration_length {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) (xs : List (ZMod (m * n)))
    (nodup : xs.Nodup) (exact_membership : ∀ x, x ∈ xs ↔ x ∈ crtSet coprime A B) :
    xs.length = A.card * B.card := by
  classical
  have equal : xs.toFinset = crtSet coprime A B := by
    ext x
    simpa only [List.mem_toFinset] using exact_membership x
  rw [← List.toFinset_card_of_nodup nodup, equal, card_crtSet]

theorem crtSet_nonempty_iff {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n)) :
    (crtSet coprime A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty := by
  simp [crtSet]

/-- Nonempty product predicates have exactly their componentwise symmetries.
The nonemptiness hypotheses exclude the constantly false product predicate. -/
theorem product_invariance_iff {α β : Type*} (P : α → Prop) (Q : β → Prop)
    (f : α → α) (g : β → β) (nonemptyP : ∃ x, P x) (nonemptyQ : ∃ y, Q y) :
    (∀ x y, (P (f x) ∧ Q (g y)) ↔ (P x ∧ Q y)) ↔
      (∀ x, P (f x) ↔ P x) ∧ (∀ y, Q (g y) ↔ Q y) := by
  rcases nonemptyP with ⟨x₀, hx₀⟩
  rcases nonemptyQ with ⟨y₀, hy₀⟩
  constructor
  · intro h
    have hf₀ := ((h x₀ y₀).mpr ⟨hx₀, hy₀⟩).1
    have hg₀ := ((h x₀ y₀).mpr ⟨hx₀, hy₀⟩).2
    constructor
    · intro x
      exact ⟨fun hx => ((h x y₀).mp ⟨hx, hg₀⟩).1,
        fun hx => ((h x y₀).mpr ⟨hx, hy₀⟩).1⟩
    · intro y
      exact ⟨fun hy => ((h x₀ y).mp ⟨hf₀, hy⟩).2,
        fun hy => ((h x₀ y).mpr ⟨hx₀, hy⟩).2⟩
  · rintro ⟨hP, hQ⟩ x y
    exact and_congr (hP x) (hQ y)

theorem crt_translation_iff {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n))
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) (h : ZMod (m * n)) :
    (∀ x, x + h ∈ crtSet coprime A B ↔ x ∈ crtSet coprime A B) ↔
      (∀ x, x + (ZMod.chineseRemainder coprime h).1 ∈ A ↔ x ∈ A) ∧
      (∀ y, y + (ZMod.chineseRemainder coprime h).2 ∈ B ↔ y ∈ B) := by
  let e := ZMod.chineseRemainder coprime
  rw [← product_invariance_iff (fun x => x ∈ A) (fun y => y ∈ B)
    (fun x => x + (e h).1) (fun y => y + (e h).2) nonemptyA nonemptyB]
  constructor
  · intro invariant x y
    have hi := invariant (e.symm (x, y))
    simpa [mem_crtSet, e, map_add] using hi
  · intro invariant x
    have hi := invariant (e x).1 (e x).2
    simpa [mem_crtSet, e, map_add] using hi

theorem isSquare_ringEquiv_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) : IsSquare (e x) ↔ IsSquare x := by
  constructor
  · intro h
    simpa using h.map e.symm
  · intro h
    exact h.map e

theorem crt_translation_iff_zero {m n : Nat} (coprime : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n))
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty)
    (rigidA : ∀ h, (∀ x, x + h ∈ A ↔ x ∈ A) ↔ h = 0)
    (rigidB : ∀ h, (∀ x, x + h ∈ B ↔ x ∈ B) ↔ h = 0)
    (h : ZMod (m * n)) :
    (∀ x, x + h ∈ crtSet coprime A B ↔ x ∈ crtSet coprime A B) ↔ h = 0 := by
  rw [crt_translation_iff coprime A B nonemptyA nonemptyB, rigidA, rigidB]
  constructor
  · rintro ⟨hm, hn⟩
    apply (ZMod.chineseRemainder coprime).injective
    exact (Prod.ext hm hn).trans (map_zero (ZMod.chineseRemainder coprime)).symm
  · intro hz
    subst h
    simp

theorem isSquare_pair_iff {R S : Type*} [Mul R] [Mul S] (x : R) (y : S) :
    IsSquare (x, y) ↔ IsSquare x ∧ IsSquare y := by
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    exact ⟨⟨u, congrArg Prod.fst h⟩, ⟨v, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨(u, v), Prod.ext hu hv⟩

theorem crt_square_iff {m n : Nat} (coprime : m.Coprime n)
    (K x : ZMod (m * n)) :
    IsSquare (x ^ 2 - 4 * K) ↔
      IsSquare ((ZMod.chineseRemainder coprime x).1 ^ 2 -
        4 * (ZMod.chineseRemainder coprime K).1) ∧
      IsSquare ((ZMod.chineseRemainder coprime x).2 ^ 2 -
        4 * (ZMod.chineseRemainder coprime K).2) := by
  rw [← isSquare_ringEquiv_iff (ZMod.chineseRemainder coprime)]
  have hfour : ZMod.chineseRemainder coprime (4 : ZMod (m * n)) =
      (4 : ZMod m × ZMod n) := map_natCast (ZMod.chineseRemainder coprime) 4
  rw [map_sub, map_pow, map_mul, hfour]
  exact isSquare_pair_iff _ _

/-- Exact square acceptance in the finite residue ring; zero is included. -/
def residueSquareSet (m : Nat) [NeZero m] (K : ZMod m) : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter (fun x => IsSquare (x ^ 2 - 4 * K))

theorem mem_residueSquareSet (m : Nat) [NeZero m] (K x : ZMod m) :
    x ∈ residueSquareSet m K ↔ IsSquare (x ^ 2 - 4 * K) := by
  classical
  simp [residueSquareSet]

theorem residueSquareSet_crt {m n : Nat} [NeZero m] [NeZero n]
    (coprime : m.Coprime n) (K : ZMod (m * n)) :
    residueSquareSet (m * n) K = crtSet coprime
      (residueSquareSet m (ZMod.chineseRemainder coprime K).1)
      (residueSquareSet n (ZMod.chineseRemainder coprime K).2) := by
  ext x
  simp only [mem_residueSquareSet, mem_crtSet]
  exact crt_square_iff coprime K x

theorem residueSquareSet_nonempty (m : Nat) [NeZero m] (K : ZMod m) :
    (residueSquareSet m K).Nonempty := by
  refine ⟨K + 1, (mem_residueSquareSet m K (K + 1)).mpr ?_⟩
  exact ⟨K - 1, by ring⟩

theorem card_residueSquareSet_crt {m n : Nat} [NeZero m] [NeZero n]
    (coprime : m.Coprime n) (K : ZMod (m * n)) :
    (residueSquareSet (m * n) K).card =
      (residueSquareSet m (ZMod.chineseRemainder coprime K).1).card *
      (residueSquareSet n (ZMod.chineseRemainder coprime K).2).card := by
  rw [residueSquareSet_crt coprime K, card_crtSet]

/-- A period of exact modular square acceptance, as a proposition. -/
def SquareTranslationPeriod (m : Nat) (K h : ZMod m) : Prop :=
  ∀ x, IsSquare ((x + h) ^ 2 - 4 * K) ↔ IsSquare (x ^ 2 - 4 * K)

theorem square_period_zero (m : Nat) (K : ZMod m) :
    SquareTranslationPeriod m K 0 := by
  simp [SquareTranslationPeriod]

theorem square_period_crt_iff_zero {m n : Nat} [NeZero m] [NeZero n]
    (coprime : m.Coprime n) (K : ZMod (m * n))
    (rigidM : ∀ h, SquareTranslationPeriod m
      (ZMod.chineseRemainder coprime K).1 h ↔ h = 0)
    (rigidN : ∀ h, SquareTranslationPeriod n
      (ZMod.chineseRemainder coprime K).2 h ↔ h = 0)
    (h : ZMod (m * n)) : SquareTranslationPeriod (m * n) K h ↔ h = 0 := by
  have hm : ∀ j, (∀ x, x + j ∈ residueSquareSet m
      (ZMod.chineseRemainder coprime K).1 ↔
      x ∈ residueSquareSet m (ZMod.chineseRemainder coprime K).1) ↔ j = 0 := by
    simpa only [mem_residueSquareSet, SquareTranslationPeriod] using rigidM
  have hn : ∀ j, (∀ x, x + j ∈ residueSquareSet n
      (ZMod.chineseRemainder coprime K).2 ↔
      x ∈ residueSquareSet n (ZMod.chineseRemainder coprime K).2) ↔ j = 0 := by
    simpa only [mem_residueSquareSet, SquareTranslationPeriod] using rigidN
  have result := crt_translation_iff_zero coprime _ _
    (residueSquareSet_nonempty m _) (residueSquareSet_nonempty n _) hm hn h
  rw [← residueSquareSet_crt coprime K] at result
  simpa only [mem_residueSquareSet, SquareTranslationPeriod] using result

end

end QuadraticResidueStructure
