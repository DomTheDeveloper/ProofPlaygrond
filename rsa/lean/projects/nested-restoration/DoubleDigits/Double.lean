module

public import DoubleDigits.Tables
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DoubleDigits
open BinaryMultiplication

namespace Guard
variable {X Y G : Type} (S : Tables (X ⊕ Y) G (Fin 3))

/-- A local system for the counterexamples to a quantified predicate. -/
def rejects (x : X → Bool) (y : Y → Bool) : Prop :=
  ∀ g, S.ok g (fun j => Sum.elim x y (S.wire g j))

/-- One tag bit enables all original tables. When the tag is off, the inner
    variables are forced to zero, producing one baseline for each outer input. -/
def guarded : Tables ((X ⊕ Y) ⊕ Unit) (G ⊕ Y) (Option (Fin 3)) where
  wire
    | _, none => .inr ()
    | .inl g, some j => .inl (S.wire g j)
    | .inr y, some _ => .inl (.inr y)
  ok
    | .inl g, t => t none = true → S.ok g (fun j => t (some j))
    | .inr _, t => t none = false → t (some 0) = false

abbrev Counter (x : X → Bool) := {y : Y → Bool // rejects S x y}
abbrev ReadX (a : ((X ⊕ Y) ⊕ Unit) → Bool) := fun x : X => a (.inl (.inl x))
abbrev ReadY (a : ((X ⊕ Y) ⊕ Unit) → Bool) := fun y : Y => a (.inl (.inr y))

theorem guarded_iff (a : ((X ⊕ Y) ⊕ Unit) → Bool) :
    (∀ g, (guarded S).ok g (fun j => a ((guarded S).wire g j))) ↔
    ((a (.inr ()) = true → rejects S (ReadX a) (ReadY a)) ∧
     (a (.inr ()) = false → ∀ y, ReadY a y = false)) := by
  have e (v : X ⊕ Y) : Sum.elim (ReadX a) (ReadY a) v = a (.inl v) := by cases v <;> rfl
  constructor
  · intro h
    refine ⟨fun ht g => ?_, fun ht y => h (.inr y) ht⟩
    simpa only [e,guarded] using (h (.inl g) ht)
  · rintro ⟨h,k⟩ (g|y)
    · intro ht
      have hg := h ht g
      simpa only [e,guarded] using hg
    · exact fun ht => k ht y

def assignment (x : X → Bool) (w : Option (Counter S x)) : ((X ⊕ Y) ⊕ Unit) → Bool
  | .inl (.inl i) => x i
  | .inl (.inr j) => match w with | none => false | some y => y.val j
  | .inr () => w.isSome

theorem assignment_valid (x : X → Bool) (w : Option (Counter S x)) :
    ∀ g, (guarded S).ok g (fun j => assignment S x w ((guarded S).wire g j)) := by
  apply (guarded_iff S _).mpr
  cases w with
  | none => exact ⟨by simp [assignment],fun _ _ => rfl⟩
  | some y => exact ⟨fun _ => y.property,by simp [assignment]⟩

abbrev ModelFiber (x : X → Bool) := {a : (guarded S).Model // ReadX a.val = x}

def readBack (x : X → Bool) (a : ModelFiber S x) : Option (Counter S x) :=
  if ht : a.val.val (.inr ()) = true then
    some ⟨ReadY a.val.val,by
      have h := ((guarded_iff S _).mp a.val.property).1 ht
      simpa only [a.property] using h⟩
  else none

def baselineEquiv (x : X → Bool) : Option (Counter S x) ≃ ModelFiber S x where
  toFun w := ⟨⟨assignment S x w, assignment_valid S x w⟩, rfl⟩
  invFun := readBack S x
  left_inv w := by
    cases w with
    | none => rfl
    | some y =>
      simp only [readBack,assignment]
      exact congrArg some (Subtype.ext rfl)
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change assignment S x (readBack S x a) v = a.val.val v
    rcases v with (i|j)|⟨⟩
    · exact (congrFun a.property i).symm
    · cases ht : a.val.val (.inr ()) with
      | false =>
        have hz := ((guarded_iff S _).mp a.val.property).2 ht j
        simpa [readBack,ht,assignment] using hz.symm
      | true => simp [readBack,ht,assignment,ReadY]
    · cases ht : a.val.val (.inr ()) <;> simp [readBack,ht,assignment]

variable {m n : ℕ} (rows : (guarded S).Row ≃ Fin m) (cols : (guarded S).Column ≃ Fin n)

noncomputable abbrev matrix := (guarded S).instanceOf rows cols
def marked (x : X) : Fin n := cols ((guarded S).positive (.inl (.inl x)))

theorem distinct_marked : Function.Injective (marked S cols) := by
  intro a b h
  have h' := cols.injective h
  have e := congrArg Sigma.fst h'
  simpa [Tables.positive] using e

/-- All stages preserve the actual visible choice bits, even after the outer
    assignment is fixed. -/
noncomputable def puzzleEquiv (x : X → Bool) :
    Option (Counter S x) ≃ Fiber (I := matrix S rows cols) (marked S cols) x :=
  (baselineEquiv S x).trans
    ((restrictEquiv ((guarded S).coverEquiv rows cols) (fun a => ReadX a.val)
      (fun a i => a.val (marked S cols i))
      (fun a => funext (fun i => (guarded S).positive_bit rows cols a (.inl (.inl i)))) x).trans
      (markedEquiv (matrix S rows cols) (marked S cols) x))

def ExactlyOne (A : Type) : Prop := ∃ a : A, ∀ b : A, b = a

theorem unique_equiv {A B : Type} (e : A ≃ B) : ExactlyOne A ↔ ExactlyOne B := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e a,fun b => by rw [← e.apply_symm_apply b,ha (e.symm b)]⟩
  · rintro ⟨b,hb⟩
    exact ⟨e.symm b,fun a => by rw [← e.symm_apply_apply a,hb (e a)]⟩

theorem optional_unique {A : Type} : ExactlyOne (Option A) ↔ ∀ _ : A, False := by
  constructor
  · rintro ⟨b,hb⟩ a
    exact Option.some_ne_none a ((hb (some a)).trans (hb none).symm)
  · intro h
    refine ⟨none,?_⟩
    rintro (_|a)
    · rfl
    · exact (h a).elim

theorem unique_fiber_iff (x : X → Bool) :
    ExactlyOne (Fiber (I := matrix S rows cols) (marked S cols) x) ↔
    ∀ y, ¬ rejects S x y := by
  rw [← unique_equiv (puzzleEquiv S rows cols x),optional_unique]
  exact ⟨fun h y hy => h ⟨y,hy⟩,fun h y => h y.val y.property⟩

theorem double_restoration_iff :
    (∃ x, ExactlyOne (Fiber (I := matrix S rows cols) (marked S cols) x)) ↔
    ∃ x, ∀ y, ¬ rejects S x y :=
  exists_congr (unique_fiber_iff S rows cols)

theorem completions_per_assignment [Fintype Y] (x : X → Bool) :
    Nat.card (Fiber (I := matrix S rows cols) (marked S cols) x) =
      Nat.card (Counter S x) + 1 := by
  classical
  let : Fintype (Counter S x) := Fintype.ofFinite _
  rw [← Nat.card_congr (puzzleEquiv S rows cols x)]
  simp [Nat.card_eq_fintype_card]

end Guard
end DoubleDigits
