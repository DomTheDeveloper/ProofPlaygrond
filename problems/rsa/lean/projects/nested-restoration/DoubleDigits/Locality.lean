module

public import BinaryMultiplication.Results
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace DoubleDigits.Locality
variable {X Y : Type}

/-- Feasible values in a single source coordinate. -/
def Values (A : Set (X → Bool)) (i : X) := {b : Bool // ∃ a : A, a.val i = b}

def valueAt {A : Set (X → Bool)} (a : A) (i : X) : Values A i :=
  ⟨a.val i,⟨a,rfl⟩⟩

/-- The data in Chapman et al., Definition 6, for Boolean domains. -/
structure Local (A : Set (X → Bool)) (B : Set (Y → Bool)) where
  bij : A ≃ B
  block : X → Set Y
  separate : ∀ {i j y}, y ∈ block i → y ∈ block j → i=j
  read : (i : X) → Values A i → block i → Bool
  injective : ∀ i, Function.Injective (read i)
  agree : ∀ (a : A) i (y : block i), (bij a).val y.val = read i (valueAt a i) y

def Varies (A : Set (X → Bool)) (i : X) :=
  ∃ a b : A, a.val i ≠ b.val i

theorem varying_target {A : Set (X → Bool)} {B : Set (Y → Bool)}
    (h : Local A B) {i : X} (hi : Varies A i) :
    ∃ y ∈ h.block i, Varies B y := by
  classical
  obtain ⟨a,b,hab⟩ := hi
  by_contra! bad
  have e : h.read i (valueAt a i) = h.read i (valueAt b i) := by
    funext y
    rw [← h.agree a i,← h.agree b i]
    by_contra ne
    exact (bad y.val y.property) ⟨h.bij a,h.bij b,ne⟩
  exact hab (congrArg Subtype.val (h.injective i e))

theorem dimension_obstruction [Fintype X] [Fintype Y]
    {A : Set (X → Bool)} {B : Set (Y → Bool)} (h : Local A B) :
    Nat.card {i // Varies A i} ≤ Nat.card {j // Varies B j} := by
  classical
  let f (i : {i // Varies A i}) : {j // Varies B j} :=
    ⟨(varying_target h i.property).choose,(varying_target h i.property).choose_spec.2⟩
  have hf (i : {i // Varies A i}) : (f i).val ∈ h.block i.val := (varying_target h i.property).choose_spec.1
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply h.separate (hf a)
    rw [e]
    exact hf b
  exact Nat.card_le_card_of_injective _ inj

/-- One homogeneous parity equation, in its original three coordinates. -/
def plane : Set (Fin 3 → Bool) := {v | v 2 = xor (v 0) (v 1)}
def free : Set (Fin 2 → Bool) := Set.univ

def extend (u v : Bool) : plane :=
  ⟨(fun i : Fin 3 => if i.val=0 then u else if i.val=1 then v else xor u v),rfl⟩

def eliminate : plane ≃ free where
  toFun v := ⟨(fun i : Fin 2 => if i.val=0 then v.val 0 else v.val 1),Set.mem_univ _⟩
  invFun w := extend (w.val 0) (w.val 1)
  left_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact v.property.symm
  right_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem plane_varies (i : Fin 3) : Varies plane i := by
  fin_cases i
  · exact ⟨extend false false,extend true false,by decide⟩
  · exact ⟨extend false false,extend false true,by decide⟩
  · exact ⟨extend false false,extend true false,by decide⟩

theorem elimination_not_local : ¬ Nonempty (Local plane free) := by
  classical
  rintro ⟨h⟩
  have d := dimension_obstruction h
  have hs : Nat.card {i // Varies plane i} = 3 := by
    have e : {i // Varies plane i} ≃ Fin 3 :=
      ⟨Subtype.val,fun i => ⟨i,plane_varies i⟩,fun _ => rfl,fun _ => rfl⟩
    simpa using Nat.card_congr e
  have ht : Nat.card {i // Varies free i} ≤ 2 := by
    simpa using Nat.card_le_card_of_injective (fun i : {i // Varies free i} => i.val) Subtype.val_injective
  omega

/-- The same three-dimensional ambient space after an invertible basis change. -/
def normalForm : Set (Fin 3 → Bool) := {v | v 2 = false}

def embedFree : free ≃ normalForm where
  toFun w := ⟨fun i => if i.val=0 then w.val 0 else if i.val=1 then w.val 1 else false,rfl⟩
  invFun w := ⟨(fun i : Fin 2 => if i.val=0 then w.val 0 else w.val 1),Set.mem_univ _⟩
  left_inv v := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact v.property.symm

def eliminateSquare : plane ≃ normalForm := eliminate.trans embedFree

theorem normal_form_not_local : ¬ Nonempty (Local plane normalForm) := by
  classical
  rintro ⟨h⟩
  have d := dimension_obstruction h
  have e : {i // Varies plane i} ≃ Fin 3 :=
    ⟨Subtype.val,fun i => ⟨i,plane_varies i⟩,fun _ => rfl,fun _ => rfl⟩
  have hs : Nat.card {i // Varies plane i} = 3 := by simpa using Nat.card_congr e
  have top : ¬Varies normalForm 2 := by
    rintro ⟨a,b,ne⟩
    exact ne (a.property.trans b.property.symm)
  have lt (i : {i // Varies normalForm i}) : i.val.val < 2 := by
    have hi := i.val.isLt
    by_contra! bad
    have eqn : i.val = 2 := Fin.ext (by change i.val.val = 2; omega)
    exact top (eqn ▸ i.property)
  let f (i : {i // Varies normalForm i}) : Fin 2 := ⟨i.val.val,lt i⟩
  have inj : Function.Injective f := by
    intro a b he
    have val : (f a).val=(f b).val := congrArg (fun j : Fin 2 => j.val) he
    exact Subtype.ext (Fin.ext val)
  have ht : Nat.card {i // Varies normalForm i} ≤ 2 := by
    simpa using Nat.card_le_card_of_injective f inj
  omega

end DoubleDigits.Locality
