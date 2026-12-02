module

public import DoubleDigits.Layers
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DoubleDigits.ExactCounts
variable {A : Type} {t : ℕ}

def split (p : Fin t ⊕ A → Prop) (dummies : ∀ d, p (.inl d)) :
    {z // p z} ≃ (Fin t ⊕ {a : A // p (.inr a)}) where
  toFun z := match z with
    | ⟨.inl d,_⟩ => .inl d
    | ⟨.inr a,h⟩ => .inr ⟨a,h⟩
  invFun z := match z with
    | .inl d => ⟨.inl d,dummies d⟩
    | .inr a => ⟨.inr a.val,a.property⟩
  left_inv := by rintro ⟨d|a,h⟩ <;> rfl
  right_inv := by rintro (d|⟨a,h⟩) <;> rfl

theorem exact_iff [Fintype A] (p : Fin t ⊕ A → Prop) (h : ∀ d, p (.inl d)) :
    Nat.card {z // p z} = t ↔ ∀ a, ¬ p (.inr a) := by
  classical
  rw [Nat.card_congr (split p h),Nat.card_sum]
  simp only [Nat.card_fin,Nat.add_eq_left]
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff]
  exact ⟨fun e a ha => e.false ⟨a,ha⟩,fun f => ⟨fun a => f a.val a.property⟩⟩

def layers (t : ℕ) : ℕ → (List (Fin t ⊕ A) → Prop) → Prop
  | 0, p => p []
  | n+1, p => Nat.card {z : Fin t ⊕ A // layers t n (fun zs => p (z::zs))} = t

def onlyDummies (zs : List (Fin t ⊕ A)) := ∀ z ∈ zs, ∃ d : Fin t, z = .inl d

def guard (p : List A → Prop) : List (Fin t ⊕ A) → Prop
  | [] => p []
  | .inl _ :: zs => onlyDummies zs
  | .inr a :: zs => guard (fun xs => p (a::xs)) zs

theorem dead (ht : 0<t) (n : ℕ) : ¬ layers (A := A) t n (fun _ => False) := by
  induction n with
  | zero => exact id
  | succ n ih =>
    have empty : IsEmpty {z : Fin t ⊕ A // layers t n (fun _ => False)} :=
      ⟨fun z => ih z.property⟩
    change ¬ Nat.card {z : Fin t ⊕ A // layers t n (fun _ => False)} = t
    simp [Nat.ne_of_lt ht]

theorem dummies_succeed [Fintype A] (ht : 0<t) (n : ℕ) :
    layers (A := A) t n onlyDummies := by
  induction n with
  | zero => simp [layers,onlyDummies]
  | succ n ih =>
    change Nat.card {z : Fin t ⊕ A // layers t n (fun zs => onlyDummies (z::zs))} = t
    apply (exact_iff _ (fun d => ?_)).mpr
    · intro a
      have he : (fun zs : List (Fin t ⊕ A) => onlyDummies (.inr a::zs)) = (fun _ => False) := by
        funext zs; simp [onlyDummies]
      rw [he]
      exact dead ht n
    · have he : (fun zs : List (Fin t ⊕ A) => onlyDummies (.inl d::zs)) = onlyDummies := by
        funext zs; simp [onlyDummies]
      rw [he]
      exact ih

theorem guarded_exact_layers [Fintype A] (ht : 0<t) (n : ℕ) (p : List A → Prop) :
    layers t n (guard p) ↔ Layers.alternating n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change (Nat.card {z : Fin t ⊕ A // layers t n (fun zs => guard p (z::zs))} = t) ↔
      ∀ a, ¬ Layers.alternating n (fun xs => p (a::xs))
    rw [exact_iff _ (fun _ => dummies_succeed ht n)]
    exact forall_congr' (fun a => not_congr (ih (fun xs => p (a::xs))))

end DoubleDigits.ExactCounts
