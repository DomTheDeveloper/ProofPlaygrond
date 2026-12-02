module

public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace DoubleDigits.Automata

structure Scanner (B Q : Type) where
  start : Q
  step : Q → B → Q
  accept : Q → Bool

def Scanner.run {B Q : Type} (M : Scanner B Q) (q : Q) : List B → Q
  | [] => q
  | b::bs => M.run (M.step q b) bs

variable {A B Q : Type} (M : Scanner B Q) (E : A → Type) [∀ a, Fintype (E a)]
  (emit : (a : A) → E a → B)

/-- A witness is a sequence of actual letter refinements accepted by the lower scanner. -/
def Witness (q : Q) : List A → Type
  | [] => if M.accept q then Unit else Empty
  | a::w => (e : E a) × Witness (M.step q (emit a e)) w

instance witnessFinite (q : Q) (w : List A) : Finite (Witness M E emit q w) := by
  induction w generalizing q with
  | nil => unfold Witness; split <;> infer_instance
  | cons a w ih =>
    change Finite ((e : E a) × Witness M E emit (M.step q (emit a e)) w)
    let all : ∀ e : E a, Finite (Witness M E emit (M.step q (emit a e)) w) := fun e => ih _
    infer_instance

def count (q : Q) : List A → ℕ
  | [] => (M.accept q).toNat
  | a::w => ∑ e : E a, count (M.step q (emit a e)) w

theorem count_is_card (q : Q) (w : List A) :
    count M E emit q w = Nat.card (Witness M E emit q w) := by
  classical
  induction w generalizing q with
  | nil => cases h : M.accept q <;> simp [count,Witness,h]
  | cons a w ih =>
    change (∑ e : E a, count M E emit (M.step q (emit a e)) w) =
      Nat.card ((e : E a) × Witness M E emit (M.step q (emit a e)) w)
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl (fun e _ => ih _)

private theorem sum_cap {T : Type} (cap : ℕ) (s : Finset T) (f : T → ℕ) :
    min cap (∑ t ∈ s, min cap (f t)) = min cap (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    omega

abbrev Vector (cap : ℕ) (Q : Type) := Q → Fin (cap+1)

def advance (cap : ℕ) (a : A) (v : Vector cap Q) : Vector cap Q := fun q =>
  ⟨min cap (∑ e : E a, (v (M.step q (emit a e))).val), by omega⟩

def accepting (cap : ℕ) : Vector cap Q := fun q => ⟨min cap (M.accept q).toNat,by omega⟩

def sweep (cap : ℕ) (w : List A) (v : Vector cap Q) := w.foldr (advance M E emit cap) v

theorem sweep_correct (cap : ℕ) (w : List A) (q : Q) :
    (sweep M E emit cap w (accepting M cap) q).val = min cap (count M E emit q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change min cap (∑ e : E a, (sweep M E emit cap w (accepting M cap) (M.step q (emit a e))).val) =
      min cap (∑ e : E a, count M E emit (M.step q (emit a e)) w)
    simp only [ih]
    exact sum_cap cap _ _

/-- Prefixes act on vectors of capped suffix counts. The function space is finite
    whenever the original state space is finite, independently of word length. -/
def lift (cap : ℕ) (test : Fin (cap+1) → Bool) : Scanner A (Vector cap Q → Vector cap Q) :=
  ⟨id,fun f a => f ∘ advance M E emit cap a,fun f => test (f (accepting M cap) M.start)⟩

theorem lift_run (cap : ℕ) (test : Fin (cap+1) → Bool) (f : Vector cap Q → Vector cap Q)
    (w : List A) (v : Vector cap Q) :
    (lift M E emit cap test).run f w v = f (sweep M E emit cap w v) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => exact ih (f ∘ advance M E emit cap a)

theorem lift_exact (t : ℕ) (w : List A) :
    let D := lift M E emit (t+1) (fun c => decide (c.val=t))
    D.accept (D.run D.start w) = true ↔ Nat.card (Witness M E emit M.start w) = t := by
  dsimp only
  change decide (((lift M E emit (t+1) _).run id w (accepting M (t+1)) M.start).val = t) = true ↔ _
  rw [lift_run]
  simp only [id_eq,sweep_correct,decide_eq_true_eq,count_is_card]
  omega

theorem lift_unique (w : List A) :
    let D := lift M E emit 2 (fun c => decide (c.val=1))
    D.accept (D.run D.start w) = true ↔ Nat.card (Witness M E emit M.start w) = 1 :=
  lift_exact M E emit 1 w

theorem lift_exists (w : List A) :
    let D := lift M E emit 1 (fun c => decide (0<c.val))
    D.accept (D.run D.start w) = true ↔ 0 < Nat.card (Witness M E emit M.start w) := by
  dsimp only
  change decide (0 < ((lift M E emit 1 _).run id w (accepting M 1) M.start).val) = true ↔ _
  rw [lift_run]
  simp only [id_eq,sweep_correct,decide_eq_true_eq,count_is_card]
  omega

theorem lifted_finite (cap : ℕ) [Finite Q] : Finite (Vector cap Q → Vector cap Q) := inferInstance

end DoubleDigits.Automata
