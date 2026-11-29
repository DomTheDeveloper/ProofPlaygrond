module

public import DoubleDigits.DigitScanner

@[expose] public section

namespace DoubleDigits.Nested
open DoubleDigits.Automata
open DoubleDigits.Addition

/-- Count all independent per-letter refinements on which the predicate holds. -/
def ways {A B : Type} (E : A → Type) [∀ a, Fintype (E a)] (emit : (a : A) → E a → B)
    (p : List B → Bool) : List A → ℕ
  | [] => (p []).toNat
  | a::w => ∑ e : E a, ways E emit (fun tail => p (emit a e :: tail)) w

def regular {A : Type} (p : List A → Bool) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : Scanner A Q), ∀ w, M.accept (M.run M.start w) = p w

theorem ways_run {A B Q : Type} (M : Scanner B Q) (E : A → Type) [∀ a, Fintype (E a)]
    (emit : (a : A) → E a → B) (q : Q) (w : List A) :
    ways E emit (fun u => M.accept (M.run q u)) w = count M E emit q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [ways,count,Scanner.run]
    exact Finset.sum_congr rfl (fun e _ => ih _)

def testCount : Option ℕ → ℕ → Bool
  | none, c => decide (0<c)
  | some t, c => decide (c=t)

theorem project_regular {A B : Type} (E : A → Type) [∀ a, Fintype (E a)]
    (emit : (a : A) → E a → B) (test : Option ℕ) {p : List B → Bool} (hp : regular p) :
    regular (fun w => testCount test (ways E emit p w)) := by
  obtain ⟨Q,finiteQ,M,h⟩ := hp
  let _ := finiteQ
  have hw (w : List A) : ways E emit p w = Nat.card (Witness M E emit M.start w) := by
    rw [← funext h, ways_run, count_is_card]
  cases test with
  | none =>
    refine ⟨_,lifted_finite (Q := Q) 1,lift M E emit 1 (fun v => decide (0<v.val)),?_⟩
    intro w
    apply Bool.eq_iff_iff.mpr
    simpa only [testCount,decide_eq_true_eq,hw] using lift_exists M E emit w
  | some t =>
    refine ⟨_,lifted_finite (Q := Q) (t+1),lift M E emit (t+1) (fun v => decide (v.val=t)),?_⟩
    intro w
    apply Bool.eq_iff_iff.mpr
    simpa only [testCount,decide_eq_true_eq,hw] using lift_exact M E emit t w

/-- A quantifier list is stored outside first. None means existence; some t means exactly t. -/
def evaluate {A : Type} (E : ℕ → A → Type) [∀ i a, Fintype (E i a)]
    (emit : (i : ℕ) → (a : A) → E i a → A) (base : List A → Bool) :
    List (ℕ × Option ℕ) → List A → Bool
  | [] => base
  | (i,t)::rest => fun w => testCount t (ways (E i) (emit i) (evaluate E emit base rest) w)

theorem nested_regular {A : Type} (E : ℕ → A → Type) [∀ i a, Fintype (E i a)]
    (emit : (i : ℕ) → (a : A) → E i a → A) {base : List A → Bool}
    (hb : regular base) (blocks : List (ℕ × Option ℕ)) : regular (evaluate E emit base blocks) := by
  induction blocks with
  | nil => exact hb
  | cons it rest ih => exact project_regular (E it.1) (emit it.1) it.2 ih

def decodeWord {A B : Type} (read : A → Option B) : List A → Option (List B)
  | [] => some []
  | a::w => (read a).bind fun b => (decodeWord read w).map (b :: ·)

def decodeScanner {A B Q : Type} (M : Scanner B Q) (read : A → Option B) : Scanner A (Option Q) :=
  ⟨some M.start,fun q a => q.bind fun s => (read a).map (M.step s), fun q => q.elim false M.accept⟩

theorem decode_run {A B Q : Type} (M : Scanner B Q) (read : A → Option B)
    (q : Option Q) (w : List A) :
    (decodeScanner M read).run q w = q.bind (fun s => (decodeWord read w).map (M.run s)) := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons a w ih =>
    rw [Scanner.run,ih]
    cases q with
    | none => rfl
    | some s =>
      cases ha : read a <;> simp [decodeScanner,decodeWord,ha]
      cases hd : decodeWord read w <;> rfl

inductive Cell (n : ℕ)
  | given (d : Fin n)
  | hole (level : ℕ)

def cellChoices {n : ℕ} (i : ℕ) : Cell n → Type
  | .given _ => Unit
  | .hole j => if j=i then Fin n else Unit

instance {n : ℕ} (i : ℕ) (c : Cell n) : Fintype (cellChoices i c) := by
  cases c with
  | given => exact inferInstanceAs (Fintype Unit)
  | hole j =>
    by_cases h : j=i
    · simpa [cellChoices,h] using (inferInstance : Fintype (Fin n))
    · simpa [cellChoices,h] using (inferInstance : Fintype Unit)

def fillCell {n : ℕ} (i : ℕ) : (c : Cell n) → cellChoices i c → Cell n
  | .given d, _ => .given d
  | .hole j, e => if h : j=i then .given (by simpa [cellChoices,h] using e) else .hole j

structure TypedColumn (n : ℕ) where
  x : Cell n
  y : Cell n
  z : Cell n
  leading : Bool × Bool × Bool

def choices {n : ℕ} (i : ℕ) (d : TypedColumn n) :=
  cellChoices i d.x × cellChoices i d.y × cellChoices i d.z

instance {n : ℕ} (i : ℕ) (d : TypedColumn n) : Fintype (choices i d) := by
  unfold choices
  infer_instance

def fill {n : ℕ} (i : ℕ) (d : TypedColumn n) (e : choices i d) : TypedColumn n :=
  ⟨fillCell i d.x e.1,fillCell i d.y e.2.1,fillCell i d.z e.2.2,d.leading⟩

def readCell {n : ℕ} (leading : Bool) : Cell n → Option (Fin n)
  | .hole _ => none
  | .given d => if leading && d.val == 0 then none else some d

def readColumn {n : ℕ} (d : TypedColumn n) : Option (Column n) := do
  let x ← readCell d.leading.1 d.x
  let y ← readCell d.leading.2.1 d.y
  let z ← readCell d.leading.2.2 d.z
  return ⟨x,y,z⟩

def completed {n : ℕ} (w : List (TypedColumn n)) : Bool :=
  (decodeWord readColumn w).elim false (fun cs => decide (word Column.x cs + word Column.y cs = word Column.z cs))

/-- Every explicit list of quantifiers over actual typed numeral cells has a finite
    scanner, with the reference semantics using whole-number addition at the leaves. -/
theorem typed_addition_regular {n : ℕ} (hn : 2 ≤ n) (blocks : List (ℕ × Option ℕ)) :
    regular (evaluate (choices (n := n)) fill completed blocks) := by
  apply nested_regular
  refine ⟨_,inferInstanceAs (Finite (Option (Finset Bool))),decodeScanner (digitScanner n) readColumn,?_⟩
  intro w
  change ((decodeScanner (digitScanner n) readColumn).run (some (digitScanner n).start) w).elim false _ = _
  rw [decode_run]
  unfold completed
  cases hd : decodeWord readColumn w with
  | none => rfl
  | some cs =>
    apply Bool.eq_iff_iff.mpr
    simpa using digit_scanner_correct hn cs

end DoubleDigits.Nested
