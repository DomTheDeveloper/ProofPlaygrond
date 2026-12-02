import Std

/-! Integer tables of Boolean test outcomes. A pattern fixes some coordinates.
The minimum positive mass lemma is the Boolean trade-volume bound. -/
namespace SawtoothMidpointInformation

inductive Cube : Nat → Type where
  | leaf (weight : Int) : Cube 0
  | node {n : Nat} (off on : Cube n) : Cube (n+1)

inductive Pattern : Nat → Type where
  | nil : Pattern 0
  | cons {n : Nat} (bit : Option Bool) (tail : Pattern n) : Pattern (n+1)

def zeros : (n : Nat) → Cube n
  | 0 => .leaf 0
  | n+1 => .node (zeros n) (zeros n)

def wild : (n : Nat) → Pattern n
  | 0 => .nil
  | n+1 => .cons none (wild n)

def fixed : {n : Nat} → Pattern n → Nat
  | _, .nil => 0
  | _, .cons none p => fixed p
  | _, .cons (some _) p => fixed p + 1

def cell : {n : Nat} → Cube n → Pattern n → Int
  | _, .leaf w, .nil => w
  | _, .node a b, .cons none p => cell a p + cell b p
  | _, .node a _, .cons (some false) p => cell a p
  | _, .node _ b, .cons (some true) p => cell b p

def positive : {n : Nat} → Cube n → Nat
  | _, .leaf w => w.toNat
  | _, .node a b => positive a + positive b

def vanishes {n : Nat} (t : Cube n) (d : Nat) : Prop :=
  ∀ p : Pattern n, fixed p ≤ d → cell t p = 0

private theorem cell_zero {n : Nat} (p : Pattern n) : cell (zeros n) p = 0 := by
  induction p with
  | nil => rfl
  | cons bit p ih =>
    cases bit with
    | none => simp [zeros, cell, ih]
    | some b => cases b <;> exact ih

private theorem positive_zero (n : Nat) : positive (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, positive, ih]

private theorem wild_fixed (n : Nat) : fixed (wild n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem signed_le_positive {n : Nat} (t : Cube n) :
    cell t (wild n) ≤ (positive t : Int) := by
  induction t with
  | leaf w => change w ≤ (w.toNat : Int); omega
  | node a b iha ihb =>
    simp only [wild, cell, positive]
    omega

private theorem zero_of_mass {n : Nat} (t : Cube n)
    (hp : positive t = 0) (hs : cell t (wild n) = 0) : t = zeros n := by
  induction t with
  | leaf w =>
    change w = 0 at hs
    subst w
    rfl
  | @node n a b iha ihb =>
    change positive a + positive b = 0 at hp
    change cell a (wild n) + cell b (wild n) = 0 at hs
    have pa : positive a = 0 := by omega
    have pb : positive b = 0 := by omega
    have sa := signed_le_positive a
    have sb := signed_le_positive b
    rw [pa] at sa
    rw [pb] at sb
    have za := iha pa (by omega)
    have zb := ihb pb (by omega)
    rw [za, zb]
    rfl

/-- A nonzero integer difference with all cell sums of order at most d
equal to zero has positive mass at least 2^d. -/
theorem minimumTradeVolume {n : Nat} (t : Cube n) (d : Nat)
    (nonzero : t ≠ zeros n) (v : vanishes t d) : 2^d ≤ positive t := by
  induction t generalizing d with
  | leaf w =>
    have h := v .nil (by simp [fixed])
    change w = 0 at h
    exact False.elim (nonzero (by rw [h]; rfl))
  | @node n a b iha ihb =>
    by_cases za : a = zeros n
    · have nb : b ≠ zeros n := fun zb => nonzero (by rw [za, zb]; rfl)
      have vb : vanishes b d := by
        intro p hp
        have h := v (.cons none p) hp
        simpa [cell, za, cell_zero] using h
      simpa [positive, za, positive_zero] using ihb d nb vb
    · by_cases zb : b = zeros n
      · have va : vanishes a d := by
          intro p hp
          have h := v (.cons none p) hp
          simpa [cell, zb, cell_zero] using h
        simpa [positive, zb, positive_zero] using iha d za va
      · cases d with
        | zero =>
          have hs := v (wild (n+1)) (by simp [wild_fixed])
          have pos : positive (.node a b) ≠ 0 := fun hp => nonzero (zero_of_mass _ hp hs)
          change 1 ≤ positive (.node a b)
          omega
        | succ d =>
          have va : vanishes a d := by
            intro p hp
            exact v (.cons (some false) p) (Nat.succ_le_succ hp)
          have vb : vanishes b d := by
            intro p hp
            exact v (.cons (some true) p) (Nat.succ_le_succ hp)
          have ha := iha d za va
          have hb := ihb d zb vb
          simp only [Nat.pow_succ, positive]
          omega

set_option exponentiation.threshold 2000

/-- Exact integer comparisons for the two Markov bounds in the note. -/
theorem weightedFixed : 2^784 * 13919^1500 < 20000^1500 := by decide
theorem weightedSimultaneous : 2^1119 * 152623^1500 < 256000^1500 := by decide

end SawtoothMidpointInformation
