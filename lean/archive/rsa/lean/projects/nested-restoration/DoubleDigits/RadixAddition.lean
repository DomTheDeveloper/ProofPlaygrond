module

public import BinaryMultiplication.Radix

@[expose] public section

namespace DoubleDigits.Addition

/-- One binary position, read in parallel across the four ordinary digit words. -/
structure Bits where
  x : Bool
  y : Bool
  z : Bool
  radix : Bool

def delta (c : Bool) (b : Bits) : ℤ :=
  (b.x.toNat : ℤ) + b.y.toNat - b.z.toNat - (c.toNat : ℤ) * b.radix.toNat

theorem delta_bounds (c : Bool) (b : Bits) : -2 ≤ delta c b ∧ delta c b ≤ 2 := by
  rcases b with ⟨x,y,z,r⟩
  cases c <;> cases x <;> cases y <;> cases z <;> cases r <;> decide

def numeral (f : Bits → Bool) : List Bits → ℤ
  | [] => 0
  | b::bs => (f b).toNat + 2 * numeral f bs

def difference (c : Bool) : List Bits → ℤ
  | [] => 0
  | b::bs => delta c b + 2 * difference c bs

theorem difference_value (c : Bool) (w : List Bits) :
    difference c w = numeral Bits.x w + numeral Bits.y w - numeral Bits.z w -
      (c.toNat : ℤ) * numeral Bits.radix w := by
  induction w with
  | nil => simp [numeral,difference]
  | cons b bs ih => simp only [numeral,difference,delta,ih]; ring

def small (d : ℤ) := -2 ≤ d ∧ d ≤ 2

/-- The bit checker has exactly five possible residual values. -/
def balanced (c : Bool) (d : ℤ) : List Bits → Prop
  | [] => d=0
  | b::bs => ∃ e : ℤ, small e ∧ d+delta c b=2*e ∧ balanced c e bs

theorem balanced_iff (c : Bool) (d : ℤ) (hd : small d) (w : List Bits) :
    balanced c d w ↔ d + difference c w = 0 := by
  induction w generalizing d with
  | nil => simp [balanced,difference]
  | cons b bs ih =>
    rw [balanced,difference]
    constructor
    · rintro ⟨e,he,hstep,ht⟩
      have := (ih e he).mp ht
      omega
    · intro h
      obtain ⟨lo,hi⟩ := hd
      obtain ⟨dl,du⟩ := delta_bounds c b
      have he : small (-(difference c bs)) := by constructor <;> omega
      exact ⟨_,he,by omega,(ih _ he).mpr (by omega)⟩

theorem addition_column (cin cout : Bool) (w : List Bits) :
    balanced cout cin.toNat w ↔
    numeral Bits.x w + numeral Bits.y w + cin.toNat =
      numeral Bits.z w + cout.toNat * numeral Bits.radix w := by
  have h : small (cin.toNat : ℤ) := by unfold small; cases cin <;> decide
  rw [balanced_iff _ _ h,difference_value]
  omega

end DoubleDigits.Addition
