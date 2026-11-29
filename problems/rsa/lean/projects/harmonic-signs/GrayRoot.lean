import Std

/-! Integer part of the dyadic Salié-sign reduction. No external packages. -/
namespace GrayRoot

def binaryPrefix (N r j : Nat) : Nat := (2^j * r) / N
def bit (N r j : Nat) : Bool := decide (binaryPrefix N r j % 2 = 1)
def quarter (N r j : Nat) : Nat := (4*((2^j*r)%N))/N
def negative (N r j : Nat) : Bool := decide (quarter N r j = 1 ∨ quarter N r j = 2)

theorem prefix_half (N r j : Nat) : binaryPrefix N r (j+1) / 2 = binaryPrefix N r j := by
  unfold binaryPrefix
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  calc
    (2^j*2*r)/(N*2) = ((2^j*r)*2)/(N*2) := by rw [Nat.mul_right_comm (2^j) 2 r]
    _ = _ := Nat.mul_div_mul_right _ _ (by decide)

theorem quarter_eq (N r j : Nat) (hn : 0 < N) :
    quarter N r j = binaryPrefix N r (j+2) % 4 := by
  let v := 2^j*r
  have hr : (4*(v%N))/N < 4 := (Nat.div_lt_iff_lt_mul hn).2
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt v hn) (by decide))
  have he : (4*v)/N = 4*(v/N) + (4*(v%N))/N := by
    calc
      (4*v)/N = (4*(N*(v/N) + v%N))/N := by rw [Nat.div_add_mod]
      _ = (N*(4*(v/N)) + 4*(v%N))/N := by
        rw [Nat.mul_add, Nat.mul_left_comm 4 N]
      _ = _ := Nat.mul_add_div hn _ _
  have hp : binaryPrefix N r (j+2) = (4*v)/N := by
    simp [v, binaryPrefix, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm]
  change (4*(v%N))/N = binaryPrefix N r (j+2) % 4
  rw [hp, he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

theorem quadrant_bits (N r j : Nat) (hn : 0 < N) :
    negative N r j = (bit N r (j+1) ^^ bit N r (j+2)) := by
  unfold negative bit
  rw [quarter_eq _ _ _ hn, ← prefix_half N r (j+1)]
  generalize binaryPrefix N r (j+2) = v
  by_cases h : v/2%2 = 1 <;> by_cases g : v%2 = 1 <;>
    simp [h, g] <;> omega

def decode (query : Nat → Bool) : Nat → Nat × Bool
  | 0 => (0, false)
  | j+1 =>
    let state := decode query j
    let b := state.2 ^^ query j
    (2*state.1+b.toNat, b)

theorem prefix_step (N r j : Nat) :
    2*binaryPrefix N r j + (bit N r (j+1)).toNat = binaryPrefix N r (j+1) := by
  rw [← prefix_half N r j]
  unfold bit
  generalize binaryPrefix N r (j+1) = v
  by_cases h : v%2 = 1 <;> simp [h] <;> omega

theorem decode_correct (N r : Nat) (hn : 0 < N) (hr : 2*r < N) (j : Nat) :
    decode (negative N r) j = (binaryPrefix N r (j+1), bit N r (j+1)) := by
  induction j with
  | zero =>
    simp [decode, binaryPrefix, bit, Nat.div_eq_of_lt hr]
  | succ j ih =>
    simp only [decode, ih, quadrant_bits N r j hn]
    have h : ∀ b c : Bool, (b ^^ (b ^^ c)) = c := by decide
    rw [h, prefix_step N r (j+1)]

theorem scaled_injective (N B r s : Nat) (hn : 0 < N) (hb : N ≤ B)
    (he : (B*r)/N = (B*s)/N) : r = s := by
  have strictly {a b : Nat} (hab : a < b) : B*a/N < B*b/N := by
    apply (Nat.le_div_iff_mul_le hn).2
    calc
      (B*a/N+1)*N = (B*a/N)*N + N := Nat.succ_mul _ _
      _ ≤ B*a + B := Nat.add_le_add (Nat.div_mul_le_self _ _) hb
      _ = B*(a+1) := (Nat.mul_succ _ _).symm
      _ ≤ B*b := Nat.mul_le_mul_left B hab
  rcases Nat.lt_trichotomy r s with h | h | h
  · have := strictly h; omega
  · exact h
  · have := strictly h; omega

theorem transcript_injective (N r s j : Nat) (hn : 0 < N)
    (hr : 2*r < N) (hs : 2*s < N) (hj : N ≤ 2^(j+1))
    (he : decode (negative N r) j = decode (negative N s) j) : r = s := by
  rw [decode_correct _ _ hn hr, decode_correct _ _ hn hs] at he
  exact scaled_injective N _ _ _ hn hj (congrArg Prod.fst he)

example : (List.range 9).map (negative 667 231) =
    [true,true,true,false,true,false,false,true,true] := by decide
example : (decode (negative 667 231) 9).1 = 354 := by decide
example : 25*(313^2 % 667) - 22*667 = 1 := by decide
example : Nat.gcd (5*313-1) 667 = 23 := by decide
example : Nat.gcd (5*313+1) 667 = 29 := by decide

#print axioms quadrant_bits
#print axioms decode_correct
#print axioms transcript_injective
end GrayRoot
