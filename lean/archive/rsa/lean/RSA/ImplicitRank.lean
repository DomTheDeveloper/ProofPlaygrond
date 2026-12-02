import Std

/-! Signed prefix reflection for an even integer sequence and parity on an isolated window. -/
namespace SawtoothImplicitRank

private theorem constant_of_successor (s : Int → Int) (h : ∀ z, s (z+1) = s z)
    (t : Int) : s t = s 0 := by
  have up : ∀ n : Nat, s (n : Int) = s 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (h (n : Int)).trans ih
  have down : ∀ n : Nat, s (-(n : Int)) = s 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs := h (-(↑(n+1) : Int))
      rw [show -(↑(n+1) : Int) + 1 = -(n : Int) by omega] at hs
      exact hs.symm.trans ih
  cases t with
  | ofNat n => exact up n
  | negSucc n => exact down (n+1)

theorem prefixReflection (f g : Int → Int) (hg : g 0 = 0)
    (step : ∀ z, g (z+1) = g z + f z) (even : ∀ z, f (-z) = f z)
    (t : Int) : g (1-t) + g t = f 0 := by
  have shift : ∀ z : Int, g (1-(z+1)) + g (z+1) = g (1-z) + g z := by
    intro z
    have back := step (-z)
    rw [show -z+1=1-z by omega, even z] at back
    rw [show 1-(z+1) = -z by omega, step z]
    omega
  have c := constant_of_successor (fun z => g (1-z) + g z) shift t
  have one := step 0
  simp [hg] at c one
  omega

/-- The signed tail can be read in either direction after reduction modulo two. -/
theorem reflectedParity (f g : Int → Int) (hg : g 0 = 0)
    (step : ∀ z, g (z+1) = g z + f z) (even : ∀ z, f (-z) = f z)
    (m b h lo stop : Int)
    (drift : g (h*m + (1-lo)) = g (1-lo) + h*b) :
    (g stop - g lo) % 2 = (h*b + f 0 + (g stop - g (h*m + (1-lo)))) % 2 := by
  have pair := prefixReflection f g hg step even lo
  omega

theorem singletonParity (left right : Nat) (h : left + right = 1) :
    left % 2 = left ∧ right % 2 = right := by omega

/-- Any lossless decoding transfers a period of the encoding to the counts. -/
theorem decodedPeriod {α : Type} (estimate : Int → α) (decode : α → Int)
    (counts : Int → Int) (d : Int) (correct : ∀ t, decode (estimate t) = counts t)
    (periodic : ∀ t, estimate (t+d) = estimate t) (t : Int) :
    counts (t+d) = counts t := by rw [← correct, periodic, correct]

theorem twoListSize (x y : Nat) : 4*x*y ≤ (x+y)^2 := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h' : 0 ≤ t*t := Nat.zero_le _
    grind
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h' : 0 ≤ t*t := Nat.zero_le _
    grind

theorem fourListSize (a b c d : Nat) : 256*a*b*c*d ≤ (a+b+c+d)^4 := by
  have grouped := twoListSize (a+b) (c+d)
  calc
    256*a*b*c*d = 16*((4*a*b)*(4*c*d)) := by grind
    _ ≤ 16*((a+b)^2*(c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (twoListSize a b) (twoListSize c d))
    _ = (4*(a+b)*(c+d))*(4*(a+b)*(c+d)) := by grind
    _ ≤ ((a+b)+(c+d))^2 * ((a+b)+(c+d))^2 := Nat.mul_le_mul grouped grouped
    _ = (a+b+c+d)^4 := by grind

theorem cutoff53Size : 50 * (2 * 16294579238595022365 + 1) ≤ 3 * 2^69 := by decide

end SawtoothImplicitRank
