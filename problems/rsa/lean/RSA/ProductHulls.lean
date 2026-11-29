import Std
namespace RSA.ProductHulls
def bit (n i : Nat) := n / 2^i % 2
def left (x y : Bool) := 1 + 2*x.toNat + 4*y.toNat
def right (x y : Bool) := 1 + 8*x.toNat + 64*y.toNat
theorem packed_rectangle (a b c d : Bool) :
    let n := left a b * right c d
    (bit n 4,bit n 7,bit n 5,bit n 8) =
      ((a && c).toNat,(a && d).toNat,(b && c).toNat,(b && d).toNat) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem diagonal_face (a b : Bool) :
    a.toNat + b.toNat = 2*(a && b).toNat ↔ a = b := by
  cases a <;> cases b <;> decide
theorem distinct_positions {s i j i' j' : Nat} (hs : 0 < s)
    (hi : i < s) (hi' : i' < s) (h : i + s*j = i' + s*j') :
    i = i' ∧ j = j' := by
  have hd := congrArg (fun n => n / s) h
  have hq : j = j' := by
    simpa only [Nat.add_mul_div_left i j hs, Nat.add_mul_div_left i' j' hs,
      Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', Nat.zero_add] using hd
  exact ⟨Nat.add_right_cancel (hq ▸ h), hq⟩
end RSA.ProductHulls
