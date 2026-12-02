module

public import Init

/-! A ten-semiprime obstruction to four equal pairwise GCDs. -/
@[expose] public section
namespace TenSemiprimes

def factors (i : Fin 10) : Nat × Nat := match i.val with
  | 0 => (2,7) | 1 => (2,11) | 2 => (2,13) | 3 => (5,7) | 4 => (3,17)
  | 5 => (5,11) | 6 => (3,19) | 7 => (5,13) | 8 => (3,23) | _ => (7,11)

def value (i : Fin 10) : Nat := (factors i).1 * (factors i).2

def primeCheck (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → ¬ d.val ∣ p
instance (p : Nat) : Decidable (primeCheck p) := by unfold primeCheck; infer_instance

theorem rows : ∀ i, primeCheck (factors i).1 ∧ primeCheck (factors i).2 ∧
    (factors i).1 < (factors i).2 ∧ value i ≤ 77 := by decide

theorem distinct_rows : ∀ i j, value i = value j → i = j := by decide

def equalSix (i j k l : Fin 10) : Prop :=
  let g := Nat.gcd (value i) (value j)
  g = Nat.gcd (value i) (value k) ∧ g = Nat.gcd (value i) (value l) ∧
  g = Nat.gcd (value j) (value k) ∧ g = Nat.gcd (value j) (value l) ∧
  g = Nat.gcd (value k) (value l)

instance (i j k l : Fin 10) : Decidable (equalSix i j k l) := by unfold equalSix; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- Every four distinct rows admit an increasing enumeration. This checks all 210 choices. -/
theorem no_four : ∀ i j k l : Fin 10, i < j → j < k → k < l → ¬ equalSix i j k l := by decide

end TenSemiprimes
