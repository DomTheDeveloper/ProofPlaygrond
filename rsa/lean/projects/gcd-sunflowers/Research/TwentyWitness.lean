module

public import Init

/-! A twenty-row certificate using only the Lean core. -/
@[expose] public section
namespace TwentyWitness
def labels (i : Fin 20) : Nat × Nat × Nat := match i.val with
  | 0 => (2, 3, 5)
  | 1 => (2, 3, 29)
  | 2 => (2, 5, 31)
  | 3 => (3, 5, 37)
  | 4 => (7, 11, 13)
  | 5 => (7, 11, 17)
  | 6 => (7, 13, 19)
  | 7 => (2, 29, 37)
  | 8 => (2, 31, 37)
  | 9 => (3, 29, 31)
  | 10 => (7, 17, 23)
  | 11 => (7, 19, 23)
  | 12 => (11, 13, 23)
  | 13 => (3, 31, 37)
  | 14 => (11, 17, 19)
  | 15 => (13, 17, 19)
  | 16 => (5, 29, 31)
  | 17 => (11, 19, 23)
  | 18 => (13, 17, 23)
  | _ => (5, 29, 37)
def value (i : Fin 20) : Nat := let (p,q,r) := labels i; p*q*r

def PrimeBelow (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → ¬ d.val ∣ p

instance (p : Nat) : Decidable (PrimeBelow p) := by unfold PrimeBelow; infer_instance

theorem factor_certificate : ∀ i, let (p,q,r) := labels i
    PrimeBelow p ∧ PrimeBelow q ∧ PrimeBelow r ∧ p < q ∧ q < r ∧ value i ≤ 5365 := by decide

theorem values_distinct : ∀ i j, value i = value j → i = j := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem no_equal_gcd_triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ (Nat.gcd (value i) (value j) = Nat.gcd (value i) (value k) ∧
      Nat.gcd (value i) (value j) = Nat.gcd (value j) (value k)) := by decide

end TwentyWitness
