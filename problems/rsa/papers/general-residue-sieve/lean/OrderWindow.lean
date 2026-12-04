import Init

/-!
# Separation by local periods and the sharp counting bound
Dom the Developer

The window lemmas apply to any positive local periods. The counting lemma applies
to a list of common class sizes. In the cyclic-group application the entries are
the totients of the divisors of gcd(p-1,q-1). Analytic number-theoretic
identifications external to this core module are described in algebraic_limits.md.
-/
namespace OrderWindow

def Separates (a b e : Nat) : Prop :=
  (a ∣ e ∧ ¬ b ∣ e) ∨ (b ∣ e ∧ ¬ a ∣ e)

theorem first_separates {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Separates a b (min a b) ↔ a ≠ b := by
  constructor
  · rintro h rfl
    rcases h with h | h <;> exact h.2 h.1
  · intro h
    by_cases hlt : a < b
    · rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact Or.inl ⟨Nat.dvd_refl _, fun hd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd ha hd)⟩
    · have lt : b < a := by omega
      rw [Nat.min_eq_right (Nat.le_of_lt lt)]
      exact Or.inr ⟨Nat.dvd_refl _, fun hd => (Nat.not_le_of_lt lt) (Nat.le_of_dvd hb hd)⟩

theorem no_positive_earlier {a b e : Nat} (he : 0 < e) (hlt : e < min a b) :
    ¬ Separates a b e := by
  have h₁ : e < a := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
  have h₂ : e < b := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
  rintro (⟨h,_⟩ | ⟨h,_⟩)
  · exact (Nat.not_le_of_lt h₁) (Nat.le_of_dvd he h)
  · exact (Nat.not_le_of_lt h₂) (Nat.le_of_dvd he h)

theorem full_window_iff {a b W : Nat} (ha : 0 < a) (hb : 0 < b)
    (hw : min a b ≤ W) :
    (∃ e, 0 < e ∧ e ≤ W ∧ Separates a b e) ↔ a ≠ b := by
  constructor
  · rintro ⟨_,_,_,h⟩ rfl
    rcases h with h | h <;> exact h.2 h.1
  · exact fun h => ⟨min a b, Nat.lt_min.mpr ⟨ha,hb⟩, hw, (first_separates ha hb).2 h⟩

def squareSum : List Nat → Nat
  | [] => 0
  | x::xs => x*x + squareSum xs

theorem class_square_bound {h : Nat} (cs : List Nat) (hc : ∀ c ∈ cs, 2*c ≤ h) :
    2*squareSum cs ≤ h*cs.sum := by
  induction cs with
  | nil => simp [squareSum]
  | cons c cs ih =>
    have hl := Nat.mul_le_mul_right c (hc c (by simp))
    have hr := ih (fun x hx => hc x (by simp [hx]))
    simpa [squareSum, Nat.mul_add, Nat.mul_assoc] using Nat.add_le_add hl hr

theorem ambient_size {h u v : Nat} (hu : 0 < u) (huv : u < v) :
    2*(h*h) ≤ (h*u)*(h*v) := by
  have h₁ : 1 ≤ u := hu
  have h₂ : 2 ≤ v := by omega
  have hab : 2 ≤ u*v := by simpa using Nat.mul_le_mul h₁ h₂
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_left (h*h) hab

theorem three_quarters {h u v : Nat} (hu : 0 < u) (huv : u < v)
    (cs : List Nat) (ht : cs.sum = h) (hc : ∀ c ∈ cs, 2*c ≤ h) :
    4*squareSum cs ≤ (h*u)*(h*v) := by
  have small := class_square_bound cs hc
  rw [ht] at small
  have large := ambient_size (h := h) hu huv
  omega

example : 4*squareSum [1,1] = (2*1)*(2*2) := by decide
example : 6*squareSum [1,1] = (2*1)*(2*3) := by decide
example : 36*squareSum [1,1,2,2] = 5*((6*1)*(6*2)) := by decide
example : 12*squareSum [1,1] = (2*2)*(2*3) := by decide

end OrderWindow
