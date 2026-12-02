import Mathlib

/-! Exact search bounds for prime-power components of unitary perfect numbers.
Dom the Developer. All statements below also hold for arbitrary strictly
increasing positive integer components satisfying the same balance equation. -/

namespace UnitaryComponents

def shifted (xs : List ℕ) : ℕ := (xs.map (fun x => x + 1)).prod

theorem telescoping (xs : List ℕ) (hs : xs.Pairwise (· < ·))
    (m : ℕ) (hm : ∀ x ∈ xs, m ≤ x) :
    m * shifted xs ≤ (m + xs.length) * xs.prod := by
  induction xs generalizing m with
  | nil => simp [shifted]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have hmx := hm x (by simp)
    have htail := ih hxs (x+1) (fun y hy => hx y hy)
    have ha : m * (x + 1 + xs.length) ≤ (m + (xs.length + 1)) * x := by
      nlinarith [Nat.mul_le_mul_right (xs.length + 1) hmx]
    calc
      m * shifted (x :: xs) = m * ((x+1) * shifted xs) := by simp [shifted]
      _ ≤ m * ((x+1+xs.length) * xs.prod) := Nat.mul_le_mul_left _ htail
      _ ≤ (m + (xs.length + 1)) * x * xs.prod := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ha
      _ = (m + (x::xs).length) * (x::xs).prod := by simp [Nat.mul_assoc]

theorem least_bound {a b x : ℕ} {xs : List ℕ}
    (h : (x :: xs).Pairwise (· < ·)) (hx : 0 < x)
    (balance : a * (x::xs).prod = b * shifted (x::xs)) :
    a * x ≤ b * (x + xs.length + 1) := by
  have hp : 0 < (x::xs).prod := List.prod_pos (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact lt_trans hx ((List.pairwise_cons.mp h).1 z hz))
  have ht := telescoping (x::xs) h x (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact ((List.pairwise_cons.mp h).1 z hz).le)
  apply Nat.le_of_mul_le_mul_right (c := (x::xs).prod) _ hp
  calc
    a*x*(x::xs).prod = x*(a*(x::xs).prod) := by ring
    _ = b*(x*shifted (x::xs)) := by rw [balance]; ring
    _ ≤ b*((x+(x::xs).length)*(x::xs).prod) := Nat.mul_le_mul_left _ ht
    _ = b*(x+xs.length+1)*(x::xs).prod := by simp [Nat.add_assoc,Nat.mul_assoc]

theorem final_pair {a b x y : ℤ} (balance : a*x*y = b*(x+1)*(y+1)) :
    ((a-b)*x-b)*((a-b)*y-b)=a*b := by
  linear_combination (a-b) * (by linear_combination balance :
    (a-b)*x*y-b*x-b*y-b=0)

end UnitaryComponents
