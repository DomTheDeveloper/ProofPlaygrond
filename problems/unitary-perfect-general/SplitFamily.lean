import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Dom the Developer. The divisor balance alone admits arbitrarily many
distinct positive components, even when every component is at least two. -/
namespace UnitarySplitFamily

def shifted (xs : List ℕ) : ℕ := (xs.map (· + 1)).prod

/-- Split the largest component x into x+1 and x(x+2). Lists are written
in decreasing order. The shifted-product ratio is preserved exactly. -/
theorem split {x : ℕ} {xs : List ℕ} (hx : 2 ≤ x)
    (hs : (x::xs).Pairwise (· > ·)) (hb : 2*(x::xs).prod = shifted (x::xs)) :
    (x*(x+2)::(x+1)::xs).Pairwise (· > ·) ∧
    2*(x*(x+2)::(x+1)::xs).prod = shifted (x*(x+2)::(x+1)::xs) := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
  have hgt : x+1 < x*(x+2) := by nlinarith [Nat.zero_le (x*x)]
  constructor
  · apply List.pairwise_cons.mpr
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hgt
      · exact lt_trans (Nat.lt_succ_of_lt (hhead y hy)) hgt
    · exact List.pairwise_cons.mpr ⟨fun y hy => Nat.lt_succ_of_lt (hhead y hy), htail⟩
  · change 2*(x*xs.prod) = (x+1)*shifted xs at hb
    change 2*(x*(x+2)*((x+1)*xs.prod)) = (x*(x+2)+1)*((x+1+1)*shifted xs)
    calc
      _ = ((x+1)*(x+2))*(2*(x*xs.prod)) := by ring
      _ = ((x+1)*(x+2))*((x+1)*shifted xs) := by rw [hb]
      _ = _ := by ring

/-- For every k there is an exact balanced list of length k+2. -/
theorem all_lengths (k : ℕ) : ∃ x xs, 2 ≤ x ∧
    (∀ y ∈ xs, 2 ≤ y) ∧ (x :: xs).Pairwise (· > ·) ∧
    (x :: xs).length = k+2 ∧ 2*(x::xs).prod = shifted (x::xs) := by
  induction k with
  | zero =>
    exact ⟨3, [2], by decide, by simp, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨x,xs,hx,hxs,hs,hlen,hbal⟩ := ih
    obtain ⟨hs',hbal'⟩ := split hx hs hbal
    refine ⟨x*(x+2), (x+1)::xs, ?_, ?_, hs', ?_, hbal'⟩
    · nlinarith [Nat.zero_le (x*x)]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact hxs y hy
    · simp only [List.length_cons] at hlen ⊢
      omega

end UnitarySplitFamily
