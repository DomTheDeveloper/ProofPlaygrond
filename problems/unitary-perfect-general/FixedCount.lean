import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-! Finiteness at each fixed component count via an explicit integer recurrence.
Dom the Developer. All statements below also hold for arbitrary strictly
increasing positive integer components satisfying the same balance equation. -/

namespace UnitaryFixedCount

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

/-- A bound for the product of k remaining components when the denominator
of their target ratio is at most D. No lowest-terms assumption is required. -/
def productBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, D =>
      let U := (k+1)*D
      U * productBound k (D*(U+1))

private theorem shifted_pos (xs : List ℕ) : 0 < shifted xs := by
  apply List.prod_pos
  intro z hz
  rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
  omega

private theorem prod_le_shifted (xs : List ℕ) : xs.prod ≤ shifted xs := by
  induction xs with
  | nil => simp [shifted]
  | cons x xs ih =>
    simpa [shifted] using Nat.mul_le_mul (Nat.le_succ x) ih

private theorem prod_lt_shifted (x : ℕ) (xs : List ℕ) :
    (x::xs).prod < shifted (x::xs) := by
  have h := Nat.mul_le_mul_left x (prod_le_shifted xs)
  have h' := shifted_pos xs
  simp only [List.prod_cons]
  change x * xs.prod < (x + 1) * shifted xs
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem product_le_bound (xs : List ℕ) {a b D : ℕ} (hb : 0 < b) (hD : b ≤ D)
    (hs : xs.Pairwise (· < ·)) (hp : ∀ z ∈ xs, 0 < z)
    (balance : a*xs.prod = b*shifted xs) :
    xs.prod ≤ productBound xs.length D := by
  induction xs generalizing a b D with
  | nil => simp [productBound]
  | cons x xs ih =>
    have hab : b < a := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_right ((x::xs).prod) h
      have h₂ := Nat.mul_lt_mul_of_pos_left (prod_lt_shifted x xs) hb
      omega
    have hx := least_bound hs (hp x (by simp)) balance
    have hc := Nat.mul_le_mul_right x (show b+1 ≤ a by omega)
    let U := (xs.length+1)*D
    have hxU : x ≤ U := by
      have h₁ : x ≤ (xs.length+1)*b := by nlinarith
      exact h₁.trans (Nat.mul_le_mul_left _ hD)
    have hBD : b*(x+1) ≤ D*(U+1) := Nat.mul_le_mul hD (by omega)
    have tail : (a*x)*xs.prod = (b*(x+1))*shifted xs := by
      simpa [shifted, Nat.mul_assoc] using balance
    have htail := ih (Nat.mul_pos hb (by omega)) hBD
      (List.pairwise_cons.mp hs).2
      (fun z hz => hp z (List.mem_cons_of_mem _ hz)) tail
    exact Nat.mul_le_mul hxU htail

/-- Finitely many products at any prescribed length. In particular this
applies to the ordered maximal prime-power components of a unitary perfect
number, because their shifted product is twice their product. -/
theorem finite_balanced_products (k : ℕ) :
    {n : ℕ | ∃ xs : List ℕ, xs.length = k ∧ xs.Pairwise (· < ·) ∧
      (∀ z ∈ xs, 0 < z) ∧ 2*xs.prod = shifted xs ∧ n = xs.prod}.Finite := by
  apply (Set.finite_Iic (productBound k 1)).subset
  rintro n ⟨xs, hk, hs, hp, h, rfl⟩
  have hr := product_le_bound xs (a:=2) (b:=1) (D:=1) (by decide)
    (by decide) hs hp (by simpa using h)
  simpa [hk] using hr

private theorem length_succ_le_prod (xs : List ℕ) (h : ∀ z ∈ xs, 2 ≤ z) :
    xs.length + 1 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have h₂ := Nat.mul_le_mul (h x (by simp)) h₁
    simp only [List.length_cons, List.prod_cons]
    omega

/-- For any family of balanced component lists with components at least two,
a uniform count bound is equivalent to finiteness of all its products.
Primality and unitary factorization can be imposed through the family F. -/
theorem finite_iff_uniform_count (F : List ℕ → Prop)
    (hs : ∀ xs, F xs → xs.Pairwise (· < ·))
    (hp : ∀ xs, F xs → ∀ z ∈ xs, 2 ≤ z)
    (hb : ∀ xs, F xs → 2 * xs.prod = shifted xs) :
    {n : ℕ | ∃ xs, F xs ∧ n = xs.prod}.Finite ↔
      ∃ K : ℕ, ∀ xs, F xs → xs.length ≤ K := by
  constructor
  · intro hf
    obtain ⟨K, hK⟩ := hf.bddAbove
    refine ⟨K, fun xs hx => ?_⟩
    have h₁ := length_succ_le_prod xs (hp xs hx)
    have h₂ : xs.prod ≤ K := hK ⟨xs, hx, rfl⟩
    omega
  · rintro ⟨K, hK⟩
    let bound := ∑ k ∈ Finset.range (K+1), productBound k 1
    apply (Set.finite_Iic bound).subset
    rintro n ⟨xs, hx, rfl⟩
    have h₁ := product_le_bound xs (a:=2) (b:=1) (D:=1) (by decide) (by decide)
      (hs xs hx) (fun z hz => by have := hp xs hx z hz; omega)
      (by simpa using hb xs hx)
    have hin : xs.length ∈ Finset.range (K+1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hK xs hx))
    have h₂ : productBound xs.length 1 ≤ bound :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (productBound k 1)) hin
    exact h₁.trans h₂

end UnitaryFixedCount
